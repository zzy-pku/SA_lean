"""Tests for conservative definitional-equality preprocessing."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("SA_LEAN")
BLASTER = os.environ.get("SA_BLASTER")
Z3 = os.environ.get("SA_Z3")


@unittest.skipUnless(LEAN, "set SA_LEAN")
class DefeqGoalTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(dir=ROOT / "smt_route")
        self.addCleanup(self.tmp.cleanup)
        self.temp = Path(self.tmp.name)
        self.build = self.temp / "smt_route"
        self.build.mkdir()
        self.env = {**os.environ, "LEAN_PATH": str(self.temp)}
        source = self.temp / "DefeqCases.lean"
        source.write_text((ROOT / "examples" / "DefeqCases.lean").read_text(encoding="utf-8-sig"), encoding="utf-8")
        for input_file, output_file, cwd in (
            (ROOT / "smt_route" / "Goals.lean", self.build / "Goals.olean", ROOT),
            (source, self.temp / "DefeqCases.olean", self.temp),
        ):
            proc = subprocess.run([LEAN, "-o", str(output_file), str(input_file)], cwd=cwd,
                                  env=self.env, capture_output=True, text=True, encoding="utf-8", timeout=120)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_only_definitionally_equal_applications_are_simplified(self):
        names = ("hiddenRec", "sensitiveRec", "hiddenOpaque", "unused")
        source = self.temp / "Extract.lean"
        source.write_text("import smt_route.Goals\nimport DefeqCases\n" +
                          "".join(f"#semantic_goals DefeqCases.{name}\n" for name in names), encoding="utf-8")
        proc = subprocess.run([LEAN, str(source)], cwd=self.temp, env=self.env,
                              capture_output=True, text=True, encoding="utf-8", timeout=120)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        goals = [json.loads(line.removeprefix("SA_GOAL:")) for line in proc.stdout.splitlines() if line.startswith("SA_GOAL:")]
        items = {g["declaration"].split(".")[-1]: g for g in goals if g["kind"] == "independent" and g["parameter_index"] == 0}
        self.assertEqual(set(items), set(names))
        self.assertEqual(items["hiddenRec"]["preprocessing"], "definitionally_equal_applications")
        self.assertEqual(items["hiddenRec"]["solver_goal"], "True")
        self.assertNotEqual(items["hiddenRec"]["goal"], items["hiddenRec"]["solver_goal"])
        self.assertIsNone(items["sensitiveRec"]["preprocessing"])
        self.assertIsNone(items["hiddenOpaque"]["preprocessing"])
        self.assertEqual(items["unused"]["preprocessing"], "unused_in_elaborated_body")

    def test_budget_and_metavariables_fail_closed_without_state_leak(self):
        source = self.temp / "Safety.lean"
        source.write_text(r'''import smt_route.Goals
import DefeqCases
open Lean Meta Elab Command SemanticAnalysis

elab "#defeq_safety" : command => do
  liftTermElabM do
    let info ← getConstInfo ``DefeqCases.hiddenRec
    forallTelescope info.type fun args _ => do
      let decl ← args[0]!.fvarId!.getDecl
      withLocalDeclD `other decl.type fun alt => do
        let left := mkAppN (mkConst ``DefeqCases.hiddenRec) args
        let right := mkAppN (mkConst ``DefeqCases.hiddenRec) (args.set! 0 alt)
        if ← boundedDefEq left right 0 then throwError "zero budget unexpectedly succeeded"
        if ← boundedDefEq left right 1 then throwError "exhausted budget unexpectedly succeeded"
        unless ← boundedDefEq left right 100000 do throwError "normal check failed after exhausted budget"
    let m ← mkFreshExprMVar (mkConst ``Nat)
    if ← boundedDefEq m (mkNatLit 0) 100000 then throwError "metavariable unexpectedly accepted"
    if ← m.mvarId!.isAssigned then throwError "metavariable assignment leaked"
    IO.println "SAFE_BOUNDED_DEFEQ"
#defeq_safety
''', encoding="utf-8")
        proc = subprocess.run([LEAN, str(source)], cwd=self.temp, env=self.env,
                              capture_output=True, text=True, encoding="utf-8", timeout=120)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("SAFE_BOUNDED_DEFEQ", proc.stdout)

    @unittest.skipUnless(BLASTER and Z3, "set SA_BLASTER and SA_Z3")
    def test_actual_backend_improves_hidden_rec_and_respects_opt_out(self):
        results = {}
        for label, decl, flags in (("enabled", "hiddenRec", ()),
                                   ("disabled", "hiddenRec", ("--no-preprocess",)),
                                   ("sensitive", "sensitiveRec", ())):
            out = self.temp / label
            proc = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"),
                "--lean", LEAN, "--project", str(self.temp), "--lean-path", str(self.temp),
                "--module", "DefeqCases", "--decl", "DefeqCases." + decl, "--out", str(out),
                "--blaster-path", BLASTER, "--z3", Z3, "--timeout", "60", "--test-budget", "8", *flags],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=300)
            self.assertIn(proc.returncode, (0, 2), proc.stdout + proc.stderr)
            items = json.loads((out / "results.json").read_text(encoding="utf-8"))
            results[label] = next(x for x in items if x["kind"] == "independent" and x["parameter_index"] == 0)
        enabled = results["enabled"]
        self.assertEqual((enabled["preprocessing"], enabled["preprocessing_applied"], enabled["submitted_goal"]),
                         ("definitionally_equal_applications", True, "True"))
        self.assertEqual((enabled["status"], enabled["result_source"]), ("valid", "backend"))
        disabled = results["disabled"]
        self.assertFalse(disabled["preprocessing_applied"])
        self.assertEqual(disabled["submitted_goal"], disabled["goal"])
        self.assertEqual(disabled["backend_status"], "error")
        self.assertEqual(disabled["status"], "error")
        self.assertEqual(disabled["testing"]["status"], "no_counterexample")
        sensitive = results["sensitive"]
        self.assertIsNone(sensitive["preprocessing"])
        self.assertEqual((sensitive["status"], sensitive["result_source"]), ("falsified", "concrete_testing"))
        witness = sensitive["testing"]["witness"]
        self.assertNotEqual(witness["outputs"]["left"], witness["outputs"]["right"])


if __name__ == "__main__":
    unittest.main()
