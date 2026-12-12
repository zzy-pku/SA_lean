"""Semantic and end-to-end tests for bounded self-subtraction simplification."""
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
class SimpPreprocessTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(dir=ROOT / "smt_route")
        self.addCleanup(self.tmp.cleanup)
        self.temp = Path(self.tmp.name)
        self.build = self.temp / "smt_route"
        self.build.mkdir()
        self.env = {**os.environ, "LEAN_PATH": str(self.temp)}
        source = self.temp / "RecursiveCases.lean"
        source.write_text((ROOT / "examples" / "RecursiveCases.lean").read_text(encoding="utf-8"), encoding="utf-8")
        for input_file, output_file, cwd in (
            (ROOT / "smt_route" / "Goals.lean", self.build / "Goals.olean", ROOT),
            (source, self.temp / "RecursiveCases.olean", self.temp),
        ):
            proc = subprocess.run([LEAN, "-o", str(output_file), str(input_file)], cwd=cwd,
                                  env=self.env, capture_output=True, text=True, encoding="utf-8", timeout=120)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_self_subtraction_eliminates_only_truly_unused_parameters(self):
        names = ("cancelBase", "cancelStep", "nonrecCancel", "cancelButUsed", "distinctSub", "usedAtBase", "usedInStep")
        source = self.temp / "ExtractSimp.lean"
        source.write_text("import smt_route.Goals\nimport RecursiveCases\n" +
                          "".join(f"#semantic_goals RecursiveCases.{name}\n" for name in names), encoding="utf-8")
        proc = subprocess.run([LEAN, str(source)], cwd=self.temp, env=self.env,
                              capture_output=True, text=True, encoding="utf-8", timeout=120)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        goals = [json.loads(line.removeprefix("SA_GOAL:")) for line in proc.stdout.splitlines() if line.startswith("SA_GOAL:")]
        def get(name, index):
            return next(g for g in goals if g["declaration"] == "RecursiveCases." + name
                        and g["kind"] == "independent" and g["parameter_index"] == index)
        for name, index in (("cancelBase", 1), ("cancelStep", 1), ("nonrecCancel", 0)):
            goal = get(name, index)
            self.assertEqual(goal["preprocessing"], "simp_nat_sub_self_unused", name)
            self.assertEqual(goal["solver_goal"], "True", name)
            self.assertNotEqual(goal["goal"], goal["solver_goal"], name)
        for name, index in (("cancelButUsed", 1), ("distinctSub", 1), ("distinctSub", 2),
                            ("usedAtBase", 1), ("usedInStep", 1)):
            goal = get(name, index)
            self.assertIsNone(goal["preprocessing"], name)
            self.assertEqual(goal["solver_goal"], goal["goal"], name)

    def test_budget_and_metavariables_fail_closed_without_state_leak(self):
        source = self.temp / "SimpSafety.lean"
        source.write_text(r'''import smt_route.Goals
import RecursiveCases
open Lean Meta Elab Command SemanticAnalysis

elab "#simp_safety" : command => do
  liftTermElabM do
    let info ← getConstInfo ``RecursiveCases.cancelBase
    let some value := info.value? | throwError "missing function body"
    lambdaTelescope value fun args body => do
      let zero ← boundedSimpUnused body args 0
      if zero.any id then throwError "zero budget unexpectedly optimized"
      let low ← boundedSimpUnused body args 1
      if low.any id then throwError "exhausted budget unexpectedly optimized"
      let normal ← boundedSimpUnused body args 100000
      unless normal[1]?.getD false do throwError "normal check failed after exhausted budget"
      let m ← mkFreshExprMVar (mkConst ``Nat)
      let metaBody := mkApp2 (mkConst ``Nat.sub) m m
      let metaResult ← boundedSimpUnused metaBody args 100000
      if metaResult.any id then throwError "metavariable unexpectedly accepted"
      if ← m.mvarId!.isAssigned then throwError "metavariable assignment leaked"
    IO.println "SAFE_BOUNDED_SIMP"
#simp_safety
''', encoding="utf-8")
        proc = subprocess.run([LEAN, str(source)], cwd=self.temp, env=self.env,
                              capture_output=True, text=True, encoding="utf-8", timeout=120)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("SAFE_BOUNDED_SIMP", proc.stdout)

    @unittest.skipUnless(BLASTER and Z3, "set SA_BLASTER and SA_Z3")
    def test_actual_backend_resolves_cancellation_and_respects_opt_out(self):
        results = {}
        cases = (("base", "cancelBase", ()), ("step", "cancelStep", ()),
                 ("disabled", "cancelBase", ("--no-preprocess",)), ("sensitive", "cancelButUsed", ()))
        for label, decl, flags in cases:
            out = self.temp / label
            proc = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"),
                "--lean", LEAN, "--project", str(self.temp), "--lean-path", str(self.temp),
                "--module", "RecursiveCases", "--decl", "RecursiveCases." + decl, "--out", str(out),
                "--blaster-path", BLASTER, "--z3", Z3, "--timeout", "15", "--no-test-fallback", *flags],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=240)
            self.assertIn(proc.returncode, (0, 2), proc.stdout + proc.stderr)
            items = json.loads((out / "results.json").read_text(encoding="utf-8"))
            results[label] = next(x for x in items if x["kind"] == "independent" and x["parameter_index"] == 1)
        for label in ("base", "step"):
            item = results[label]
            self.assertEqual((item["preprocessing"], item["preprocessing_applied"], item["submitted_goal"]),
                             ("simp_nat_sub_self_unused", True, "True"))
            self.assertEqual((item["status"], item["result_source"]), ("valid", "backend"))
        disabled = results["disabled"]
        self.assertFalse(disabled["preprocessing_applied"])
        self.assertEqual(disabled["submitted_goal"], disabled["goal"])
        self.assertIn(disabled["status"], ("unknown", "error"))
        sensitive = results["sensitive"]
        self.assertIsNone(sensitive["preprocessing"])
        self.assertEqual((sensitive["status"], sensitive["result_source"]), ("falsified", "backend"))


if __name__ == "__main__":
    unittest.main()
