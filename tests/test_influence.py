"""Lean-level checks of the interprocedural influence summaries and their limits."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("SA_LEAN")

PROBE = r"""
import smt_route.Influence
import DependencyCase
import StructureCases
open Lean Meta

namespace InfluenceTest
def repeatCall (x y : Int) :=
  StructureCases.addHelper x y - StructureCases.addHelper y x
def shared (x y z : Int) : Prop := x + y = z + y
def absurd (x : Int) : Prop := x + 1 = x
def boolGate (x y : Bool) := x || (y && false)
def truncating (x y : Nat) := (x - y) + y
def natCancel (x y : Nat) := x + ((2 * y) - (y + y))
def natEq (x y z : Nat) : Prop := x + y = z + y
def natZero (x : Nat) := 0 * (x * x)
def nonlinear (x y : Int) := x * y - x
def differentUnknowns (flag : Bool) (x : Int) :=
  if flag then x * x else x * x + 1
def stillUsed (x y : Int) := (x - x) + y + x
def constrained (x : Int) (_h : x = 0) := x - x
def dependent (n : Nat) (x : Fin (n + 1)) := x.val
def instanceArg [Add Int] (x : Int) := x + x
def overloaded (x : Int) := @HSub.hSub Int Int Int ⟨Int.add⟩ x x
def alternateZero (x : Int) := (@OfNat.ofNat Int 0 ⟨1⟩) * x
def hidden (x : Int) := (StructureCases.addHelper x x) - x
def localAdd (x y : Int) := let add (a b : Int) := a + b; add x y - y
def directLambda (x y : Int) := (fun a b => a + b) x y - y
def localClosure (x y : Int) := let add (a : Int) := x + a; add y - y
def letInHead (x y : Int) := (let f := fun (a : Int) => x + a; f) y - y
def stillDepends (x y : Int) := let add (x : Int) := x + y; add x - 2 * y

-- Executable witnesses for operations that a naive syntax rule mishandles.
example : truncating 0 0 ≠ truncating 0 1 := by decide
example : differentUnknowns true 2 ≠ differentUnknowns false 2 := by decide
example : overloaded 0 ≠ overloaded 1 := by decide
example : alternateZero 0 ≠ alternateZero 1 := by decide
example : hidden 0 ≠ hidden 1 := by decide
example : stillDepends 0 0 ≠ stillDepends 0 1 := by decide
example : stillDepends 0 0 ≠ stillDepends 1 0 := by decide
example : StructureCases.ifSelect true 2 ≠ StructureCases.ifSelect false 2 := by decide

run_meta do
  let decls := [``DependencyCase.gate, ``DependencyCase.caller,
    ``StructureCases.ifSame, ``StructureCases.ifSelect, ``StructureCases.ifNested,
    ``StructureCases.letCancel, ``StructureCases.nestedCall,
    ``localAdd, ``directLambda, ``localClosure, ``letInHead, ``stillDepends,
    ``repeatCall, ``shared, ``absurd, ``boolGate, ``truncating, ``nonlinear,
    ``differentUnknowns, ``stillUsed, ``constrained, ``dependent, ``instanceArg,
    ``overloaded, ``alternateZero, ``hidden, ``natCancel, ``natEq, ``natZero]
  for decl in decls do
    let result ← SAInfluence.analyze decl
    IO.println s!"INFLUENCE:{decl}:{result.compress}"
end InfluenceTest
"""


@unittest.skipUnless(LEAN, "set SA_LEAN")
class InfluenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            base = Path(tmp)
            (base / "smt_route").mkdir()
            env = {**os.environ, "LEAN_PATH": str(base)}

            def run(cwd, *args):
                proc = subprocess.run([LEAN, *args], cwd=cwd, env=env, text=True,
                                      encoding="utf-8", capture_output=True, timeout=120)
                if proc.returncode or "PANIC" in proc.stderr + proc.stdout:
                    raise AssertionError(proc.stdout + proc.stderr)
                return proc.stdout

            run(ROOT, "-o", base / "smt_route/Influence.olean", "smt_route/Influence.lean")
            for name in ("DependencyCase", "StructureCases"):
                run(ROOT / "examples", "-o", base / f"{name}.olean", f"{name}.lean")
            src = base / "Probe.lean"
            src.write_text(PROBE, encoding="utf-8")
            cls.results = {}
            for line in run(base, src).splitlines():
                if line.startswith("INFLUENCE:"):
                    _, decl, data = line.split(":", 2)
                    cls.results[decl.split(".")[-1]] = json.loads(data)

    def check_findings(self, name, independent=(), extra=()):
        result = self.results[name]
        rows = result["findings"]
        self.assertCountEqual([(r["kind"], r.get("parameter_index")) for r in rows],
                              [("independent", i) for i in independent] +
                              [(kind, None) for kind in extra], name)
        for row in rows:
            self.assertEqual(row["status"], "proved")
            for key in ("reason", "expression", "path", "evidence"):
                self.assertTrue(row[key], (name, key))

    def test_interprocedural(self):
        self.check_findings("gate", [2])
        self.check_findings("caller", [0, 1, 2], ["always_true"])
        self.check_findings("nestedCall", [1])
        self.check_findings("repeatCall", [0, 1], ["constant"])
        self.assertEqual(self.results["nestedCall"]["stats"]["calls"], 2)
        self.assertEqual(self.results["repeatCall"]["stats"]["summary_hits"], 1)
        self.assertEqual(self.results["gate"]["findings"][0]["parameter"], "noise")
        trace = " ".join(self.results["nestedCall"]["findings"][0]["evidence"])
        for helper in ("addHelper", "subtractHelper"):
            self.assertIn(helper, trace)

    def test_control_flow_and_affine_comparison(self):
        for name, index in (("ifSame", 0), ("ifNested", 1), ("letCancel", 1),
                            ("shared", 1), ("boolGate", 1)):
            self.check_findings(name, [index])
        self.check_findings("absurd", [0], ["always_false"])

    def test_local_calls_and_direct_beta_reduction(self):
        for name in ("localAdd", "directLambda", "localClosure", "letInHead"):
            self.check_findings(name, [1])
            self.assertEqual(self.results[name]["stats"]["opaque_nodes"], 0)
        self.check_findings("stillDepends")

    def test_nat_uses_only_truncation_safe_rules(self):
        self.check_findings("natCancel", [1])
        self.check_findings("natEq", [1])
        self.check_findings("natZero", [0], ["constant"])
        self.check_findings("truncating")

    def test_no_unsound_cancellation_or_unknown_equality(self):
        for name in ("ifSelect", "truncating", "nonlinear", "differentUnknowns",
                     "stillUsed", "overloaded", "alternateZero", "hidden"):
            self.check_findings(name)
            self.assertTrue(self.results[name]["stats"]["supported"])

    def test_no_claims_about_constrained_inputs_or_instances(self):
        for name in ("constrained", "dependent", "instanceArg"):
            self.check_findings(name)
            self.assertFalse(self.results[name]["stats"]["supported"])


if __name__ == "__main__":
    unittest.main()
