"""Compare the generated statements to independently written Lean specifications."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from smt_route.testing import Unsupported, generate_cases, render_test

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("SA_LEAN")


class SharedValueTests(unittest.TestCase):
    def test_repeated_bounds_use_identical_values_under_both_sizes(self):
        nat = {"type_shape": {"kind": "base", "name": "Nat"}, "binder_info": "implicit"}
        def slot(src, k):
            return {"type_shape": {"kind": "fin_from_nat", "parameter_index": src, "offset": k},
                    "binder_info": "explicit"}
        bs = [nat, slot(0, 0), slot(0, 1), nat, slot(3, 0), slot(3, 1)]
        goal = {"declaration": "Demo.slots", "definition_safe": True, "kind": "independent",
                "parameter_index": 0, "parameter_count": 3, "comparison": "shared_value_projected",
                "binders": bs}
        cases = generate_cases(goal, 12)
        self.assertGreater(len(cases), 3)
        for case in cases:
            a, b = case["left"], case["right"]
            self.assertNotEqual(a[0], b[0])
            for j in (1, 2):
                self.assertEqual(a[j].split(",")[0], b[j].split(",")[0])
        code = render_test("Demo", goal, cases, "probe")
        self.assertIn("@Demo.slots", code)
        self.assertIn(").val", code)
        with self.assertRaises(Unsupported):
            generate_cases({**goal, "binders": bs[:-1] + [slot(0, 1)]}, 8)


@unittest.skipUnless(LEAN, "set SA_LEAN")
class ComparisonGoalsTest(unittest.TestCase):
    def test_semantic_and_strict_statements(self):
        defs = """import smt_route.Goals
def checkBounded (x y : Nat) (_h : x ≤ y) : Prop := x = y
def slots (n : Nat) (s : Fin n) : Bool := s.val + 1 == n
def withBound (n : Nat) (v : {k : Nat // k < n}) : Fin n := ⟨v.val, v.property⟩
def output (n : Nat) : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
def varying (n : Nat) : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
def other (n : Nat) (v : Vector Nat n) := v.toArray
def chained (x : Nat) (h : x > 0) (a : Fin x) (h' : a.val < x) := a.val
"""
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            base = Path(tmp)
            (base / "smt_route").mkdir()
            env = {**os.environ, "LEAN_PATH": str(base)}
            def run(*args):
                p = subprocess.run([LEAN, *args], cwd=ROOT, env=env, capture_output=True, text=True,
                                   encoding="utf-8", timeout=120)
                self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
                self.assertNotIn("PANIC", p.stdout + p.stderr)
                return p.stdout
            run("-o", base / "smt_route/Goals.olean", ROOT / "smt_route/Goals.lean")
            src = base / "Check.lean"
            names = ("checkBounded", "slots", "withBound", "output", "varying", "other", "chained")
            src.write_text(defs + "".join(f"#semantic_goals {n}\n" for n in names)
                           + '#semantic_goals_strict "legacy" slots\n', encoding="utf-8")
            lines = run(src).splitlines()
            gs = [json.loads(s.split(":", 1)[1]) for s in lines if s.startswith("SA_GOAL:")]
            g = {(r["declaration"], r["parameter_index"]): r for r in gs if r["kind"] != "always_false"}
            strict = [json.loads(s.split(":", 1)[1]) for s in lines if s.startswith("SA_GOAL_legacy:")]
            self.assertEqual(strict[1]["comparison"], "heterogeneous_fiberwise")
            self.assertEqual(g["checkBounded", 0]["comparison"], "proof_guarded")
            self.assertEqual(g["checkBounded", 0]["binders"][2]["role"], "proof")
            self.assertEqual(g["slots", 0]["comparison"], "shared_value")
            self.assertEqual(g["withBound", 0]["comparison"], "shared_value_projected")
            self.assertEqual(g["other", 0]["comparison"], "heterogeneous_fiberwise")
            self.assertIsNone(g["varying", 0]["preprocessing"])
            self.assertIsNone(g["varying", None]["preprocessing"])
            self.assertEqual(g["output", None]["comparison"], "projected")
            self.assertEqual(g["chained", 0]["comparison"], "shared_value")
            self.assertEqual([b["role"] for b in g["chained", 0]["binders"][4:]],
                             ["data", "proof", "data", "proof"])
            specs = {
                ("checkBounded", 0): "∀ x y (h : x ≤ y) x' (h' : x' ≤ y), checkBounded x y h ↔ checkBounded x' y h'",
                ("slots", 0): "∀ n (s : Fin n) m (t : Fin m), s.val = t.val → slots n s = slots m t",
                ("withBound", 0): "∀ n (v : {k : Nat // k < n}) m (w : {k : Nat // k < m}), "
                                  "v.val = w.val → (withBound n v).val = (withBound m w).val",
                ("output", None): "∀ n m, (output n).val = (output m).val",
            }
            checks = "".join(f"example : ({g[k]['goal']}) = ({spec}) := rfl\n" for k, spec in specs.items())
            src.write_text(defs + checks + "".join(f"#check (show Prop from ({r['goal']}))\n"
                                                     for r in gs + strict), encoding="utf-8")
            run(src)

    @unittest.skipUnless(os.environ.get("SA_BLASTER") and os.environ.get("SA_Z3"), "requires backend")
    def test_standard_proof_inputs_and_distinct_instances(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            path = Path(tmp)
            targets = [{"module": "Init.Data.Int.DivMod.Basic", "declaration": "Int.divExact"},
                       {"module": "FunctionCases", "declaration": "FunctionCases.withInstance"}]
            spec = path / "targets.json"
            spec.write_text(json.dumps({"schema_version": 1, "targets": targets}), encoding="utf-8")
            subprocess.run([LEAN, "-o", path / "FunctionCases.olean", "FunctionCases.lean"],
                           cwd=ROOT / "examples", capture_output=True, check=True, timeout=120)
            p = subprocess.run([sys.executable, "-m", "smt_route.batch", "--lean", LEAN, "--project", tmp,
                                "--targets", spec, "--out", path / "out", "--lean-path", tmp, "--jobs", "2",
                                "--timeout", "120", "--blaster-path", os.environ["SA_BLASTER"],
                                "--z3", os.environ["SA_Z3"]], cwd=ROOT, capture_output=True, text=True,
                               encoding="utf-8", timeout=600)
            self.assertEqual(p.returncode, 2, p.stdout + p.stderr)
            def results(i):
                return json.loads((path / f"out/case-{i:04}/results.json").read_text(encoding="utf-8"))
            self.assertEqual([r["status"] for r in results(0)], ["falsified"] * 3 + ["valid"])
            self.assertEqual([r["comparison"] for r in results(0)[1:3]], ["proof_guarded"] * 2)
            instance = results(1)[2]
            self.assertEqual(instance["status"], "error")
            self.assertIn("erases distinct instances", instance["backend_reason"])
