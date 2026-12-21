"""Conservative boundaries of the finite SMT backend."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import Mock

from smt_route import finite

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("SA_LEAN")


class FiniteTableTest(unittest.TestCase):
    def setUp(self):
        sub = {"binder_info": "implicit", "type_shape": {"kind": "subtype"}}
        flag = {"binder_info": "explicit", "type_shape": {"kind": "base", "name": "Bool"}}
        self.goal = {"declaration": "f", "kind": "independent", "parameter_index": 0,
                     "comparison": "ordinary", "definition_safe": True, "universe_parameters": [],
                     "is_predicate": False, "binders": [sub, flag, sub]}
        self.table = {"declaration": "f", "domains": [{"kind": "int_interval", "lo": -1, "hi": 1},
                                                    {"kind": "bool"}],
                      "output_kind": "int", "outputs": [-1, 4, -1, 4, -1, 5]}

    def test_only_ordinary_closed_candidates(self):
        self.assertTrue(finite.eligible(self.goal))
        for key, value in [("comparison", "heterogeneous_fiberwise"), ("definition_safe", False),
                           ("universe_parameters", ["u"])]:
            self.assertFalse(finite.eligible({**self.goal, key: value}))

    def test_reject_mismatched_incomplete_or_excessive_tables(self):
        for change in [{"declaration": "g"}, {"outputs": [0] * 5}, {"outputs": [False] * 6},
                       {"output_kind": "prop"}, {"domains": self.table["domains"][::-1]},
                       {"domains": [{"kind": "int_interval", "lo": 1, "hi": 513}, {"kind": "bool"}],
                        "outputs": [0] * 1026}]:
            with self.assertRaises(ValueError):
                finite.validate({**self.table, **change}, self.goal)

    def test_share_unchanged_inputs_and_handle_negative_values(self):
        axes = finite.validate(self.table, self.goal)
        query = finite.query(axes, self.table["outputs"], self.goal)
        self.assertIn("(<= (- 1) b0 1)", query)
        self.assertIn("(distinct (f a0 a1) (f b0 a1))", query)
        self.assertEqual(finite.witness(axes, self.table, self.goal),
                         [{"inputs": [-1, True], "output": 4}, {"inputs": [1, True], "output": 5}])

    def test_no_conclusion_on_solver_failure_or_disagreement(self):
        with tempfile.TemporaryDirectory() as tmp:
            run = Mock()
            for text in ("unsat", "unknown", "sat\nunsat"):
                run.return_value = subprocess.CompletedProcess([], 0, text, "")
                result = finite.solve(run, "lean", "z3", "A", "f", Path(tmp), self.goal, 0, {"table": self.table})
                self.assertIn(result["status"], ("error", "unknown"))


@unittest.skipUnless(LEAN, "set SA_LEAN for kernel reduction")
class FiniteLeanTest(unittest.TestCase):
    def test_interval_alias_and_rejection_boundaries(self):
        code = (ROOT / "smt_route" / "Finite.lean").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "Probe.lean"
            src.write_text(code + """
def Small := {x : Int // -1 ≤ x ∧ x ≤ 1}
def projectSmall (x : Small) := x.val
def strictBound (x : {x : Int // 0 < x ∧ x ≤ 3}) := x.val
def hole (x : {x : Int // 0 ≤ x ∧ x ≤ 3 ∧ x ≠ 1}) := x.val
def tooBig (x : {x : Int // 0 ≤ x ∧ x ≤ 512}) (b : Bool) := if b then x.val else 0
#sa_table "ok" projectSmall
#sa_table "strict" strictBound
#sa_table "hole" hole
#sa_table "big" tooBig
""", encoding="utf-8")
            proc = subprocess.run([LEAN, str(src)], cwd=tmp, capture_output=True, text=True,
                                  encoding="utf-8", timeout=90)
            self.assertNotEqual(proc.returncode, 0)
            lines = [s for s in proc.stdout.splitlines() if s.startswith("SA_TABLE_")]
            self.assertEqual(len(lines), 1, proc.stdout + proc.stderr)
            self.assertTrue(lines[0].startswith("SA_TABLE_ok:"))
            self.assertEqual(json.loads(lines[0].split(":", 1)[1])["outputs"], [-1, 0, 1])
            self.assertIn("kernel reduction mismatch", proc.stdout)
            self.assertIn("finite input product exceeds limit", proc.stdout)
