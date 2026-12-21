"""Regression tests for bounded witness search. Set SA_LEAN for the integration checks."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from smt_route import ambiguity as amb


ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("SA_LEAN")


class ProtocolTest(unittest.TestCase):
    def test_invalid_name_and_budget_never_start_lean(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(subprocess, "run") as run:
            for name, budget in [('z"\n#eval', 100), ("z", 0), ("z", -5)]:
                row = amb.search("lean", Path(tmp), "A", "A.f", name, Path(tmp), {}, 60, budget)
                self.assertEqual(row["status"], "error")
                self.assertEqual(row["findings"], [])
            run.assert_not_called()

    def test_invalid_markers_and_unchanged_outputs(self):
        data = {"possible": 4, "tested": 2, "accepted": 2, "visited": 1,
                "witness": {"inputs": [], "outputs": [False, True], "output_name": "r",
                            "output_type": "Bool"}}
        line = "TAG:" + json.dumps(data)
        self.assertEqual(amb._parse("diagnostic\n" + line, "TAG:", "r", 4), data)
        for invalid in ["", line + "\n" + line, line.replace("[false, true]", "[true, true]"),
                        line.replace('"r"', '"other"'), 'TAG:{"tested":1}',
                        "TAG:" + json.dumps({**data, "witness": None})]:
            with self.subTest(log=invalid), self.assertRaises(ValueError):
                amb._parse(invalid, "TAG:", "r", 4)

    def test_timeout_or_error_does_not_produce_witness(self):
        with tempfile.TemporaryDirectory() as tmp:
            def search():
                return amb.search("lean", Path(tmp), "A", "f", "r", Path(tmp), {}, 10, 32)
            with patch.object(subprocess, "run", side_effect=subprocess.TimeoutExpired("lean", 10)):
                self.assertEqual(search()["status"], "timeout")
            failure = subprocess.CompletedProcess([], 1, "error: SA_AMBIGUITY_UNSUPPORTED bad type", "")
            with patch.object(subprocess, "run", return_value=failure):
                self.assertEqual(search()["status"], "unsupported")
            panic = subprocess.CompletedProcess([], 0, "PANIC at bad code", "")
            with patch.object(subprocess, "run", return_value=panic):
                self.assertEqual(search()["status"], "error")


@unittest.skipUnless(LEAN, "set SA_LEAN to the Lean 4.24.0 executable")
class LeanSearchTest(unittest.TestCase):
    def test_target_json_instances_cannot_change_witness_or_counts(self):
        # Import the custom instances before the engine is elaborated, just
        # as the CLI does. Both output values are checked independently.
        fixture = r"""
import Lean
open Lean
instance (priority := high) : ToJson (List Nat) where
  toJson xs := Json.arr ((xs.map fun n => Json.num (JsonNumber.fromNat (n + 10))).toArray)
instance (priority := high) : ToJson (Array Nat) := ⟨fun _ => .null⟩
instance (priority := high) : ToJson (List Bool) := ⟨fun _ => .null⟩
instance (priority := high) : ToJson (Array Json) := ⟨fun _ => .null⟩
instance (priority := high) : ToJson Nat := ⟨fun _ => .null⟩
instance (priority := high) : ToJson Int := ⟨fun _ => .null⟩
instance (priority := high) : ToJson Bool := ⟨fun _ => .null⟩
instance (priority := high) : ToJson String := ⟨fun _ => .null⟩
def weak (x : Nat) (y : Int) (b : Bool) (xs : Array Nat) (ys : List Bool)
    (r : List Nat) : Prop :=
  x = 0 ∧ y = 0 ∧ b = false ∧ xs = #[] ∧ ys = [] ∧ (r = [0] ∨ r = [1])
example : weak 0 0 false #[] [] [0] := by unfold weak; decide
example : weak 0 0 false #[] [] [1] := by unfold weak; decide
example : ¬weak 0 0 false #[] [] [10] := by unfold weak; decide
example : ¬weak 0 0 false #[] [] [11] := by unfold weak; decide
"""
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            (out / "CustomJson.lean").write_text(fixture, encoding="utf-8")
            subprocess.run([LEAN, "CustomJson.lean", "-o", "CustomJson.olean"], cwd=out,
                           check=True, timeout=90, capture_output=True)
            env = {**os.environ, "LEAN_PATH": str(out)}
            result = amb.search(LEAN, out, "CustomJson", "weak", "r", out, env, 90, 8)
            self.assertEqual(result["status"], "found", result)
            self.assertEqual(result["stats"]["tested"], 3)
            self.assertEqual(result["stats"]["accepted"], 2)
            self.assertEqual(result["witness"]["outputs"], [[0], [1]])
            inputs = result["witness"]["inputs"]
            self.assertEqual([x["name"] for x in inputs], ["x", "y", "b", "xs", "ys"])
            self.assertEqual([x["value"] for x in inputs], [0, 0, False, [], []])
            self.assertIs(inputs[2]["value"], False)

    def test_weak_array_spec_and_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            examples = ROOT / "examples"
            subprocess.run([LEAN, "AmbiguityCases.lean", "-o", str(out / "AmbiguityCases.olean")],
                           cwd=examples, check=True, timeout=90, capture_output=True)
            env = {**os.environ, "LEAN_PATH": str(out)}
            result = amb.search(LEAN, examples, "AmbiguityCases", "AmbiguityCases.firstIndices",
                                "result", out, env, 90, 4096)
            self.assertEqual(result["status"], "found", result)
            witness = result["witness"]
            self.assertEqual(witness["inputs"][0]["value"], [0, 0, 1])
            self.assertEqual(witness["outputs"], [[0, 0, 1], [0, 1, 0]])
            self.assertEqual(result["findings"][0]["status"], "witness")
            self.assertIn("sa_ambiguity%", (out / result["source"]).read_text(encoding="utf-8"))
            self.assertIn("SA_AMBIGUITY_", (out / result["log"]).read_text(encoding="utf-8"))

    def test_domain_and_precondition_handling(self):
        fixture = (ROOT / "examples" / "AmbiguityCases.lean").read_text(encoding="utf-8")
        engine = amb.ENGINE.read_text(encoding="utf-8")
        checks = [
            ("tooLoose", "answer", 4096),
            ("exact", "answer", 4096),
            ("guarded", "y", 4096),
            ("impossible", "_y", 4096),
            ("sameOrder", "result", 9000),
            ("booleanList", "result", 4096),
            ("tooLoose", "answer", 1),
        ]
        commands = [
            f'#eval sa_ambiguity% AmbiguityCases.{name} "{parameter}" {budget} "ROW{i}:"'
            for i, (name, parameter, budget) in enumerate(checks)
        ]
        src = (engine + "\n" + fixture.replace("import Std", "") + "\n" + "\n".join(commands))
        proc = subprocess.run([LEAN, "--stdin"], input=src, encoding="utf-8", capture_output=True,
                              timeout=90)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        loose, exact, guard, impossible, repaired, list_case, small = [
            amb._parse(proc.stdout, f"ROW{i}:", param, budget)
            for i, (_, param, budget) in enumerate(checks)
        ]
        self.assertEqual(loose["witness"]["outputs"], [0, 1])
        self.assertIsNone(exact["witness"])
        self.assertEqual(exact["tested"], 36)
        self.assertEqual(guard["witness"]["inputs"][0]["value"], 1)
        self.assertEqual(guard["witness"]["outputs"], [2, 3])
        self.assertEqual(impossible["accepted"], 0)
        self.assertIsNone(repaired["witness"])
        self.assertEqual(repaired["tested"], 7225)
        self.assertEqual(list_case["witness"]["outputs"], [[False], [True]])
        self.assertIsNone(small["witness"])
        self.assertEqual(small["tested"], 1)


if __name__ == "__main__":
    unittest.main()
