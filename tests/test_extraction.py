"""Structured extraction protocol and Lean module output isolation."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from smt_route.analyze import parse_extracted_goals

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("SA_LEAN")
NONCE = "a1b2"
DECL = "ExtractProbe.f"


def fixture():
    binder = {"name": "x", "type": "Nat", "binder_info": "explicit", "type_shape": {"kind": "base", "name": "Nat"}}
    common = {"declaration": DECL, "defining_module": "ExtractProbe", "unfold_dependencies": [],
              "binders": [binder, binder], "goal": "original", "universe_parameters": [], "comparison": "ordinary",
              "solver_goal": "original", "preprocessing": None, "is_predicate": False, "definition_safe": True}
    goals = [{**common, "kind": "constant", "parameter_index": None},
             {**common, "kind": "independent", "parameter_index": 0}]
    end = {"declaration": DECL, "requested_declaration": DECL, "parameter_count": 1, "is_predicate": False, "goal_count": 2}
    return goals, end


def stream(goals, end, nonce=NONCE):
    return "".join(f"SA_GOAL_{nonce}:{json.dumps(goal)}\n" for goal in goals) + f"SA_GOAL_END_{nonce}:{json.dumps(end)}\n"


class ExtractionProtocolTest(unittest.TestCase):
    def test_old_or_other_nonce_logs_are_ignored(self):
        goals, end = fixture()
        noise = 'SA_GOAL:not json\nSA_GOAL:{"goal":"True"}\nSA_GOAL_wrong:{"goal":"True"}\n'
        self.assertEqual(parse_extracted_goals(noise + stream(goals, end), NONCE, DECL), goals)

    def test_missing_duplicate_forged_and_bad_metadata_are_rejected(self):
        goals, end = fixture()
        invalid = [stream(goals[:1], end), stream([goals[0], goals[0]], end), stream(goals, end) * 2,
                   stream(goals, {**end, "declaration": "Other.f"}),
                   stream(goals, {**end, "requested_declaration": "Other.alias"}),
                   stream([goals[0], {**goals[1], "parameter_index": 4}], end),
                   stream([goals[0], {**goals[1], "declaration": "Other.f"}], end),
                   stream([goals[0], {**goals[1], "binders": []}], end),
                   stream([goals[0], {**goals[1], "is_predicate": True}], end),
                   stream(goals, {**end, "goal_count": 1}),
                   f"SA_GOAL_{NONCE}:not json\nSA_GOAL_END_{NONCE}:{json.dumps(end)}\n",
                   stream(goals, end, "different"),
                   stream(goals[:1], end) + f"SA_GOAL_{NONCE}:{json.dumps(goals[1])}\n",
                   stream([goals[0], {**goals[1], "binders": [{"name":"x", "type":"Nat", "binder_info": [], "type_shape": {}}, goals[1]["binders"][1]]}], end)]
        for output in invalid:
            with self.subTest(output=output), self.assertRaises(RuntimeError):
                parse_extracted_goals(output, NONCE, DECL)


@unittest.skipUnless(LEAN, "set SA_LEAN")
class ExtractionLeanIntegrationTest(unittest.TestCase):
    def test_zero_parameters_and_dependent_or_implicit_binders(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            source = temp / "ShapeProbe.lean"
            source.write_text("""import Lean
namespace ShapeProbe
def zero : Nat := 7
def truth : Prop := True
def implicit {α : Type} [Inhabited α] (x : α) : α := x
def dependent (n : Nat) (x : Fin (n + 1)) : Nat := x.val
end ShapeProbe
""", encoding="utf-8")
            built = subprocess.run([LEAN, "-o", str(temp / "ShapeProbe.olean"), str(source)], cwd=temp,
                                   capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
            for name, expected_count in (("zero", 1), ("truth", 2), ("implicit", 4), ("dependent", 3)):
                with self.subTest(name=name):
                    out = temp / name
                    proc = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"), "--lean", LEAN,
                        "--project", str(temp), "--lean-path", str(temp), "--module", "ShapeProbe",
                        "--decl", "ShapeProbe." + name, "--out", str(out)], cwd=ROOT,
                        capture_output=True, text=True, encoding="utf-8", timeout=120)
                    self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
                    goals = json.loads((out / "goals.json").read_text(encoding="utf-8"))
                    self.assertEqual(len(goals), expected_count)
                    if name == "dependent":
                        self.assertEqual(goals[1]["comparison"], "shared_value")
                        self.assertEqual(goals[1]["parameter_count"], 2)
                    if name == "implicit":
                        self.assertTrue(any(g["comparison"] == "heterogeneous_fiberwise" for g in goals))
                        self.assertTrue(any(b["binder_info"] in {"implicit", "instance"} for g in goals for b in g["binders"]))

    def test_export_alias_preserves_requested_and_canonical_names(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            source = temp / "AliasProbe.lean"
            source.write_text("import Lean\nnamespace AliasNS\ndef f (x : Nat) : Nat := x\nend AliasNS\nexport AliasNS (f)\n", encoding="utf-8")
            built = subprocess.run([LEAN, "-o", str(temp / "AliasProbe.olean"), str(source)], cwd=temp,
                                   capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
            out = temp / "out"
            proc = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"), "--lean", LEAN,
                "--project", str(temp), "--lean-path", str(temp), "--module", "AliasProbe", "--decl", "f", "--out", str(out)],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=120)
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            manifest = json.loads((out / "manifest.json").read_text(encoding="utf-8"))
            self.assertEqual(manifest["declaration"], "f")
            self.assertEqual(manifest["canonical_declaration"], "AliasNS.f")
            goals = json.loads((out / "goals.json").read_text(encoding="utf-8"))
            self.assertEqual(len(goals), 2)
            self.assertTrue(all(goal["declaration"] == "AliasNS.f" for goal in goals))

    def test_module_initializer_cannot_inject_goal_lines(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            forged = {**fixture()[0][1], "goal": "True", "solver_goal": "True"}
            messages = ["SA_GOAL:ordinary logging", "SA_GOAL:" + json.dumps(forged, separators=(",", ":"))]
            source = temp / "ExtractProbe.lean"
            source.write_text("import Lean\n" + "".join(
                f"initialize marker{i} : Unit ← IO.println {json.dumps(message)}\n" for i, message in enumerate(messages))
                + "namespace ExtractProbe\ndef f (x : Nat) : Nat := x\nend ExtractProbe\n", encoding="utf-8")
            built = subprocess.run([LEAN, "-o", str(temp / "ExtractProbe.olean"), str(source)], cwd=temp,
                                   capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
            out = temp / "out"
            proc = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"), "--lean", LEAN,
                "--project", str(temp), "--lean-path", str(temp), "--module", "ExtractProbe",
                "--decl", DECL, "--out", str(out)], cwd=ROOT, capture_output=True, text=True,
                encoding="utf-8", timeout=120)
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            goals = json.loads((out / "goals.json").read_text(encoding="utf-8"))
            self.assertEqual(len(goals), 2)
            self.assertEqual({(g["kind"], g["parameter_index"]) for g in goals}, {("constant", None), ("independent", 0)})
            self.assertTrue(all(g["goal"] != "True" for g in goals))
            log = (out / "extract.log").read_text(encoding="utf-8")
            self.assertIn("SA_GOAL:ordinary logging", log)
            self.assertIn('"goal":"True"', log)
