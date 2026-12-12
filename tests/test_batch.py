"""Tests for batch reporting and real multi-target analysis."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from smt_route.batch import load_targets, summarize

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("SA_LEAN")
BLASTER = os.environ.get("SA_BLASTER")
Z3 = os.environ.get("SA_Z3")


class BatchValidationTest(unittest.TestCase):
    def test_duplicate_and_invalid_targets_are_rejected(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            path = Path(tmp) / "targets.json"
            target = {"module": "A", "declaration": "A.f"}
            for data in ({"schema_version": 1, "targets": [target, target]},
                         {"schema_version": True, "targets": [target]},
                         {"schema_version": 1, "targets": [{"module": "A", "declaration": "../x"}]}):
                path.write_text(json.dumps(data), encoding="utf-8")
                with self.assertRaises(ValueError):
                    load_targets(path)

    def test_missing_or_changed_results_never_become_complete(self):
        target = {"module": "A", "declaration": "A.f"}
        goal = {"declaration": "A.f", "kind": "independent", "parameter_index": 0,
                "goal": "original", "comparison": "ordinary", "defining_module": "A",
                "binders": [{"name": "x"}, {"name": "alt"}]}
        result = {**goal, "status": "unknown", "backend_status": "unknown"}
        self.assertEqual(summarize(target, [goal], [result])[0]["status"], "unknown")
        self.assertEqual(summarize(target, [goal], [result])[0]["parameter_name"], "x")
        concrete = {**result, "status": "falsified", "result_source": "concrete_testing",
                    "testing": {"status": "counterexample_found", "witness": {"left": []}}}
        self.assertEqual(summarize(target, [goal], [concrete])[0]["result_source"], "concrete_testing")
        for results in ([], [result, result], [{**result, "goal": "different"}], [{**result, "status": "made_up"}],
                        [{**result, "status": "valid"}],
                        [{**result, "status": "falsified", "result_source": "concrete_testing"}]):
            with self.assertRaises(ValueError):
                summarize(target, [goal], results)


@unittest.skipUnless(LEAN, "set SA_LEAN")
class BatchUnresolvedTest(unittest.TestCase):
    def test_export_aliases_preserve_requested_names_in_batch(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            source = temp / "AliasProbe.lean"
            source.write_text("import Lean\nnamespace AliasNS\ndef f (x : Nat) : Nat := x\nend AliasNS\nexport AliasNS (f)\n", encoding="utf-8")
            built = subprocess.run([LEAN, "-o", str(temp / "AliasProbe.olean"), str(source)], cwd=temp,
                                   capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
            targets = temp / "targets.json"
            entries = [{"module": "AliasProbe", "declaration": name} for name in ("f", "AliasNS.f")]
            targets.write_text(json.dumps({"schema_version": 1, "targets": entries}), encoding="utf-8")
            out = temp / "out"
            proc = subprocess.run([sys.executable, "-m", "smt_route.batch", "--lean", LEAN,
                "--project", str(temp), "--lean-path", str(temp), "--targets", str(targets),
                "--out", str(out)], cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=120)
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            report = json.loads((out / "batch.json").read_text(encoding="utf-8"))
            self.assertEqual(report["case_counts"], {"complete": 0, "unresolved": 2, "failed": 0})
            self.assertEqual([r["declaration"] for r in report["targets"]], ["f", "AliasNS.f"])
            self.assertTrue(all(r["canonical_declaration"] == "AliasNS.f" for r in report["targets"]))

    def test_missing_backend_is_reported_unresolved(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            targets = temp / "targets.json"
            targets.write_text(json.dumps({"schema_version": 1, "targets": [
                {"module": "ExtraCase", "declaration": "ExtraCase.natCheck"}]}), encoding="utf-8")
            out = temp / "out"
            proc = subprocess.run([sys.executable, "-m", "smt_route.batch", "--lean", LEAN,
                "--project", str(ROOT / "examples"), "--source-root", str(ROOT / "examples"),
                "--targets", str(targets), "--out", str(out)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120)
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            report = json.loads((out / "batch.json").read_text(encoding="utf-8"))
            self.assertEqual(report["case_counts"], {"complete": 0, "unresolved": 1, "failed": 0})
            self.assertEqual(report["goal_counts"]["not_run"], 3)


@unittest.skipUnless(all((LEAN, BLASTER, Z3)), "set SA_LEAN, SA_BLASTER and SA_Z3")
class BatchIntegrationTest(unittest.TestCase):
    def test_real_two_declarations_and_one_missing(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            cases = [{"module": "ExtraCase", "declaration": f"ExtraCase.{name}"}
                     for name in ("natCheck", "choice", "missing")]
            targets = temp / "targets.json"
            targets.write_text(json.dumps({"schema_version": 1, "targets": cases}), encoding="utf-8")
            out = temp / "out"
            proc = subprocess.run([sys.executable, "-m", "smt_route.batch", "--lean", LEAN,
                "--project", str(ROOT / "examples"), "--source-root", str(ROOT / "examples"),
                "--targets", str(targets), "--out", str(out), "--blaster-path", BLASTER, "--z3", Z3,
                "--timeout", "60", "--jobs", "2"], cwd=ROOT, capture_output=True, text=True,
                encoding="utf-8", timeout=300)
            self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
            report = json.loads((out / "batch.json").read_text(encoding="utf-8"))
            self.assertEqual(report["case_counts"], {"complete": 2, "unresolved": 0, "failed": 1})
            self.assertEqual(report["goal_counts"]["falsified"], 7)
            self.assertEqual([x["declaration"] for x in report["targets"]], [x["declaration"] for x in cases])
            self.assertEqual(report["targets"][2]["status"], "failed")
            self.assertTrue((out / report["targets"][2]["run_log"]).is_file())
            self.assertTrue((out / report["targets"][0]["directory"] / "results.json").is_file())
