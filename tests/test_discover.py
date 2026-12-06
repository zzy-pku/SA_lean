"""Discovery from Lean module metadata and integration with batch input."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from tests.benchmark import compare_case

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("SA_LEAN")
BLASTER = os.environ.get("SA_BLASTER")
Z3 = os.environ.get("SA_Z3")


@unittest.skipUnless(LEAN, "set SA_LEAN")
class DiscoveryIntegrationTest(unittest.TestCase):
    def test_missing_module_does_not_produce_target_list(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            out = temp / "out"
            proc = subprocess.run([sys.executable, "-m", "smt_route.discover", "--lean", LEAN,
                "--project", str(temp), "--module", "MissingModule", "--out", str(out)],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=120)
            self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
            self.assertFalse((out / "targets.json").exists())
            self.assertTrue((out / "discover.log").is_file())

    def test_discovery_filters_imports_and_produces_batch_input(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            (temp / "Dep.lean").write_text("namespace Dep\ndef imported (n : Nat) := n + 1\nend Dep\n", encoding="utf-8")
            source = temp / "Fixture.lean"
            source.write_text("""import Dep
namespace Explicit
private def hidden (n : Nat) := n
def visible (n : Nat) := Dep.imported n
abbrev synonym (n : Nat) := n
def prime' (n : Nat) := n
unsafe def unsafeValue (n : Nat) := n
opaque opaqueValue : Nat := 0
theorem theoremValue : True := trivial
end Explicit
namespace Other
def otherValue (n : Nat) := n
end Other
inductive Generated where | a | b
""", encoding="utf-8")
            env = {**os.environ, "LEAN_PATH": str(temp)}
            for name in ("Dep", "Fixture"):
                built = subprocess.run([LEAN, "-o", str(temp / f"{name}.olean"), str(temp / f"{name}.lean")],
                    cwd=temp, env=env, capture_output=True, text=True, encoding="utf-8")
                self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
            out = temp / "discover"
            proc = subprocess.run([sys.executable, "-m", "smt_route.discover", "--lean", LEAN,
                "--project", str(temp), "--lean-path", str(temp), "--module", "Fixture", "--namespace", "Explicit",
                "--out", str(out)], cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=120)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            report = json.loads((out / "discovery.json").read_text(encoding="utf-8"))
            candidates = {x["declaration"]: x for x in report["candidates"]}
            self.assertEqual(set(candidates), {"Explicit.visible", "Explicit.synonym", "Explicit.unsafeValue"})
            self.assertFalse(candidates["Explicit.unsafeValue"]["definition_safe"])
            self.assertTrue(candidates["Explicit.visible"]["definition_safe"])
            excluded = report["excluded"]
            self.assertTrue(any(x["excluded_reason"] == "private" for x in excluded))
            self.assertTrue(any(x["declaration"] == "Explicit.prime'" and x["excluded_reason"] == "unsupported_identifier" for x in excluded))
            self.assertTrue(any(x["declaration"] == "Other.otherValue" and x["excluded_reason"] == "outside_namespace" for x in excluded))
            self.assertFalse(any(x["declaration"] == "Dep.imported" for x in [*excluded, *report["candidates"]]))
            self.assertFalse(any(x["declaration"] in {"Explicit.opaqueValue", "Explicit.theoremValue"} for x in [*excluded, *report["candidates"]]))
            self.assertEqual(report["freshness"], "not_checked")
            batch = temp / "batch"
            proc = subprocess.run([sys.executable, "-m", "smt_route.batch", "--lean", LEAN,
                "--project", str(temp), "--source-root", str(temp), "--lean-path", str(temp),
                "--targets", str(out / "targets.json"), "--out", str(batch), "--jobs", "2"],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=180)
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            summary = json.loads((batch / "batch.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["case_counts"], {"complete": 0, "unresolved": 3, "failed": 0})
            self.assertTrue(all(x["status"] == "unresolved" for x in summary["targets"]))


@unittest.skipUnless(all((LEAN, BLASTER, Z3)), "set SA_LEAN, SA_BLASTER and SA_Z3")
class DiscoveryBackendIntegrationTest(unittest.TestCase):
    def test_discover_and_solve_original_examples(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            source = temp / "DependencyCase.lean"
            source.write_text((ROOT / "examples" / "DependencyCase.lean").read_text(encoding="utf-8"), encoding="utf-8")
            built = subprocess.run([LEAN, "-o", str(temp / "DependencyCase.olean"), str(source)],
                cwd=temp, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
            discovery = temp / "discovery"
            proc = subprocess.run([sys.executable, "-m", "smt_route.discover", "--lean", LEAN,
                "--project", str(temp), "--lean-path", str(temp), "--module", "DependencyCase",
                "--out", str(discovery)], cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=120)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            targets = json.loads((discovery / "targets.json").read_text(encoding="utf-8"))["targets"]
            self.assertEqual({t["declaration"] for t in targets}, {"DependencyCase.gate", "DependencyCase.caller"})
            out = temp / "batch"
            proc = subprocess.run([sys.executable, "-m", "smt_route.batch", "--lean", LEAN,
                "--project", str(temp), "--source-root", str(temp), "--lean-path", str(temp),
                "--targets", str(discovery / "targets.json"), "--out", str(out), "--jobs", "2",
                "--blaster-path", BLASTER, "--z3", Z3, "--timeout", "60"],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=300)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            summary = json.loads((out / "batch.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["case_counts"], {"complete": 2, "unresolved": 0, "failed": 0})
            self.assertEqual(summary["goal_counts"], {"valid": 5, "falsified": 5, "unknown": 0, "error": 0, "not_run": 0})
            labels = json.loads((ROOT / "tests" / "expected_results.json").read_text(encoding="utf-8"))["cases"]
            for record in summary["targets"]:
                expected = next(case for case in labels if case["declaration"] == record["declaration"])
                results = json.loads((out / record["directory"] / "results.json").read_text(encoding="utf-8"))
                self.assertTrue(all(item["grade"] == "match" for item in compare_case(expected, results)))
