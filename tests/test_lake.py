"""Lake workspace integration; set SA_LEAN, SA_LAKE, SA_BLASTER and SA_Z3."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import patch

from smt_route import analyze

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("SA_LEAN")
LAKE = os.environ.get("SA_LAKE")
BLASTER = os.environ.get("SA_BLASTER")
Z3 = os.environ.get("SA_Z3")


class LakeConfigurationTest(unittest.TestCase):
    def test_mismatched_lean_toolchain_stops_before_build(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            project = Path(tmp)
            out = project / "out"
            argv = ["analyze", "--lean", str(project / "lean"), "--lake", str(project / "lake"),
                    "--project", str(project), "--module", "Example", "--decl", "Example.f", "--out", str(out)]
            calls = []
            def stub(command, **kwargs):
                calls.append(command)
                if command[-1] == "env":
                    return SimpleNamespace(returncode=0, stdout="LEAN_PATH=/workspace\nLEAN_GITHASH=lakehash\n", stderr="")
                if command[-1] == "--githash":
                    return SimpleNamespace(returncode=0, stdout="differenthash\n", stderr="")
                self.fail(f"unexpected command: {command}")
            with patch("smt_route.lean_env.run", side_effect=stub), patch("sys.argv", argv):
                with self.assertRaisesRegex(RuntimeError, "different Lean toolchains"):
                    analyze.main()
            self.assertEqual(len(calls), 2)
            self.assertFalse((out / "goals.json").exists())


@unittest.skipUnless(all((LEAN, LAKE, BLASTER, Z3)), "set SA_LEAN, SA_LAKE, SA_BLASTER and SA_Z3")
class LakeIntegrationTest(unittest.TestCase):
    def test_rebuilds_changed_dependency_and_rejects_build_failure(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            project = Path(tmp)
            (project / "Example").mkdir()
            (project / "lakefile.lean").write_text(
                "import Lake\nopen Lake DSL\npackage TestProject\n@[default_target]\nlean_lib Example\n", encoding="utf-8")
            helper = project / "Example" / "Helper.lean"
            helper.write_text("namespace Example\ndef helper (x : Nat) : Nat := x\nend Example\n", encoding="utf-8")
            (project / "Example.lean").write_text(
                "import Example.Helper\nnamespace Example\ndef target (x : Nat) : Nat := helper x\nend Example\n", encoding="utf-8")
            built = subprocess.run([LAKE, "build", "+Example:olean"], cwd=project, capture_output=True,
                                   text=True, encoding="utf-8", timeout=120)
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
            stale = project / "stale"
            shutil.copytree(project / ".lake" / "build" / "lib" / "lean", stale)
            helper.write_text("namespace Example\ndef helper (_x : Nat) : Nat := 7\nend Example\n", encoding="utf-8")
            common = [sys.executable, str(ROOT / "smt_route" / "analyze.py"), "--lean", LEAN, "--lake", LAKE,
                      "--project", str(project), "--module", "Example", "--decl", "Example.target",
                      "--blaster-path", BLASTER, "--z3", Z3, "--timeout", "60"]
            # Inherited stale paths must not take precedence over Lake's build.
            env = {**os.environ, "LEAN_PATH": str(stale)}
            out = project / "result"
            proc = subprocess.run([*common, "--out", str(out)], cwd=ROOT, env=env,
                                  capture_output=True, text=True, encoding="utf-8", timeout=300)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            results = json.loads((out / "results.json").read_text(encoding="utf-8"))
            self.assertEqual([(x["kind"], x["status"]) for x in results],
                             [("constant", "valid"), ("independent", "valid")])
            manifest = json.loads((out / "manifest.json").read_text(encoding="utf-8"))
            self.assertEqual(manifest["target_build"]["mode"], "lake")
            self.assertEqual(manifest["target_build"]["status"], "built")
            self.assertEqual(manifest["defining_module"], "Example")
            self.assertNotIn(str(stale), manifest["lean_path"])
            self.assertTrue((out / "lake-build.log").is_file())
            helper.write_text("namespace Example\ndef helper : Nat := missingName\nend Example\n", encoding="utf-8")
            failed = project / "failed"
            proc = subprocess.run([*common, "--out", str(failed)], cwd=ROOT, env=env,
                                  capture_output=True, text=True, encoding="utf-8", timeout=300)
            self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
            self.assertFalse((failed / "goals.json").exists())
            self.assertEqual(json.loads((failed / "manifest.json").read_text(encoding="utf-8"))["target_build"]["status"], "error")
            self.assertIn("missingName", (failed / "lake-build.log").read_text(encoding="utf-8"))
