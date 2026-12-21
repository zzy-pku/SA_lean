"""Integration tests: set SA_LEAN to an installed Lean executable."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from tests.benchmark import compare_case
from smt_route.analyze import select_solver_goal
from smt_route.testing import generate_cases

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("SA_LEAN")


class BenchmarkComparisonTest(unittest.TestCase):
    def test_original_goal_is_preserved_when_preprocessing_disabled(self):
        goal = {"goal": "original", "solver_goal": "True", "preprocessing": "unused_in_elaborated_body"}
        self.assertEqual(select_solver_goal(goal, False), ("True", True))
        self.assertEqual(select_solver_goal(goal, True), ("original", False))
        self.assertEqual(select_solver_goal({"goal": "original"}, False), ("original", False))

    def test_match_mismatch_and_unresolved_are_distinct(self):
        case = {"declaration": "Example.f", "expected": {"constant": "valid", "independent:0": "falsified", "independent:1": "valid"}}
        results = [{"declaration": "Example.f", "kind": "constant", "parameter_index": None, "status": "valid"},
                   {"declaration": "Example.f", "kind": "independent", "parameter_index": 0, "status": "valid"},
                   {"declaration": "Example.f", "kind": "independent", "parameter_index": 1, "status": "error"}]
        self.assertEqual([r["grade"] for r in compare_case(case, results)], ["match", "mismatch", "unresolved"])

    def test_missing_goal_and_changed_comparison_are_not_scored(self):
        case = {"declaration": "Example.f", "expected": {"constant": "valid"}}
        with self.assertRaises(ValueError):
            compare_case(case, [])
        with self.assertRaises(ValueError):
            compare_case(case, [{"declaration": "Example.f", "kind": "constant", "parameter_index": None, "status": "valid", "comparison": "heterogeneous"}])


@unittest.skipUnless(LEAN, "set SA_LEAN to run Lean integration tests")
class GoalGenerationTest(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("SA_BLASTER") and os.environ.get("SA_Z3"),
                         "set SA_BLASTER and SA_Z3 for Fin fallback")
    def test_real_fin_fallback_against_labels(self):
        labels = json.loads((ROOT / "tests" / "expected_results.json").read_text(encoding="utf-8"))["cases"]
        for name in ("dependent", "lastSlot", "dependentResult", "isMarker"):
            declaration = "FunctionCases." + name
            case = next(c for c in labels if c["declaration"] == declaration)
            with self.subTest(name=name), tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
                out = Path(tmp) / "analysis"
                proc = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"),
                    "--lean", LEAN, "--project", str(ROOT), "--source-root", str(ROOT / "examples"),
                    "--module", "FunctionCases", "--decl", declaration, "--out", str(out),
                    "--blaster-path", os.environ["SA_BLASTER"], "--z3", os.environ["SA_Z3"],
                    "--timeout", "120", "--test-timeout", "90", "--test-budget", "8"],
                    cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=480)
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                results = json.loads((out / "results.json").read_text(encoding="utf-8"))
                for row in compare_case(case, results):
                    self.assertEqual(row["grade"], "match")
                    if row["expected"] == "valid":
                        self.assertEqual(row["result_source"], "backend")
                        self.assertEqual(row["submitted_goal"], "True")
                        continue
                    self.assertEqual(row["backend_status"], "error")
                    self.assertIn("Fin", (out / row["log"]).read_text(encoding="utf-8"))
                    self.assertEqual((row["grade"], row["result_source"]), ("match", "concrete_testing"))
                    witness = row["testing"]["witness"]
                    if name == "lastSlot" and row["goal"] == "independent:0":
                        self.assertEqual(witness["left"][1]["expression"], "(⟨0, by decide⟩ : Fin 1)")
                        self.assertEqual(witness["right"][1]["expression"], "(⟨0, by decide⟩ : Fin 2)")
                    self.assertNotEqual(witness["outputs"]["left"], witness["outputs"]["right"])
                    if row["goal"] == "independent:1":
                        self.assertEqual(witness["left"][0], witness["right"][0])
                    if name == "isMarker":
                        self.assertIn("⟨255,", witness["right"][0]["expression"])

    def test_source_root_rebuilds_stale_target_without_overwriting_old_build(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            srcroot, oldbuild = temp / "src", temp / "old"
            (srcroot / "Pkg").mkdir(parents=True)
            (oldbuild / "Pkg").mkdir(parents=True)
            source = srcroot / "Pkg" / "Example.lean"
            source.write_text("namespace Example\ndef f (x : Nat) : Nat := x\nend Example\n", encoding="utf-8")
            old = oldbuild / "Pkg" / "Example.olean"
            built = subprocess.run([LEAN, f"--root={srcroot}", "-o", str(old), str(source)],
                                   cwd=temp, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
            old_hash = hashlib.sha256(old.read_bytes()).hexdigest()
            source.write_text("namespace Example\ndef f (_x : Nat) : Nat := 7\nend Example\n", encoding="utf-8")
            out = temp / "out"
            proc = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"),
                "--lean", LEAN, "--project", str(temp), "--lean-path", str(oldbuild),
                "--source-root", str(srcroot), "--module", "Pkg.Example", "--decl", "Example.f", "--out", str(out)],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            goals = json.loads((out / "goals.json").read_text(encoding="utf-8"))
            independent = next(g for g in goals if g["kind"] == "independent")
            self.assertEqual(independent["preprocessing"], "unused_in_elaborated_body")
            manifest = json.loads((out / "manifest.json").read_text(encoding="utf-8"))["target_build"]
            self.assertEqual(manifest["status"], "built")
            self.assertEqual(independent["defining_module"], "Pkg.Example")
            self.assertEqual(manifest["source_sha256"], hashlib.sha256(source.read_bytes()).hexdigest())
            self.assertEqual(manifest["olean_sha256"], hashlib.sha256(Path(manifest["olean"]).read_bytes()).hexdigest())
            self.assertEqual(manifest["dependencies_freshness"], "not_checked")
            self.assertEqual(old_hash, hashlib.sha256(old.read_bytes()).hexdigest())

    def test_source_root_rejects_declaration_imported_from_another_module(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            helper = temp / "Helper.lean"
            helper.write_text("namespace Helper\ndef f (x : Nat) : Nat := x\nend Helper\n", encoding="utf-8")
            built = subprocess.run([LEAN, "-o", str(temp / "Helper.olean"), str(helper)],
                                   cwd=temp, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
            (temp / "Facade.lean").write_text("import Helper\ndef facade : Nat := 1\n", encoding="utf-8")
            out = temp / "source-mode"
            common = [sys.executable, str(ROOT / "smt_route" / "analyze.py"), "--lean", LEAN,
                      "--project", str(temp), "--module", "Facade", "--decl", "Helper.f"]
            proc = subprocess.run([*common, "--lean-path", str(temp), "--source-root", str(temp), "--out", str(out)],
                                  cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
            self.assertIn("defined in module 'Helper'", proc.stderr)
            self.assertFalse((out / "goals.json").exists())
            manifest = json.loads((out / "manifest.json").read_text(encoding="utf-8"))
            self.assertEqual(manifest["defining_module"], "Helper")
            self.assertEqual(manifest["target_build"]["status"], "built")
            precompiled = temp / "precompiled-mode"
            proc = subprocess.run([*common, "--lean-path", str(out / "build"), "--lean-path", str(temp),
                                   "--out", str(precompiled)], cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            goals = json.loads((precompiled / "goals.json").read_text(encoding="utf-8"))
            self.assertTrue(all(g["defining_module"] == "Helper" for g in goals))

    def test_source_root_build_error_stops_before_analysis(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            (temp / "Bad.lean").write_text("def broken : Nat := missingName\n", encoding="utf-8")
            out = temp / "out"
            proc = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"),
                "--lean", LEAN, "--project", str(temp), "--source-root", str(temp),
                "--module", "Bad", "--decl", "broken", "--out", str(out)],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
            self.assertFalse((out / "goals.json").exists())
            self.assertIn("missingName", (out / "target-build.log").read_text(encoding="utf-8"))
            self.assertEqual(json.loads((out / "manifest.json").read_text(encoding="utf-8"))["target_build"]["status"], "error")

    def test_recursive_preprocessing_is_conservative(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            build = temp / "smt_route"
            build.mkdir()
            env = {**os.environ, "LEAN_PATH": str(temp)}
            for source, target, cwd in [
                (ROOT / "smt_route" / "Goals.lean", build / "Goals.olean", ROOT),
                (ROOT / "examples" / "StructureCases.lean", temp / "StructureCases.olean", ROOT / "examples"),
                (ROOT / "examples" / "RecursiveCases.lean", temp / "RecursiveCases.olean", ROOT / "examples"),
            ]:
                proc = subprocess.run([LEAN, "-o", str(target), str(source)], cwd=cwd, env=env,
                                      capture_output=True, text=True, encoding="utf-8")
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            names = ["StructureCases.structural", "StructureCases.evenParity", "StructureCases.oddParity",
                     "RecursiveCases.unused", "RecursiveCases.usedAtBase", "RecursiveCases.usedInStep",
                     "RecursiveCases.changedBeforeBase", "RecursiveCases.mutualLeft", "RecursiveCases.mutualRight"]
            source = temp / "ExtractRecursive.lean"
            source.write_text("import smt_route.Goals\nimport StructureCases\nimport RecursiveCases\n" +
                              "".join(f"#semantic_goals {name}\n" for name in names), encoding="utf-8")
            proc = subprocess.run([LEAN, str(source)], cwd=temp, env=env, capture_output=True,
                                  text=True, encoding="utf-8")
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            goals = [json.loads(line[8:]) for line in proc.stdout.splitlines() if line.startswith("SA_GOAL:")]
            for name in names:
                param = next(g for g in goals if g["declaration"] == name and g["kind"] == "independent"
                             and g["parameter_index"] == 1)
                expected_unused = name in {"StructureCases.structural", "StructureCases.evenParity",
                                           "StructureCases.oddParity", "RecursiveCases.unused"}
                if expected_unused:
                    self.assertEqual(param["preprocessing"], "unused_in_elaborated_body", name)
                    self.assertEqual(param["solver_goal"], "True", name)
                    self.assertNotEqual(param["goal"], param["solver_goal"], name)
                else:
                    self.assertIsNone(param["preprocessing"], name)
                    self.assertEqual(param["solver_goal"], param["goal"], name)
                used = next(g for g in goals if g["declaration"] == name and g["kind"] == "independent"
                            and g["parameter_index"] == 0)
                self.assertIsNone(used["preprocessing"], name)

    def test_structure_case_goals_are_well_formed_and_labelled(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            build = temp / "smt_route"
            build.mkdir()
            env = {**os.environ, "LEAN_PATH": str(temp)}
            for source, target, cwd in [
                (ROOT / "smt_route" / "Goals.lean", build / "Goals.olean", ROOT),
                (ROOT / "examples" / "StructureCases.lean", temp / "StructureCases.olean", ROOT / "examples"),
            ]:
                proc = subprocess.run([LEAN, "-o", str(target), str(source)], cwd=cwd, env=env,
                                      capture_output=True, text=True, encoding="utf-8")
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            labels = json.loads((ROOT / "tests" / "expected_results.json").read_text(encoding="utf-8"))["cases"]
            cases = [case for case in labels if case["module"] == "StructureCases"]
            self.assertEqual(len(cases), 10)
            source = temp / "Extract.lean"
            source.write_text("import smt_route.Goals\nimport StructureCases\n" + "".join(
                f"#semantic_goals {case['declaration']}\n" for case in cases), encoding="utf-8")
            proc = subprocess.run([LEAN, str(source)], cwd=temp, env=env, capture_output=True,
                                  text=True, encoding="utf-8")
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            goals = [json.loads(line[8:]) for line in proc.stdout.splitlines() if line.startswith("SA_GOAL:")]
            self.assertEqual(len(goals), 31)
            for case in cases:
                items = [{**g, "status": "not_run"} for g in goals if g["declaration"] == case["declaration"]]
                self.assertTrue(all(r["grade"] == "unresolved" for r in compare_case(case, items)))
            check = temp / "Check.lean"
            check.write_text("import StructureCases\n" + "".join(
                f"#check (show Prop from ({goal['goal']}))\n" for goal in goals), encoding="utf-8")
            proc = subprocess.run([LEAN, str(check)], cwd=temp, env=env, capture_output=True,
                                  text=True, encoding="utf-8")
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_general_function_goals_reelaborate(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            build = temp / "smt_route"
            build.mkdir()
            env = {**os.environ, "LEAN_PATH": str(temp)}
            for source, target, cwd in [
                (ROOT / "smt_route" / "Goals.lean", build / "Goals.olean", ROOT),
                (ROOT / "examples" / "FunctionCases.lean", temp / "FunctionCases.olean", ROOT / "examples"),
            ]:
                p = subprocess.run([LEAN, "-o", str(target), str(source)], cwd=cwd, env=env,
                                   capture_output=True, text=True, encoding="utf-8")
                self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            declarations = ["scalar", "collection", "polymorphic", "withInstance", "higherOrder",
                            "dependent", "dependentResult", "isMarker", "lastSlot"]
            source = temp / "Extract.lean"
            source.write_text("import smt_route.Goals\nimport FunctionCases\n" + "".join(
                f"#semantic_goals FunctionCases.{name}\n" for name in declarations), encoding="utf-8")
            p = subprocess.run([LEAN, str(source)], cwd=temp, env=env, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            goals = [json.loads(line[8:]) for line in p.stdout.splitlines() if line.startswith("SA_GOAL:")]
            self.assertEqual(len(goals), 27)
            self.assertTrue(any(g["comparison"] == "heterogeneous_fiberwise" for g in goals))
            self.assertTrue(any(g["universe_parameters"] == ["u"] for g in goals))
            self.assertTrue(all(g["kind"] in ("constant", "independent") for g in goals))
            dependent_n = next(g for g in goals if g["declaration"] == "FunctionCases.dependent"
                               and g["kind"] == "independent" and g["parameter_index"] == 0)
            self.assertEqual(dependent_n["comparison"], "shared_value")
            self.assertEqual(dependent_n["preprocessing"], "observation_is_premise")
            self.assertEqual(dependent_n["solver_goal"], "True")
            self.assertIn("Fin.val", dependent_n["goal"])
            self.assertNotIn("HEq", dependent_n["goal"])
            indexed = {g["declaration"]: g for g in goals if g["kind"] == "constant"}
            self.assertEqual(indexed["FunctionCases.isMarker"]["binders"][0]["type_shape"],
                             {"kind": "fin", "bound": 256})
            for name, offset in (("dependent", 1), ("lastSlot", 0)):
                constant = indexed[f"FunctionCases.{name}"]
                for i in (0, 2):
                    self.assertEqual(constant["binders"][i + 1]["type_shape"],
                                     {"kind": "fin_from_nat", "parameter_index": i, "offset": offset})
                self.assertTrue(generate_cases(constant, 8))
            dependent_result = next(g for g in goals if g["declaration"] == "FunctionCases.dependentResult"
                                    and g["kind"] == "independent" and g["parameter_index"] == 0)
            self.assertEqual(dependent_result["comparison"], "projected")
            self.assertEqual(dependent_result["preprocessing"], "equal_observations")
            self.assertIn("Fin.val", dependent_result["goal"])
            check = temp / "Reelaborate.lean"
            check.write_text("import FunctionCases\nuniverse u\n" + "".join(
                f"#check (show Prop from ({g['goal']}))\n" for g in goals), encoding="utf-8")
            p = subprocess.run([LEAN, str(check)], cwd=temp, env=env, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            out = temp / "polymorphic-out"
            p = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"),
                "--lean", LEAN, "--project", str(temp), "--lean-path", str(temp),
                "--module", "FunctionCases", "--decl", "FunctionCases.polymorphic", "--out", str(out)],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(p.returncode, 2, p.stdout + p.stderr)
            generated = json.loads((out / "goals.json").read_text(encoding="utf-8"))
            self.assertEqual(len(generated), 4)
            self.assertTrue(all(g["universe_parameters"] == ["u"] for g in generated))

    def test_predicate_targets_are_well_formed(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as temp:
            temp = Path(temp)
            source = temp / "DependencyCase.lean"
            source.write_text((ROOT / "examples" / "DependencyCase.lean").read_text(encoding="utf-8"), encoding="utf-8")
            built = subprocess.run([LEAN, "-o", str(temp / "DependencyCase.olean"), str(source)],
                                   cwd=temp, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
            all_goals = {}
            for decl in ("gate", "caller"):
                out = temp / (decl + "-out")
                cmd = [sys.executable, str(ROOT / "smt_route" / "analyze.py"),
                       "--lean", LEAN, "--project", str(temp), "--lean-path", str(temp),
                       "--module", "DependencyCase", "--decl", f"DependencyCase.{decl}", "--out", str(out)]
                proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
                debug = (out / "generator-build.log").read_text(encoding="utf-8") if (out / "generator-build.log").exists() else ""
                self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr + debug)
                manifest = json.loads((out / "manifest.json").read_text(encoding="utf-8"))
                self.assertEqual(manifest["target_build"], {"mode": "precompiled", "freshness": "not_checked"})
                goals = json.loads((out / "goals.json").read_text(encoding="utf-8"))
                self.assertEqual(len(goals), 5)
                self.assertTrue(all(g["status"] == "not_run" for g in json.loads((out / "results.json").read_text(encoding="utf-8"))))
                self.assertFalse(list(out.glob("test-*.lean")))
                all_goals[decl] = {(g["kind"], g["parameter_index"]): g["goal"] for g in goals}
            source = temp / "Check.lean"
            source.write_text("import DependencyCase\n" + "".join(
                f"#check (show Prop from ({goal}))\n" for goals in all_goals.values() for goal in goals.values()), encoding="utf-8")
            env = {**os.environ, "LEAN_PATH": str(temp)}
            checked = subprocess.run([LEAN, str(source)], cwd=temp, env=env, capture_output=True,
                                     text=True, encoding="utf-8")
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    @unittest.skipUnless(os.environ.get("SA_BLASTER") and os.environ.get("SA_Z3"),
                         "set SA_BLASTER and SA_Z3 for recursive cancellation regression")
    def test_recursive_arithmetic_cancellation_is_not_falsified(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            source = temp / "RecursiveCases.lean"
            source.write_text((ROOT / "examples" / "RecursiveCases.lean").read_text(encoding="utf-8"), encoding="utf-8")
            built = subprocess.run([LEAN, "-o", str(temp / "RecursiveCases.olean"), str(source)],
                                   cwd=temp, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
            for name in ("cancelBase", "cancelStep", "usedAtBase"):
                with self.subTest(name=name):
                    out = temp / name
                    proc = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"),
                        "--lean", LEAN, "--project", str(temp), "--lean-path", str(temp),
                        "--module", "RecursiveCases", "--decl", "RecursiveCases." + name, "--out", str(out),
                        "--blaster-path", os.environ["SA_BLASTER"], "--z3", os.environ["SA_Z3"],
                        "--timeout", "10", "--no-test-fallback", "--no-preprocess"], cwd=ROOT, capture_output=True,
                        text=True, encoding="utf-8", timeout=180)
                    self.assertIn(proc.returncode, (0, 2), proc.stdout + proc.stderr)
                    results = json.loads((out / "results.json").read_text(encoding="utf-8"))
                    goal = next(r for r in results if r["kind"] == "independent" and r["parameter_index"] == 1)
                    if name == "usedAtBase":
                        self.assertIsNone(goal["preprocessing"])
                    self.assertFalse(goal["preprocessing_applied"])
                    self.assertEqual(goal["submitted_goal"], goal["goal"])
                    if name == "usedAtBase":
                        self.assertEqual(goal["status"], "falsified")
                    else:
                        self.assertIn(goal["status"], ("unknown", "error", "valid"))
                        if goal["status"] == "valid":
                            self.assertEqual(goal.get("result_source"), "backend")
                        else:
                            self.assertNotIn("result_source", goal)
                        self.assertNotIn("testing", goal)

    @unittest.skipUnless(os.environ.get("SA_BLASTER") and os.environ.get("SA_Z3"),
                         "set SA_BLASTER and SA_Z3 for backend integration")
    def test_recursive_preprocessing_end_to_end(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            temp = Path(tmp)
            source = temp / "StructureCases.lean"
            source.write_text((ROOT / "examples" / "StructureCases.lean").read_text(encoding="utf-8"), encoding="utf-8")
            built = subprocess.run([LEAN, "-o", str(temp / "StructureCases.olean"), str(source)],
                                   cwd=temp, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
            out = temp / "out"
            proc = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"),
                "--lean", LEAN, "--project", str(temp), "--lean-path", str(temp),
                "--module", "StructureCases", "--decl", "StructureCases.structural", "--out", str(out),
                "--blaster-path", os.environ["SA_BLASTER"], "--z3", os.environ["SA_Z3"], "--timeout", "60"],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=300)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            results = json.loads((out / "results.json").read_text(encoding="utf-8"))
            goal = next(r for r in results if r["kind"] == "independent" and r["parameter_index"] == 1)
            self.assertEqual(goal["status"], "valid")
            self.assertTrue(goal["preprocessing_applied"])
            self.assertEqual(goal["submitted_goal"], "True")
            self.assertIn("StructureCases.structural", goal["goal"])
            query = (out / "query-002.lean").read_text(encoding="utf-8")
            self.assertIn("Original goal before", query)
            self.assertIn("[True]", query)
            self.assertFalse(list(out.glob("validate-*.lean")))
            self.assertFalse(list(out.glob("test-*.lean")))

    @unittest.skipUnless(os.environ.get("SA_BLASTER") and os.environ.get("SA_Z3"),
                         "set SA_BLASTER and SA_Z3 for backend integration")
    def test_blaster_gate_end_to_end(self):
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as temp:
            temp = Path(temp)
            source = temp / "DependencyCase.lean"
            source.write_text((ROOT / "examples" / "DependencyCase.lean").read_text(encoding="utf-8"), encoding="utf-8")
            built = subprocess.run([LEAN, "-o", str(temp / "DependencyCase.olean"), str(source)],
                                   cwd=temp, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
            out = temp / "out"
            proc = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"),
                "--lean", LEAN, "--project", str(temp), "--lean-path", str(temp), "--source-root", str(temp),
                "--module", "DependencyCase", "--decl", "DependencyCase.gate", "--out", str(out),
                "--blaster-path", os.environ["SA_BLASTER"], "--z3", os.environ["SA_Z3"], "--timeout", "60"],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=300)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            manifest = json.loads((out / "manifest.json").read_text(encoding="utf-8"))
            self.assertEqual(manifest["target_build"]["status"], "built")
            results = json.loads((out / "results.json").read_text(encoding="utf-8"))
            cases = json.loads((ROOT / "tests" / "expected_results.json").read_text(encoding="utf-8"))["cases"]
            case = next(c for c in cases if c["declaration"] == "DependencyCase.gate")
            self.assertTrue(all(r["grade"] == "match" for r in compare_case(case, results)))
            self.assertFalse(list(out.glob("witness-*.lean")))
            self.assertFalse(list(out.glob("validate-*.lean")))
            self.assertTrue((out / results[-1]["smt_query"]).is_file())
            for index, expected in ((0, "sat"), (4, "unsat")):
                query = out / results[index]["smt_query"]
                replay = subprocess.run([os.environ["SA_Z3"], str(query)], cwd=temp, capture_output=True,
                                        text=True, encoding="utf-8", timeout=60)
                self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr)
                self.assertEqual(replay.stdout.strip().splitlines()[-1], expected)


if __name__ == "__main__":
    unittest.main()
