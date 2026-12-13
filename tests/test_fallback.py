"""Tests for bounded concrete fallback and backend-result separation."""
import contextlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from smt_route import analyze
from smt_route.testing import Unsupported, VALUES, generate_cases, search_counterexample, values_for_type

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("SA_LEAN")


def binder(name, ty):
    return {"name": name, "type": ty, "binder_info": "explicit"}


class CandidateGenerationTest(unittest.TestCase):
    def test_fin_boundaries_and_empty_domains(self):
        def samples(bound):
            byte = {**binder("i", "Alias"), "type_shape": {"kind": "fin", "bound": bound}}
            return generate_cases({"kind": "always_true", "definition_safe": True, "binders": [byte]}, 8)

        self.assertEqual(len(samples(1)), 1)
        self.assertEqual(len(samples(2)), 2)
        self.assertEqual(len(samples(256)), 4)
        self.assertEqual(samples(256)[-1]["left"], ["(⟨255, by decide⟩ : Fin 256)"])
        for invalid in (0, -1, True, "2", 2**64 + 1):
            with self.subTest(bound=invalid), self.assertRaises(Unsupported):
                samples(invalid)

    def test_fin_generation_respects_repeated_bounds_and_fixed_context(self):
        nat = {**binder("size", "Nat"), "type_shape": {"kind": "base", "name": "Nat"}}
        def slot(source, offset):
            return {**binder("i", "Fin size"), "type_shape": {
                "kind": "fin_from_nat", "parameter_index": source, "offset": offset}}

        binders = [nat, slot(0, 0), slot(0, 1)]
        goal = {"kind": "independent", "parameter_index": 1, "definition_safe": True,
                "binders": [*binders, binders[1]]}
        cases = generate_cases(goal, 8)
        self.assertEqual(len(cases), 8)
        self.assertEqual(cases[:1], generate_cases(goal, 1))
        self.assertEqual({c["left"][0] for c in cases}, {"(2 : Nat)", "(3 : Nat)"})
        for case in cases:
            left, right = case["left"], case["right"]
            self.assertEqual(left[::2], right[::2])
            self.assertNotEqual(left[1], right[1])
            n = int(left[0][1])
            for args in (left, right):
                for value, bound in zip(args[1:], (n, n + 1)):
                    self.assertIn(f": Fin {bound})", value)
                    self.assertLess(int(value[2]), bound)

        constant = {"kind": "constant", "definition_safe": True,
                    "binders": [*binders, nat, slot(3, 0), slot(3, 1)]}
        pair = generate_cases(constant, 1)[0]
        self.assertNotEqual(pair["left"][0], pair["right"][0])
        with self.assertRaises(Unsupported):
            generate_cases({**constant, "binders": binders * 2}, 8)
        with self.assertRaises(Unsupported):
            generate_cases({**goal, "parameter_index": 0, "binders": [*binders, nat]}, 8)
        for bad in (slot(1, 0), slot(-1, 1), slot(0, -1), slot(0, 9), slot(False, 1)):
            with self.assertRaises(Unsupported):
                generate_cases({"kind": "always_false", "definition_safe": True, "binders": [nat, bad]}, 8)

    def test_function_pair_changes_only_selected_parameter(self):
        goal = {"kind": "independent", "parameter_index": 0, "comparison": "ordinary", "definition_safe": True,
                "binders": [binder("f", "Nat → Nat"), binder("n", "Nat"), binder("alt", "Nat → Nat")]}
        cases = generate_cases(goal, 12)
        self.assertEqual(cases, generate_cases(goal, 12))
        self.assertEqual(len(cases), 12)
        self.assertTrue(all(c["left"][0] != c["right"][0] and c["left"][1] == c["right"][1] for c in cases))
        self.assertGreater(len({c["left"][1] for c in cases[:4]}), 1)

    def test_small_budget_varies_each_context_parameter(self):
        goal = {"kind": "always_true", "comparison": "ordinary", "definition_safe": True,
                "binders": [binder("x", "Nat"), binder("y", "Nat"), binder("z", "Nat")]}
        cases = generate_cases(goal, 4)
        self.assertEqual(len(cases), 4)
        self.assertTrue(all(len({case["left"][i] for case in cases}) > 1 for i in range(3)))

    def test_rejects_dependent_and_unknown_generators(self):
        goal = {"kind": "independent", "parameter_index": 0, "comparison": "heterogeneous_fiberwise", "definition_safe": True,
                "binders": [binder("x", "Nat"), binder("alt", "Nat")]}
        with self.assertRaises(Unsupported):
            generate_cases(goal, 5)
        goal["comparison"] = "ordinary"
        goal["binders"] = [binder("x", "List Nat"), binder("alt", "List Nat")]
        with self.assertRaises(Unsupported):
            generate_cases(goal, 5)
        with self.assertRaises(Unsupported):
            values_for_type("Nat → Nat → Nat → Nat → Nat")

    def test_structured_shapes_reject_unknown_even_if_printed_type_looks_supported(self):
        goal = {"kind": "always_true", "comparison": "ordinary", "definition_safe": True,
                "binders": [{**binder("x", "Nat"), "type_shape": {"kind": "unknown"}}]}
        with self.assertRaises(Unsupported):
            generate_cases(goal, 5)

    def test_structured_nested_container_and_alias(self):
        shape = {"kind": "list", "element": {"kind": "option", "element": {"kind": "base", "name": "Nat"}}}
        goal = {"kind": "independent", "parameter_index": 0, "comparison": "ordinary", "definition_safe": True,
                "binders": [{**binder("x", "Alias"), "type_shape": shape},
                            {**binder("alt", "Alias"), "type_shape": shape}]}
        cases = generate_cases(goal, 8)
        self.assertGreater(len(cases), 0)
        self.assertIn("List", cases[0]["left"][0])
        self.assertIn("Option", cases[0]["right"][0])

    def test_enumeration_metadata_is_bounded_and_validated(self):
        constructors = [f"Color.c{i}" for i in range(12)]
        shape = {"kind": "enum", "name": "Color", "constructors": constructors}
        goal = {"kind": "independent", "parameter_index": 0, "comparison": "ordinary", "definition_safe": True,
                "binders": [{**binder("x", "Color"), "type_shape": shape},
                            {**binder("alt", "Color"), "type_shape": shape}]}
        cases = generate_cases(goal, 100)
        self.assertEqual(len(cases), 28)
        self.assertTrue(all("Color.c8" not in str(case) for case in cases))
        for invalid in ([], ["Other.c"], ["Color.c; bad"], ["Color.c", "Color.c"]):
            goal["binders"][0]["type_shape"] = {**shape, "constructors": invalid}
            with self.assertRaises(Unsupported):
                generate_cases(goal, 5)

    def test_constructor_metadata_requires_safe_names_and_ignores_unsupported_fields(self):
        shape = {"kind": "inductive", "name": "Box", "constructors": [
            {"name": "Box.empty", "usable": True, "fields": []},
            {"name": "Box.value", "usable": True, "fields": [{"kind": "base", "name": "Nat"}]},
            {"name": "Box.dependent", "usable": False, "fields": [{"kind": "unknown"}]},
        ]}
        goal = {"kind": "independent", "parameter_index": 0, "comparison": "ordinary", "definition_safe": True,
                "binders": [{**binder("x", "Box"), "type_shape": shape},
                            {**binder("alt", "Box"), "type_shape": shape}]}
        cases = generate_cases(goal, 20)
        samples = str(cases)
        self.assertIn("Box.empty", samples)
        self.assertIn("Box.value", samples)
        self.assertNotIn("Box.dependent", samples)
        invalid = {**shape, "constructors": [{"name": "Box.value; bad", "usable": True, "fields": []}]}
        goal["binders"][0]["type_shape"] = invalid
        with self.assertRaises(Unsupported):
            generate_cases(goal, 5)

    def test_recursive_two_leaves_still_generate_depth_two(self):
        shape = {"kind": "inductive", "name": "Tree", "recursive": True, "constructors": [
            {"name": "Tree.a", "usable": True, "fields": []},
            {"name": "Tree.b", "usable": True, "fields": []},
            {"name": "Tree.node", "usable": True, "fields": [{"kind": "recursive_ref", "name": "Tree"}]},
        ]}
        goal = {"kind": "independent", "parameter_index": 0, "comparison": "ordinary", "definition_safe": True,
                "binders": [{**binder("x", "Tree"), "type_shape": shape},
                            {**binder("alt", "Tree"), "type_shape": shape}]}
        for constructors in (shape["constructors"], [shape["constructors"][-1], *shape["constructors"][:-1]]):
            current = {**shape, "constructors": constructors}
            goal["binders"][0]["type_shape"] = current
            goal["binders"][1]["type_shape"] = current
            cases = generate_cases(goal, 32)
            expressions = [case[side][0] for case in cases for side in ("left", "right")]
            self.assertTrue(any(value.count("Tree.node") == 1 for value in expressions))
            self.assertTrue(any(value.count("Tree.node") >= 2 for value in expressions))

    def test_timeout_and_missing_marker_never_create_a_result(self):
        goal = {"kind": "independent", "declaration": "Example.f", "parameter_index": 0,
                "comparison": "ordinary", "universe_parameters": [], "is_predicate": False,
                "definition_safe": True, "binders": [binder("x", "Nat"), binder("alt", "Nat")]}
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            with patch("smt_route.testing.subprocess.run", side_effect=subprocess.TimeoutExpired("lean", 1)):
                result = search_counterexample("lean", out, "Example", goal, {}, out, 0, 3, 1)
            self.assertEqual(result["status"], "timeout")
            with patch("smt_route.testing.subprocess.run", return_value=SimpleNamespace(returncode=0, stdout="noise", stderr="")):
                result = search_counterexample("lean", out, "Example", goal, {}, out, 1, 3, 1)
            self.assertEqual(result["status"], "error")
            self.assertNotIn("witness", result)
@unittest.skipUnless(LEAN, "set SA_LEAN to run concrete Lean execution tests")
class ConcreteFallbackIntegrationTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(dir=ROOT / "smt_route")
        self.addCleanup(self.tmp.cleanup)
        self.temp = Path(self.tmp.name)
        source = self.temp / "FallbackCases.lean"
        source.write_text((ROOT / "examples" / "FallbackCases.lean").read_text(encoding="utf-8"), encoding="utf-8")
        p = subprocess.run([LEAN, "-o", str(self.temp / "FallbackCases.olean"), str(source)],
                           cwd=self.temp, capture_output=True, text=True, encoding="utf-8")
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.fake_blaster = self.temp / "backend"
        self.fake_blaster.mkdir()
        (self.fake_blaster / "Blaster.olean").write_bytes(b"")

    def run_tool(self, declaration, verdicts, output_name="out", extra_args=(), adapter_fails=False):
        out = self.temp / output_name
        args = ["analyze", "--lean", LEAN, "--project", str(self.temp), "--lean-path", str(self.temp),
                "--module", "FallbackCases", "--decl", f"FallbackCases.{declaration}", "--out", str(out),
                "--blaster-path", str(self.fake_blaster), "--test-budget", "8", "--test-timeout", "30"]
        args.extend(extra_args)
        original_run = analyze.run

        def stub(command, **kwargs):
            if len(command) > 2 and command[1] == "-o" and Path(command[2]).name == "Backend.olean":
                if adapter_fails:
                    return SimpleNamespace(stdout="", stderr="adapter build failure", returncode=1)
                Path(command[2]).write_bytes(b"")
                return SimpleNamespace(stdout="", stderr="", returncode=0)
            if len(command) > 1 and Path(command[1]).name.startswith("query-"):
                index = int(Path(command[1]).stem.split("-")[1])
                verdict = verdicts[index]
                nonce = re.search(r'#sa_blaster "([0-9a-f]+)"', Path(command[1]).read_text(encoding="utf-8")).group(1)
                if verdict == "error":
                    text = f"{command[1]}:4:0: error: backend failure"
                else:
                    payload = json.dumps({"status": verdict, "counterexample": []})
                    diagnostic = f"{command[1]}:4:0: error: ❌ Falsified\n" if verdict == "falsified" else ""
                    text = f"{diagnostic}SA_BACKEND_{nonce}:{payload}\n"
                return SimpleNamespace(stdout=text, stderr="", returncode=0 if verdict in ("valid", "unknown") else 1)
            return original_run(command, **kwargs)

        with patch.object(analyze, "run", side_effect=stub), patch("sys.argv", args), contextlib.redirect_stdout(io.StringIO()):
            code = analyze.main()
        return code, out, json.loads((out / "results.json").read_text(encoding="utf-8"))

    def test_all_function_templates_typecheck(self):
        source = self.temp / "Templates.lean"
        types = {ty for ty in VALUES if "→" in ty}
        for arg in ("Nat", "Int", "Bool"):
            for ret in ("Nat", "Int", "Bool", "Prop"):
                types.add(f"{arg} → {ret}")
                types.add(f"({arg} → {ret}) → {ret}")
                types.add(f"{arg} → {ret} → {arg}")
        checks = [f"#check (show {ty} from {expr})\n" for ty in sorted(types)
                  for expr in values_for_type(ty)]
        source.write_text("import Lean\n" + "".join(checks), encoding="utf-8")
        proc = subprocess.run([LEAN, str(source)], cwd=self.temp, capture_output=True, text=True, encoding="utf-8")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_unknown_function_input_produces_witness_and_success_is_trusted(self):
        code, out, results = self.run_tool("applyAt", ["valid", "unknown", "falsified"])
        self.assertEqual(code, 0)
        self.assertEqual(results[0]["result_source"], "backend")
        self.assertNotIn("testing", results[0])
        self.assertFalse((out / "test-000.lean").exists())
        self.assertEqual(results[2]["result_source"], "backend")
        self.assertNotIn("testing", results[2])
        self.assertFalse((out / "test-002.lean").exists())
        result = results[1]
        self.assertEqual((result["backend_status"], result["status"], result["result_source"]),
                         ("unknown", "falsified", "concrete_testing"))
        w = result["testing"]["witness"]
        self.assertNotEqual(w["left"][0]["expression"], w["right"][0]["expression"])
        self.assertEqual(w["left"][1]["expression"], w["right"][1]["expression"])
        self.assertNotEqual(w["outputs"]["left"], w["outputs"]["right"])
        self.assertTrue((out / result["testing"]["source"]).is_file())

    def test_backend_error_predicate_fallback_finds_counterexample(self):
        _, _, results = self.run_tool("predicate", ["error", "valid", "valid"])
        result = results[0]
        self.assertEqual((result["backend_status"], result["status"]), ("error", "falsified"))
        self.assertEqual(result["testing"]["witness"]["outputs"]["left"], "false")

    def test_no_witness_keeps_backend_unknown(self):
        _, _, results = self.run_tool("stable", ["valid", "unknown"])
        result = results[1]
        self.assertEqual(result["status"], "unknown")
        self.assertEqual(result["testing"]["status"], "no_counterexample")
        self.assertGreater(result["testing"]["tested"], 0)

    def test_unsupported_inputs_preserve_backend_error(self):
        code, _, results = self.run_tool("arrayLength", ["valid", "error"])
        self.assertEqual(code, 2)
        self.assertEqual(results[1]["status"], "error")
        self.assertEqual(results[1]["backend_status"], "error")
        self.assertEqual(results[1]["testing"]["status"], "unsupported")

    def test_enum_fallback_and_field_bearing_constructor_boundary(self):
        code, _, results = self.run_tool("indexedTraffic", ["error", "error"], "enum")
        self.assertEqual(code, 0)
        for result in results:
            self.assertEqual((result["backend_status"], result["status"], result["result_source"]),
                             ("error", "falsified", "concrete_testing"))
            self.assertEqual(result["testing"]["witness"]["outputs"], {"left": "0", "right": "1"})
        _, _, nested = self.run_tool("indexedTrafficList", ["error", "error"], "enum-list")
        self.assertTrue(all(r["status"] == "falsified" and r["result_source"] == "concrete_testing" for r in nested))
        _, _, stable = self.run_tool("indexedTrafficStable", ["error", "error"], "enum-stable")
        self.assertTrue(all(r["status"] == "error" and r["testing"]["status"] == "no_counterexample" for r in stable))
        for name in ("indexedPayload", "indexedPacket"):
            _, _, results = self.run_tool(name, ["error", "error"], name)
            for result in results:
                self.assertEqual((result["backend_status"], result["status"], result["result_source"]),
                                 ("error", "falsified", "concrete_testing"))
                witness = result["testing"]["witness"]
                self.assertNotEqual(witness["outputs"]["left"], witness["outputs"]["right"])
        for name in ("indexedTree", "indexedNodeOnly", "indexedDeepNode"):
            _, _, results = self.run_tool(name, ["error", "error"], name)
            for result in results:
                self.assertEqual((result["backend_status"], result["status"], result["result_source"]),
                                 ("error", "falsified", "concrete_testing"))
                witness = result["testing"]["witness"]
                self.assertNotEqual(witness["outputs"]["left"], witness["outputs"]["right"])
                if name == "indexedNodeOnly":
                    arguments = str(witness["left"]) + str(witness["right"])
                    self.assertIn("RecursiveTree.node", arguments)
                    self.assertIn("RecursiveTree.leaf", arguments)
                if name == "indexedDeepNode":
                    arguments = str(witness["left"]) + str(witness["right"])
                    self.assertGreaterEqual(arguments.count("RecursiveTree.node"), 2)
        _, _, stable_tree = self.run_tool("indexedTreeStable", ["error", "error"], "stable-tree")
        self.assertTrue(all(r["status"] == "error" and r["testing"]["status"] == "no_counterexample" for r in stable_tree))
        for name in ("indexedNoLeaf", "indexedDependentPacket"):
            _, _, results = self.run_tool(name, ["error", "error"], name)
            self.assertTrue(all(r["status"] == "error" and r["testing"]["status"] == "unsupported" for r in results))

    def test_nested_recursive_and_mutual_types_stay_outside_supported_constructors(self):
        source = self.temp / "NestedRecursiveCases.lean"
        source.write_text("""import Lean
namespace NestedRecursiveCases
inductive Rose where
  | tip
  | branch (children : List Rose)
mutual
  inductive Left where
    | base
    | more (right : Right)
  inductive Right where
    | base
    | more (left : Left)
end
def roseValue (x : Rose) : Nat := match x with
  | .tip => 0
  | .branch _ => 1
def leftValue (x : Left) : Nat := match x with
  | .base => 0
  | .more _ => 1
end NestedRecursiveCases
""", encoding="utf-8")
        built = subprocess.run([LEAN, "-o", str(self.temp / "NestedRecursiveCases.olean"), str(source)],
            cwd=self.temp, capture_output=True, text=True, encoding="utf-8")
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        for name in ("roseValue", "leftValue"):
            out = self.temp / (name + "-metadata")
            proc = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"),
                "--lean", LEAN, "--project", str(self.temp), "--lean-path", str(self.temp),
                "--module", "NestedRecursiveCases", "--decl", "NestedRecursiveCases." + name,
                "--out", str(out)], cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            goals = json.loads((out / "goals.json").read_text(encoding="utf-8"))
            goal = next(g for g in goals if g["kind"] == "independent")
            shape = goal["binders"][0]["type_shape"]
            self.assertEqual(shape["kind"], "unknown")
            with self.assertRaises(Unsupported):
                generate_cases(goal, 8)

    def test_unsafe_definition_is_not_executed(self):
        _, out, results = self.run_tool("unsafeId", ["valid", "unknown"])
        self.assertEqual(results[1]["status"], "unknown")
        self.assertFalse(results[1]["definition_safe"])
        self.assertEqual(results[1]["testing"]["status"], "unsupported")
        self.assertFalse(list(out.glob("test-*.lean")))

    def test_noncomputable_predicate_preserves_unknown(self):
        _, _, results = self.run_tool("existsPredicate", ["unknown", "valid", "valid"])
        self.assertEqual(results[0]["status"], "unknown")
        self.assertEqual(results[0]["backend_status"], "unknown")
        self.assertEqual(results[0]["testing"]["status"], "error")

    def test_fallback_can_be_disabled(self):
        _, out, results = self.run_tool("applyAt", ["valid", "unknown", "valid"],
                                        extra_args=("--no-test-fallback",))
        self.assertEqual(results[1]["status"], "unknown")
        self.assertNotIn("testing", results[1])
        self.assertFalse(list(out.glob("test-*.lean")))

    def test_adapter_build_failure_still_runs_concrete_fallback(self):
        code, out, results = self.run_tool("applyAt", [], adapter_fails=True)
        self.assertEqual(code, 0)
        self.assertEqual(results[1]["backend_status"], "error")
        self.assertEqual(results[1]["status"], "falsified")
        self.assertEqual(results[1]["result_source"], "concrete_testing")
        self.assertEqual(results[1]["log"], "backend-build.log")
        self.assertIn("adapter build failure", (out / "backend-build.log").read_text(encoding="utf-8"))

    @unittest.skipUnless(os.environ.get("SA_BLASTER") and os.environ.get("SA_Z3"),
                         "set SA_BLASTER and SA_Z3 for real backend fallback")
    def test_real_backend_error_and_concrete_witness(self):
        for name in ("indexedCall", "indexedHigher", "indexedHigherOrder", "indexedList", "indexedOption", "indexedProduct", "indexedAlias", "indexedTraffic"):
            with self.subTest(name=name):
                out = self.temp / ("Falsified-" + name)
                proc = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"),
                    "--lean", LEAN, "--project", str(self.temp), "--lean-path", str(self.temp),
                    "--module", "FallbackCases", "--decl", "FallbackCases." + name, "--out", str(out),
                    "--blaster-path", os.environ["SA_BLASTER"], "--z3", os.environ["SA_Z3"],
                    "--timeout", "60", "--test-budget", "8"],
                    cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=300)
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                results = json.loads((out / "results.json").read_text(encoding="utf-8"))
                self.assertEqual(len(results), 2)
                for result in results:
                    self.assertEqual((result["backend_status"], result["status"], result["result_source"]),
                                     ("error", "falsified", "concrete_testing"))
                    self.assertNotEqual(result["testing"]["witness"]["outputs"]["left"], result["testing"]["witness"]["outputs"]["right"])
                    self.assertIn("Fin", (out / result["log"]).read_text(encoding="utf-8"))

    @unittest.skipUnless(os.environ.get("SA_BLASTER") and os.environ.get("SA_Z3"),
                         "set SA_BLASTER and SA_Z3 for real enum boundary")
    def test_real_enum_fallback_and_field_boundary(self):
        cases = (("indexedTraffic", "falsified", "counterexample_found", 0),
                 ("indexedTrafficList", "falsified", "counterexample_found", 0),
                 ("indexedTrafficStable", "error", "no_counterexample", 2),
                 ("indexedPayload", "falsified", "counterexample_found", 0),
                 ("indexedPacket", "falsified", "counterexample_found", 0),
                 ("indexedTree", "falsified", "counterexample_found", 0),
                 ("indexedNodeOnly", "falsified", "counterexample_found", 0),
                 ("indexedDeepNode", "falsified", "counterexample_found", 0),
                 ("indexedTreeStable", "error", "no_counterexample", 2),
                 ("indexedDependentPacket", "error", "unsupported", 2))
        for name, expected_status, expected_testing, expected_exit in cases:
            with self.subTest(name=name):
                out = self.temp / name
                proc = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"),
                    "--lean", LEAN, "--project", str(self.temp), "--lean-path", str(self.temp),
                    "--module", "FallbackCases", "--decl", "FallbackCases." + name, "--out", str(out),
                    "--blaster-path", os.environ["SA_BLASTER"], "--z3", os.environ["SA_Z3"],
                    "--timeout", "60", "--test-budget", "8"],
                    cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=300)
                self.assertEqual(proc.returncode, expected_exit, proc.stdout + proc.stderr)
                results = json.loads((out / "results.json").read_text(encoding="utf-8"))
                self.assertEqual(len(results), 2)
                for result in results:
                    self.assertEqual(result["backend_status"], "error")
                    self.assertEqual(result["status"], expected_status)
                    self.assertEqual(result["testing"]["status"], expected_testing)
                    if expected_status == "falsified":
                        self.assertEqual(result["result_source"], "concrete_testing")
                        self.assertNotEqual(result["testing"]["witness"]["outputs"]["left"],
                                            result["testing"]["witness"]["outputs"]["right"])
                    self.assertIn("Fin", (out / result["log"]).read_text(encoding="utf-8"))

    @unittest.skipUnless(os.environ.get("SA_BLASTER") and os.environ.get("SA_Z3"),
                         "set SA_BLASTER and SA_Z3 for empty-type backend result")
    def test_real_uninhabited_recursive_type_is_vacuously_valid(self):
        out = self.temp / "uninhabited"
        proc = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"),
            "--lean", LEAN, "--project", str(self.temp), "--lean-path", str(self.temp),
            "--module", "FallbackCases", "--decl", "FallbackCases.indexedNoLeaf", "--out", str(out),
            "--blaster-path", os.environ["SA_BLASTER"], "--z3", os.environ["SA_Z3"],
            "--timeout", "60", "--test-budget", "8"],
            cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=300)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        results = json.loads((out / "results.json").read_text(encoding="utf-8"))
        self.assertEqual(len(results), 2)
        self.assertTrue(all(r["status"] == "valid" and r["result_source"] == "backend" and "testing" not in r for r in results))

    @unittest.skipUnless(os.environ.get("SA_BLASTER") and os.environ.get("SA_Z3"),
                         "set SA_BLASTER and SA_Z3 for real backend regression")
    def test_falsified_in_output_path_does_not_convert_an_error_to_a_verdict(self):
        out = self.temp / "Falsified-output"
        proc = subprocess.run([sys.executable, str(ROOT / "smt_route" / "analyze.py"),
            "--lean", LEAN, "--project", str(self.temp), "--lean-path", str(self.temp),
            "--module", "FallbackCases", "--decl", "FallbackCases.indexedStable", "--out", str(out),
            "--blaster-path", os.environ["SA_BLASTER"], "--z3", os.environ["SA_Z3"],
            "--timeout", "60", "--test-budget", "8"],
            cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=300)
        self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
        results = json.loads((out / "results.json").read_text(encoding="utf-8"))
        for result in results:
            self.assertEqual(result["backend_status"], "error")
            self.assertEqual(result["status"], "error")
            self.assertEqual(result["testing"]["status"], "no_counterexample")
            self.assertIn("Fin", (out / result["log"]).read_text(encoding="utf-8"))

    def test_higher_order_template_and_indirect_predicate(self):
        env = {**os.environ, "LEAN_PATH": str(self.temp)}
        goals = [
            {"kind": "constant", "declaration": "FallbackCases.sum",
             "comparison": "ordinary", "universe_parameters": [], "is_predicate": False, "definition_safe": True,
             "binders": [binder("x", "Nat"), binder("y", "Nat"), binder("x2", "Nat"), binder("y2", "Nat")]},
            {"kind": "independent", "declaration": "FallbackCases.invoke", "parameter_index": 0,
             "comparison": "ordinary", "universe_parameters": [], "is_predicate": False, "definition_safe": True,
             "binders": [binder("h", "(Nat → Nat) → Nat"), binder("alt", "(Nat → Nat) → Nat")]},
            {"kind": "independent", "declaration": "FallbackCases.applyBinary", "parameter_index": 0,
             "comparison": "ordinary", "universe_parameters": [], "is_predicate": False, "definition_safe": True,
             "binders": [binder("f", "Nat → Nat → Nat"), binder("alt", "Nat → Nat → Nat")]},
            {"kind": "independent", "declaration": "FallbackCases.functionDifference", "parameter_index": 0,
             "comparison": "ordinary", "universe_parameters": [], "is_predicate": False, "definition_safe": True,
             "binders": [binder("f", "Nat → Nat"), binder("alt", "Nat → Nat")]},
            {"kind": "independent", "declaration": "FallbackCases.higherDifference", "parameter_index": 0,
             "comparison": "ordinary", "universe_parameters": [], "is_predicate": False, "definition_safe": True,
             "binders": [binder("h", "(Nat → Nat) → Nat"), binder("alt", "(Nat → Nat) → Nat")]},
            {"kind": "independent", "declaration": "FallbackCases.intFunctionDifference", "parameter_index": 0,
             "comparison": "ordinary", "universe_parameters": [], "is_predicate": False, "definition_safe": True,
             "binders": [binder("f", "Int → Nat"), binder("alt", "Int → Nat")]},
            {"kind": "independent", "declaration": "FallbackCases.genericHigherDifference", "parameter_index": 0,
             "comparison": "ordinary", "universe_parameters": [], "is_predicate": False, "definition_safe": True,
             "binders": [binder("h", "(Int → Nat) → Nat"), binder("alt", "(Int → Nat) → Nat")]},
            {"kind": "always_false", "declaration": "FallbackCases.indirectPredicate",
             "comparison": "ordinary", "universe_parameters": [], "is_predicate": True, "definition_safe": True,
             "unfold_dependencies": ["FallbackCases.predicate"], "binders": [binder("x", "Int")]},
            {"kind": "independent", "declaration": "FallbackCases.applyPredicate", "parameter_index": 0,
             "comparison": "ordinary", "universe_parameters": [], "is_predicate": True, "definition_safe": True,
             "binders": [binder("p", "Nat → Prop"), binder("alt", "Nat → Prop")]},
        ]
        for index, goal in enumerate(goals):
            result = search_counterexample(LEAN, self.temp, "FallbackCases", goal, env, self.temp, index, 8, 30)
            self.assertEqual(result["status"], "counterexample_found", result)
            if goal["declaration"] in ("FallbackCases.functionDifference", "FallbackCases.higherDifference",
                                       "FallbackCases.intFunctionDifference", "FallbackCases.genericHigherDifference"):
                self.assertGreater(result["witness"]["case_index"], 0, result)


if __name__ == "__main__":
    unittest.main()
