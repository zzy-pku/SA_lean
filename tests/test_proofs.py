"""Proof frontend regressions. Real backends are checked against human labels."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from collections import defaultdict

from smt_route.batch import load_targets
from smt_route.proofs import parse_graph
from smt_route.proof_report import paths_for, verdict
from tests.benchmark import compare_case

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("SA_LEAN")
BLASTER = os.environ.get("SA_BLASTER")
Z3 = os.environ.get("SA_Z3")
LAKE = os.environ.get("SA_LAKE")


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


class ProofReportTest(unittest.TestCase):
    def test_cycles_and_roles(self):
        edges = defaultdict(list)
        for src, dst, role in (("t", "x", "proof"), ("t", "a", "conclusion"), ("a", "x", "definition"),
                               ("x", "a", "definition"), ("x", "x", "definition")):
            edges[src].append({"to": dst, "kind": role})
        self.assertEqual(paths_for("t", edges, 1)["x"], [{"role": "proof", "path": ["t", "x"]}])
        self.assertEqual(paths_for("t", edges, 10)["x"], [
            {"role": "proof", "path": ["t", "x"]}, {"role": "conclusion", "path": ["t", "a", "x"]}])

    def test_empty_domain_is_not_a_unique_truth_value(self):
        def classify(yes, no):
            return verdict({"status": "complete", "goals": [
                {"kind": "always_true", "status": yes}, {"kind": "always_false", "status": no}]})
        self.assertEqual(classify("valid", "valid"), "empty_domain")
        self.assertEqual(classify("falsified", "falsified"), "varies")
        self.assertEqual(classify("error", "unknown"), "unresolved")
        self.assertEqual(classify("not_run", "not_run"), "not_run")

    def test_scan_protocol_rejects_missing_ambiguous_or_foreign_records(self):
        graph = dict(module="M", roots=["t"], nodes=[dict(name="t", module="M", depth=0, kind="theorem",
                     excluded_reason=None, statement="True")], calls=[], edges=[], outside_scope=[], truncated=[])
        def parse(*items):
            return parse_graph("\n".join("SA_PROOFS_key:" + json.dumps(x) for x in items),
                               "key", "M", {"M"}, ["t"], 5, False)
        self.assertEqual(parse(graph)["roots"], ["t"])
        for items in ([], [graph, graph], [{**graph, "module": "Other"}], [{**graph, "roots": []}],
                      [{**graph, "edges": [{"from": "t", "to": "missing", "kind": "proof"}]}]):
            with self.assertRaises(ValueError):
                parse(*items)


@unittest.skipUnless(LEAN, "set SA_LEAN for Lean proof scanning")
class ProofIntegrationTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=ROOT / "smt_route")
        self.addCleanup(tmp.cleanup)
        self.project = Path(tmp.name)

    def invoke(self, *flags, name="result", expected=(0,)):
        out = self.project / name
        command = [sys.executable, "-m", "smt_route.proofs", "--lean", LEAN,
                   "--project", str(self.project), "--timeout", "120", "--out", str(out), *map(str, flags)]
        p = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=900)
        self.assertIn(p.returncode, expected, p.stdout + p.stderr)
        return out

    def test_source_precompiled_selection_and_depth(self):
        (self.project / "Lib.lean").write_text("""namespace Lib
def base (n : Nat) := n = 0
def wrapped (n : Nat) := base n
def unrelated (n : Nat) := n = 1
theorem auxiliary : wrapped 0 := rfl
end Lib
""", encoding="utf-8")
        src = self.project / "Probe.lean"
        src.write_text("""-- import Bogus
import Lib
namespace Probe
theorem top (n : Nat) (h : Lib.wrapped n) : Lib.wrapped n := h
theorem proofOnly : Lib.wrapped 0 := Lib.auxiliary
example : Lib.unrelated 1 := rfl
end Probe
""", encoding="utf-8")
        out = self.invoke("--file", src, "--scan-only")
        g = read(out / "dependencies.json")
        self.assertEqual(g["roots"], ["Probe.proofOnly", "Probe.top"])
        self.assertEqual(load_targets(out / "targets.json"), [
            {"module": "Lib", "declaration": "Lib.wrapped"}, {"module": "Lib", "declaration": "Lib.base"}])
        self.assertIn(("Probe.proofOnly", "Lib.auxiliary", "proof"),
                      {(e["from"], e["to"], e["kind"]) for e in g["edges"]})
        self.assertEqual({c["kind"] for c in g["calls"] if c["theorem"] == "Probe.top"},
                         {"premise", "conclusion"})
        self.assertFalse((self.project / "Lib.olean").exists())
        opts = ("--module", "Probe", "--lean-path", out / "build", "--scan-only")
        limited = self.invoke(*opts, "--theorem", "Probe.top", "--max-depth", "1",
                              name="limited", expected=(2,))
        g = read(limited / "dependencies.json")
        self.assertEqual(g["roots"], ["Probe.top"])
        self.assertIn("Lib.base", g["truncated"])
        bad = self.invoke(*opts, "--theorem", "Lib.auxiliary", name="bad", expected=(1,))
        self.assertFalse((bad / "targets.json").exists())

    @unittest.skipUnless(LAKE, "set SA_LAKE")
    def test_lake_module_with_no_targets(self):
        (self.project / "lakefile.lean").write_text(
            "import Lake\nopen Lake DSL\npackage TestProof\nlean_lib Probe\n", encoding="utf-8")
        (self.project / "Probe.lean").write_text("theorem trivialClaim : True := True.intro\n", encoding="utf-8")
        out = self.invoke("--module", "Probe", "--lake", LAKE, expected=(2,))
        self.assertEqual(read(out / "manifest.json")["mode"], "lake")
        self.assertEqual(read(out / "targets.json")["targets"], [])
        self.assertEqual(read(out / "report.json")["theorems"][0]["theorem"], "trivialClaim")
        self.assertFalse((out / "analysis").exists())

    @unittest.skipUnless(BLASTER and Z3, "set SA_BLASTER and SA_Z3")
    def test_cross_module_analysis_matches_human_labels(self):
        for file in ("DependencyCase", "DependencyCaseProofs"):
            path = Path(file + ".lean")
            (self.project / path).write_bytes((ROOT / "examples" / path).read_bytes())
        out = self.invoke("--file", self.project / "DependencyCaseProofs.lean",
                          "--blaster-path", BLASTER, "--z3", Z3)
        report = read(out / "report.json")
        self.assertEqual(len(report["theorems"]), 5)
        self.assertEqual(len(report["results"]), 2)
        root = next(t for t in report["theorems"] if t["theorem"] == "DependencyCase.caller_always_true")
        gate = next(d for d in root["definitions"] if d["declaration"] == "DependencyCase.gate")
        self.assertIn({"role": "conclusion", "path": [root["theorem"], "DependencyCase.caller",
                                                       "DependencyCase.gate"]}, gate["paths"])
        labels = read(ROOT / "tests" / "expected_results.json")["cases"]
        for case in (c for c in labels if c["module"] == "DependencyCase"):
            result = report["results"][case["declaration"]]
            rows = compare_case(case, read(out / "analysis" / result["directory"] / "results.json"))
            self.assertTrue(all(row["grade"] == "match" for row in rows))

    @unittest.skipUnless(BLASTER and Z3, "set SA_BLASTER and SA_Z3")
    def test_actual_arguments_assumptions_and_vacuity(self):
        src = self.project / "ProofCases.lean"
        src.write_bytes((ROOT / "examples" / src.name).read_bytes())
        out = self.invoke("--file", src, "--contexts", "--blaster-path", BLASTER, "--z3", Z3, expected=(0, 2))
        report = read(out / "report.json")
        self.assertEqual(load_targets(out / "targets.json"), [{"module": "ProofCases", "declaration": "ProofCases.check"}])
        self.assertEqual(len(load_targets(out / "context-targets.json")), 4)
        self.assertEqual(verdict(report["results"]["ProofCases.check"]), "varies")
        calls = {(t["theorem"], c["kind"]): c for t in report["theorems"] for c in t["calls"]}
        self.assertEqual({key: c["status"] for key, c in calls.items()}, {
            ("ProofCases.cancelled", "conclusion"): "always_true",
            ("ProofCases.constrained", "conclusion"): "always_true",
            ("ProofCases.impossible", "premise"): "always_false",
            ("ProofCases.impossible", "conclusion"): "empty_domain"})
        self.assertEqual(calls["ProofCases.constrained", "conclusion"]["assumptions"], [1])
        constrained = report["results"][calls["ProofCases.constrained", "conclusion"]["wrapper"]]
        data = next(g for g in constrained["goals"] if g["parameter_index"] == 0)
        self.assertEqual((data["status"], data["comparison"]), ("valid", "proof_guarded"))
        self.assertEqual(calls["ProofCases.impossible", "premise"]["assumptions"], [])
        self.assertEqual(calls["ProofCases.cancelled", "conclusion"]["arguments"], ["a - a", "a"])
        self.assertTrue(all(c["whole_clause"] for c in calls.values()))
        self.assertIn("该前提无法满足", (out / "report.md").read_text(encoding="utf-8"))

    @unittest.skipUnless(BLASTER and Z3, "set SA_BLASTER and SA_Z3")
    def test_valid_clip_day(self):
        prefix = "Std.Time.Month.Ordinal"
        out = self.invoke("--module", "Std.Time.Date.Unit.Month", "--theorem", prefix + ".valid_clipDay",
                          "--contexts", "--blaster-path", BLASTER, "--z3", Z3, "--jobs", 2,
                          "--no-test-fallback")
        report = read(out / "report.json")
        # The nested clipDay call is also recorded, but returns data.
        call, = [c for c in report["theorems"][0]["calls"] if c["wrapper"]]
        self.assertEqual(call["callee"], prefix + ".Valid")
        self.assertEqual(call["status"], "always_true")
        # Human labels. The predicate varies on raw dates, and is always
        # true on clipped dates. Every input can change days or clipDay.
        def indep(n, status):
            return {("independent", i): status for i in range(n)}

        expected = {
            prefix: {("constant", None): "valid"},
            prefix + ".Valid": {("always_true", None): "falsified", ("always_false", None): "falsified",
                                **indep(3, "falsified")},
            prefix + ".days": {("constant", None): "falsified", **indep(2, "falsified")},
            prefix + ".clipDay": {("constant", None): "falsified", **indep(3, "falsified")},
            call["wrapper"]: {("always_true", None): "valid", ("always_false", None): "falsified",
                              **indep(3, "valid")},
        }
        self.assertEqual(set(report["results"]), set(expected))
        for name, labels in expected.items():
            case = out / "analysis" / report["results"][name]["directory"]
            results = read(case / "results.json")
            actual = {(g["kind"], g["parameter_index"]): g["status"] for g in results}
            self.assertEqual(actual, labels, name)
            for g in results:
                self.assertNotIn("testing", g)
                if name == prefix:
                    self.assertEqual(g["result_source"], "backend")
                    continue
                self.assertEqual(g["result_source"], "finite_smt")
                self.assertIn("Subtype", g["backend_reason"])
                self.assertIn("Subtype", (case / g["log"]).read_text(encoding="utf-8"))
                evidence = g["finite_smt"]
                self.assertEqual(evidence["rows"], 24 if name.endswith(".days") else 744)
                if name == call["wrapper"]:
                    self.assertIn("@" + name + " leap month day", g["goal"])
                if name == prefix + ".Valid" and g["parameter_index"] == 0:
                    self.assertEqual(evidence["witness"], [{"inputs": [False, 2, 29], "output": False},
                                                           {"inputs": [True, 2, 29], "output": True}])

    def test_nested_calls_and_unsupported_binders(self):
        src = self.project / "Statements.lean"
        src.write_text("""def p (x : Nat) := x = 0
theorem negated (h : ¬ p 1) : ¬ p 1 := h
theorem nested : ∃ n, p n := ⟨0, rfl⟩
""", encoding="utf-8")
        out = self.invoke("--file", "Statements.lean", "--scan-only", "--contexts")
        graph = read(out / "dependencies.json")
        neg = [c for c in graph["calls"] if c["theorem"] == "negated"]
        self.assertEqual(len(neg), 2)
        self.assertTrue(all(not c["whole_clause"] and c["wrapper"] for c in neg))
        nested = next(c for c in graph["calls"] if c["theorem"] == "nested")
        self.assertEqual(nested["skipped"], "nested_binder")
        self.assertIsNone(nested["wrapper"])
        self.assertNotIn("该前提无法满足", (out / "report.md").read_text(encoding="utf-8"))
