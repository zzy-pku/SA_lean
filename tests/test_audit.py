"""The public audit entry point, including independent proofs and negative controls."""
import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from smt_route.audit import cli, parse_scan, variation
from smt_route.audit_report import card, findings

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.getenv("SA_LEAN")


class AuditProtocolTests(unittest.TestCase):
    def test_variation_requires_two_complete_tuples(self):
        nat = {"samples": ["0", "1"]}
        self.assertIsNone(variation([nat, {"samples": None}], 0))
        self.assertIsNone(variation([nat], -1))
        pair = variation([nat, nat], 1)
        self.assertEqual(pair["left"], ["0", "0"])
        self.assertEqual(pair["right"], ["0", "1"])

    def test_one_result_and_correct_targets_required(self):
        record = {"declaration": "X.f", "parameters": [],
                  "clauses": {"findings": [], "stats": {}}, "influence": {"findings": [], "stats": {}}}
        line = "SA_AUDIT_key:" + json.dumps({"module": "X", "definitions": [record]})
        self.assertEqual(len(parse_scan(line, "key", "X", [])["definitions"]), 1)
        for text, names in [("", []), (line + "\n" + line, []), (line, ["X.g"]),
                            (line.replace('"X"', '"Y"'), [])]:
            with self.assertRaises(ValueError):
                parse_scan(text, "key", "X", names)

    def test_html_escapes_program_text(self):
        payload = "</pre><script>alert(1)</script>"
        row = {"declaration": payload, "line": 1, "references": [],
               "clauses": {"stats": {}, "findings": [{"kind": "redundant_or", "reason": payload,
                   "status": "static", "evidence": [payload], "path": "x", "expression": payload}]},
               "influence": {"stats": {}}}
        page = card(row, [payload])
        self.assertNotIn("<script>", page)
        self.assertIn("&lt;script&gt;", page)

    def test_cli_refuses_bad_outputs_and_existing_work(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stderr(io.StringIO()):
            sentinel = Path(tmp) / "keep.txt"
            sentinel.write_text("keep", encoding="utf-8")
            for extra in [["--out", tmp], ["--output-param", "foo:x;y"], ["--budget", "0"],
                          ["--decl", "X.f", "--output-param", "Y.f:y"]]:
                with self.assertRaises(SystemExit):
                    cli(["--demo", "--lean", sys.executable, *extra])
            self.assertEqual(sentinel.read_text(encoding="utf-8"), "keep")


@unittest.skipUnless(LEAN, "set SA_LEAN to run the public CLI")
class AuditIntegrationTests(unittest.TestCase):
    def audit(self, out, *args):
        command = [sys.executable, "-m", "smt_route.audit", "--lean", LEAN, "--out", str(out), *args]
        result = subprocess.run(command, cwd=ROOT, capture_output=True, encoding="utf-8", timeout=480)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        report = json.loads((out / "audit.json").read_text(encoding="utf-8"))
        self.assertFalse(report["errors"])
        for name in ["report.html", "report.md", "manifest.json"]:
            self.assertTrue((out / name).is_file())
        return {r["declaration"]: r for r in report["definitions"]}

    def test_demo(self):
        with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
            out = Path(tmp) / "run"
            rows = self.audit(out, "--demo")
            self.assertEqual(len(rows), 13)
            def get(name):
                return rows["AuditDemo." + name]
            for name, kind in [("longest", "redundant_or"), ("lowerBound", "redundant_and"),
                               ("shipping", "dead_branch"), ("emptyGuard", "vacuous_implication"),
                               ("payable", "independent"), ("bypass", "always_true"),
                               ("change", "ambiguous_output")]:
                self.assertIn(kind, {f["kind"] for f in findings(get(name))})
            for name in ["longestChecked", "payableChecked", "changeChecked"]:
                self.assertFalse(findings(get(name)))
            self.assertEqual(get("changeChecked")["ambiguity"]["status"], "unknown")
            self.assertEqual(get("longest")["references"][0]["name"], "AuditDemo.acceptsOutsider")
            self.assertEqual(findings(get("payable"))[0]["variation"]["right"], ["0", "1"])
            self.assertIn("AuditDemo.payable", (out / "report.html").read_text(encoding="utf-8"))

    def test_native_and_counterexample(self):
        with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
            out = Path(tmp) / "run"
            path = Path(tmp) / "Small.lean"
            path.write_text("def f (x y : Int) := x + y - y\n", encoding="utf-8")
            row = self.audit(out, "--file", str(path), "--decl", "f", "--verify")["f"]
            self.assertEqual(findings(row)[0]["status"], "kernel")
            results = row["verification"]["results"]
            self.assertEqual([r["status"] for r in results], ["falsified", "falsified", "valid"])
            self.assertNotIn("sorryAx", results[-1]["axioms"])
            self.assertEqual(results[0]["testing"]["status"], "counterexample_found")

    def test_recursor_reduction_respects_a_remaining_use(self):
        with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
            rows = self.audit(Path(tmp) / "run", "--file", str(ROOT / "examples/RecursiveCases.lean"),
                              "--decl", "RecursiveCases.cancelStep", "--decl", "RecursiveCases.cancelButUsed")
            [hit] = findings(rows["RecursiveCases.cancelStep"])
            self.assertEqual((hit["parameter_index"], hit["engine_status"]), (1, "reduction"))
            self.assertFalse(findings(rows["RecursiveCases.cancelButUsed"]))
