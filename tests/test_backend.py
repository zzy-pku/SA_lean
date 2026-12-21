"""Protocol tests: unrelated log text must never be interpreted as a verdict."""
import json
from pathlib import Path
import unittest

from smt_route.backend import extract_smt, parse_result


class BackendProtocolTest(unittest.TestCase):
    def setUp(self):
        self.source = Path("Falsified_dir") / "query-001.lean"
        self.nonce = "123abc"

    def marker(self, status, cex=None):
        return f"SA_BACKEND_{self.nonce}:" + json.dumps({"status": status, "counterexample": cex or []}) + "\n"

    def diagnostic(self, message):
        return f"{self.source}:4:0: error: {message}\n"

    def test_filename_and_solver_dump_are_not_verdicts(self):
        output = self.diagnostic("Inductive datatype with instance parameters not supported: `Fin")
        result = parse_result(output, 1, self.nonce, self.source)
        self.assertEqual(result["status"], "error")
        self.assertIn("not supported: `Fin", result["reason"])
        output = "Smt Query:\n(declare-const |Falsified| Bool)\n; Undetermined\n"
        self.assertEqual(parse_result(output, 0, self.nonce, self.source)["status"], "error")

    def test_expected_statuses_and_wrong_exit(self):
        self.assertEqual(parse_result(self.marker("valid"), 0, self.nonce, self.source)["status"], "valid")
        self.assertEqual(parse_result(self.marker("unknown"), 0, self.nonce, self.source)["status"], "unknown")
        output = self.diagnostic("❌ Falsified") + self.diagnostic("Counterexample:") + self.diagnostic(" - x: 1") + self.marker("falsified", ["x: 1"])
        parsed = parse_result(output, 1, self.nonce, self.source)
        self.assertEqual(parsed["status"], "falsified")
        self.assertEqual(parsed["backend_counterexample"], ["x: 1"])
        self.assertEqual(parse_result(self.marker("valid"), 1, self.nonce, self.source)["status"], "error")

    def test_duplicate_marker_and_unrelated_error_are_rejected(self):
        self.assertEqual(parse_result(self.marker("valid") * 2, 0, self.nonce, self.source)["status"], "error")
        output = self.diagnostic("❌ Falsified") + self.diagnostic("another compiler error") + self.marker("falsified")
        self.assertEqual(parse_result(output, 1, self.nonce, self.source)["status"], "error")
        self.assertEqual(parse_result(self.marker("valid"), 0, "other", self.source)["status"], "error")

    def test_smt_dump_ends_before_structured_marker(self):
        output = "Smt Query:\n(assert true)\n" + self.marker("valid")
        self.assertEqual(extract_smt(output, self.nonce), "(assert true)\n(check-sat)\n")
        self.assertIsNone(extract_smt("Smt Query:\n(assert true)\n", self.nonce))


if __name__ == "__main__":
    unittest.main()
