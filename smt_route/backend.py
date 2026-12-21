"""Decode the pinned Lean-blaster adapter's structured per-query result."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re


def parse_result(output: str, exit_code: int, nonce: str, source: Path) -> dict:
    """Reject ambiguous/missing markers and unexpected Lean errors.

    A falsified #sa_blaster goal deliberately emits one Lean error and exits 1;
    its additional counterexample lines are also emitted as error diagnostics.
    """
    marker = re.compile(rf"(?m)^SA_BACKEND_{re.escape(nonce)}:([^\r\n]*)\s*$")
    matches = marker.findall(output)
    diagnostics = re.findall(r"(?m)^(.+?):\d+:\d+: error: ([^\r\n]*)", output)
    source_path = os.path.normcase(os.path.normpath(str(source)))
    if len(matches) != 1:
        reason = "missing or ambiguous structured backend result"
        # Diagnostics can explain a failed translation, never supply a verdict.
        if not matches:
            for path, message in diagnostics:
                if os.path.normcase(os.path.normpath(path)) == source_path:
                    reason += f" ({message[:500]})"
                    break
        return {"status": "error", "reason": reason}
    try:
        payload = json.loads(matches[0])
    except json.JSONDecodeError:
        return {"status": "error", "reason": "invalid structured backend result"}
    if not isinstance(payload, dict) or set(payload) != {"status", "counterexample"}:
        return {"status": "error", "reason": "unexpected structured backend fields"}
    status, cex = payload["status"], payload["counterexample"]
    if status not in ("valid", "falsified", "unknown") or not isinstance(cex, list) or not all(isinstance(x, str) for x in cex):
        return {"status": "error", "reason": "invalid structured backend status or counterexample"}
    if status != "falsified" and cex:
        return {"status": "error", "reason": "unexpected counterexample for backend status"}
    expected_exit = 1 if status == "falsified" else 0
    if exit_code != expected_exit:
        return {"status": "error", "reason": "backend result conflicts with Lean exit code"}

    seen_falsified = False
    for path, message in diagnostics:
        same_source = os.path.normcase(os.path.normpath(path)) == source_path
        if status == "falsified" and same_source:
            if message.strip() == "❌ Falsified":
                seen_falsified = True
                continue
            if message.strip() == "Counterexample:" or message.lstrip().startswith("- "):
                continue
        return {"status": "error", "reason": "unexpected Lean error alongside backend result"}
    if status == "falsified" and not seen_falsified:
        return {"status": "error", "reason": "falsified result lacks the expected Lean diagnostic"}
    verdict = "undetermined" if status == "unknown" else status
    result = {"status": status, "backend_verdict": verdict,
              "reason": f"Lean-blaster reported {verdict}; no independent validation"}
    if cex:
        result["backend_counterexample"] = cex
    return result


def extract_smt(output: str, nonce: str) -> str | None:
    """Return only the actual SMT dump, excluding the structured result marker."""
    start = output.find("Smt Query:\n")
    if start < 0:
        return None
    start += len("Smt Query:\n")
    end = output.find(f"\nSA_BACKEND_{nonce}:", start)
    if end < 0:
        return None
    dumped = output[start:end].strip()
    return dumped + ("\n" if "(check-sat)" in dumped else "\n(check-sat)\n")
