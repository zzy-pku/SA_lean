"""Score declaration-level static findings against the hand-labelled goals.

Only influence findings are comparable to these labels. A silent negative is
not a demonstrated counterexample. Keep the same distinction in both exports.
"""
import argparse
from collections import Counter, defaultdict
import csv
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
COLUMNS = {
    "module": "模块", "name": "声明", "goal": "目标（参数编号从 0 开始）",
    "parameter": "参数名", "expected": "人工标注", "supported_signature": "签名支持",
    "grade": "检测结果", "source": "命中方法", "miss_reason": "成立但未命中原因",
}


def run_module(lean, module, labels, target):
    """Run the same CLI as the user, without enabling verification or SMT."""
    cmd = [sys.executable, "-m", "smt_route.audit", "--lean", lean,
           "--file", str(ROOT / "examples" / (module + ".lean")), "--out", str(target)]
    for decl in labels:
        cmd.extend(["--decl", decl])
    subprocess.run(cmd, check=True, cwd=ROOT)
    rows = json.loads((target / "audit.json").read_text(encoding="utf-8"))["definitions"]
    if len(rows) != len(labels) or set(labels) != {r["declaration"] for r in rows}:
        raise ValueError(f"incomplete module {module}")
    return rows


def score_definition(module, row, labels):
    name = row["declaration"]
    summary = row["influence"]
    supported = summary["stats"]["supported"]
    detected = {}
    for finding in summary["findings"]:
        key = finding["kind"]
        if key == "independent":
            key += f":{finding['parameter_index']}"
        if key not in labels or key in detected:
            raise ValueError(f"unexpected or duplicate global finding on {name}: {key}")
        detected[key] = "reduction" if finding["engine_status"] == "reduction" else "summary"

    for goal, expected in labels.items():
        param = None
        if goal.startswith("independent:"):
            param = row["parameters"][int(goal.split(":")[1])]
        if goal in detected:
            grade = "hit" if expected == "valid" else "conflict"
        else:
            grade = "miss" if expected == "valid" else "silent"
        # Apply the same mutually exclusive categories as the course report.
        reason = ""
        if grade == "miss":
            if param is not None and not param["used"]:
                reason = "elaboration 后形参未出现"
            else:
                reason = "未判定" if supported else "不支持的签名"
        yield {"module": module, "name": name, "goal": goal, "expected": expected,
               "parameter": param["name"] if param else "", "supported_signature": supported,
               "grade": grade, "source": detected.get(goal), "miss_reason": reason}


def write_scores(out, scores):
    totals = Counter(s["grade"] for s in scores)
    sources = Counter(s["source"] for s in scores if s["grade"] == "hit")
    data = {"counts": totals, "hits_by_source": sources, "scores": scores}
    (out / "scores.json").write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    with (out / "全局性质.csv").open("w", newline="", encoding="utf-8-sig") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(COLUMNS), lineterminator="\n")
        writer.writerow(COLUMNS)
        writer.writerows(scores)
    print(len(scores), "goals", totals, sources)
    return int(bool(totals["conflict"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("SA_LEAN", "lean"))
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    if out.exists():
        parser.error("use a new directory for this benchmark")
    out.mkdir(parents=True)
    modules = defaultdict(dict)
    labels_file = ROOT / "tests/expected_results.json"
    for case in json.loads(labels_file.read_text(encoding="utf-8"))["cases"]:
        modules[case["module"]][case["declaration"]] = case["expected"]
    scores = []
    for module, labels in modules.items():
        for row in run_module(args.lean, module, labels, out / module):
            scores.extend(score_definition(module, row, labels[row["declaration"]]))
    return write_scores(out, scores)


if __name__ == "__main__":
    sys.exit(main())
