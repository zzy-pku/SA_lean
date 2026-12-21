"""Analyze an explicit list of Lean declarations and retain per-target evidence."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
from pathlib import Path
import subprocess
import sys

from .lean_env import valid_name

ROOT = Path(__file__).resolve().parent
STATUSES = {"valid", "falsified", "unknown", "error", "not_run"}
KINDS = {"constant", "always_true", "always_false", "independent"}


def load_targets(path: Path) -> list[dict]:
    try:
        data = json.loads(path.read_text(encoding="utf-8-sig"))
    except (OSError, ValueError) as exc:
        raise ValueError(f"cannot read targets: {exc}") from exc
    if not isinstance(data, dict) or set(data) != {"schema_version", "targets"} or type(data["schema_version"]) is not int or data["schema_version"] != 1:
        raise ValueError("expected schema_version 1 and targets")
    targets = data["targets"]
    if not isinstance(targets, list) or not targets:
        raise ValueError("targets must be a non-empty list")
    seen = set()
    for target in targets:
        if not isinstance(target, dict) or set(target) != {"module", "declaration"}:
            raise ValueError("each target must contain only module and declaration")
        for key in ("module", "declaration"):
            if not isinstance(target[key], str):
                raise ValueError(f"{key} must be a string")
            try:
                valid_name(target[key])
            except argparse.ArgumentTypeError as exc:
                raise ValueError(f"invalid {key}: {target[key]!r}") from exc
        identity = (target["module"], target["declaration"])
        if identity in seen:
            raise ValueError(f"duplicate target: {identity}")
        seen.add(identity)
    return targets


def goal_key(item: dict) -> tuple[str, int | None]:
    kind, index = item.get("kind"), item.get("parameter_index")
    if kind not in KINDS or (kind == "independent" and (type(index) is not int or index < 0)):
        raise ValueError("invalid goal kind or parameter index")
    if kind != "independent" and index is not None:
        raise ValueError("unexpected parameter index")
    return kind, index


def summarize(target: dict, goals, results, canonical_declaration: str | None = None) -> list[dict]:
    if not isinstance(goals, list) or not goals or not isinstance(results, list):
        raise ValueError("goals and results must be nonempty lists")
    canonical = canonical_declaration if canonical_declaration is not None else target["declaration"]
    if not isinstance(canonical, str) or not canonical:
        raise ValueError("invalid canonical declaration")
    expected = {}
    for goal in goals:
        if not isinstance(goal, dict) or goal.get("declaration") != canonical:
            raise ValueError("goal declaration mismatch")
        key = goal_key(goal)
        if key in expected:
            raise ValueError("duplicate goal")
        expected[key] = goal
    found = {}
    for result in results:
        if not isinstance(result, dict) or result.get("declaration") != canonical:
            raise ValueError("result declaration mismatch")
        key = goal_key(result)
        if key in found or key not in expected:
            raise ValueError("duplicate or unexpected result")
        if result.get("status") not in STATUSES:
            raise ValueError("invalid result status")
        status = result["status"]
        source = result.get("result_source")
        if status in {"valid", "falsified"} and source not in {"backend", "finite_smt", "concrete_testing"}:
            raise ValueError("decisive result is missing its evidence source")
        if source == "backend" and result.get("backend_status") != status:
            raise ValueError("backend status disagrees with result")
        if source == "finite_smt":
            finite = result.get("finite_smt")
            if (result.get("backend_status") not in {"unknown", "error"}
                    or status not in {"valid", "falsified"} or not isinstance(finite, dict)
                    or finite.get("status") != status or type(finite.get("rows")) is not int
                    or not 1 <= finite["rows"] <= 1024 or not all(finite.get(k) for k in ("table", "query", "log"))
                    or (status == "falsified") != bool(finite.get("witness"))):
                raise ValueError("missing or inconsistent finite SMT evidence")
        if source == "concrete_testing":
            testing = result.get("testing")
            if status != "falsified" or not isinstance(testing, dict) or testing.get("status") != "counterexample_found" or not isinstance(testing.get("witness"), dict):
                raise ValueError("concrete result is missing its counterexample")
        for field in ("goal", "comparison", "comparison_mode", "parameter_count", "defining_module", "binders"):
            if result.get(field) != expected[key].get(field):
                raise ValueError(f"result {field} does not match the generated goal")
        found[key] = result
    if set(found) != set(expected):
        raise ValueError("one or more generated goals are missing results")
    summaries = []
    for key in expected:
        item = found[key]
        index = item.get("parameter_index")
        binders = item.get("binders")
        if not isinstance(binders, list):
            raise ValueError("missing binder metadata")
        if index is not None and (index >= len(binders) or not isinstance(binders[index], dict)):
            raise ValueError("invalid parameter metadata")
        name = binders[index].get("name") if index is not None else None
        summaries.append({"kind": key[0], "parameter_index": index, "parameter_name": name,
                          "parameter_role": binders[index].get("role") if index is not None else None,
                          "comparison_mode": item.get("comparison_mode"),
                          "status": item["status"], "result_source": item.get("result_source"),
                          "backend_status": item.get("backend_status"), "reason": item.get("reason"),
                          "comparison": item.get("comparison"), "testing": item.get("testing"),
                          "finite_smt": item.get("finite_smt"), "log": item.get("log")})
    return summaries


def add_analysis_options(p):
    p.add_argument("--lean", required=True)
    p.add_argument("--project", required=True)
    p.add_argument("--out", type=Path, required=True)
    source = p.add_mutually_exclusive_group()
    source.add_argument("--source-root")
    source.add_argument("--lake")
    p.add_argument("--lean-path", action="append", default=[])
    p.add_argument("--blaster-path")
    p.add_argument("--z3")
    p.add_argument("--timeout", type=int, default=30)
    p.add_argument("--lake-timeout", type=int, default=300)
    p.add_argument("--case-timeout", type=int, default=900)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--test-budget", type=int, default=32)
    p.add_argument("--test-timeout", type=int, default=30)
    p.add_argument("--comparison-mode", choices=("semantic", "strict"), default="semantic")
    p.add_argument("--no-preprocess", action="store_true")
    p.add_argument("--no-test-fallback", action="store_true")


def validate_options(p, args):
    if min(args.timeout, args.lake_timeout, args.case_timeout, args.jobs, args.test_budget, args.test_timeout) < 1:
        p.error("jobs, timeouts and test budget must be positive")
    if args.lake and args.jobs != 1:
        p.error("Lake batch builds require --jobs 1")


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--targets", type=Path, required=True)
    add_analysis_options(p)
    args = p.parse_args()
    validate_options(p, args)
    try:
        targets = load_targets(args.targets)
    except ValueError as exc:
        p.error(str(exc))
    out = args.out.resolve()
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        p.error("--out must be a new or empty directory")
    return run_batch(args, targets, out)


def run_batch(args, targets, out, *, env=None) -> int:
    out.mkdir(parents=True, exist_ok=True)
    (out / "targets.json").write_text(json.dumps({"schema_version": 1, "targets": targets}, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    def run_target(index, target):
        label = f"case-{index:04d}"
        case_dir = out / label
        cmd = [sys.executable, str(ROOT / "analyze.py"), "--lean", args.lean, "--project", args.project,
               "--module", target["module"], "--decl", target["declaration"], "--out", str(case_dir),
               "--comparison-mode", args.comparison_mode,
               "--timeout", str(args.timeout), "--lake-timeout", str(args.lake_timeout),
               "--test-budget", str(args.test_budget), "--test-timeout", str(args.test_timeout)]
        for flag, value in (("--source-root", args.source_root), ("--lake", args.lake),
                            ("--blaster-path", args.blaster_path), ("--z3", args.z3)):
            if value:
                cmd.extend([flag, value])
        for value in args.lean_path:
            cmd.extend(["--lean-path", value])
        for flag, enabled in (("--no-preprocess", args.no_preprocess), ("--no-test-fallback", args.no_test_fallback)):
            if enabled:
                cmd.append(flag)
        record = {**target, "directory": label, "run_log": f"{label}.log"}
        try:
            proc = subprocess.run(cmd, cwd=Path.cwd(), env=env, capture_output=True, text=True, encoding="utf-8",
                                  errors="replace", timeout=args.case_timeout)
            (out / record["run_log"]).write_text(proc.stdout + proc.stderr, encoding="utf-8")
            record["exit_code"] = proc.returncode
            if proc.returncode not in (0, 2):
                raise ValueError(f"analysis process failed (exit {proc.returncode})")
            goals = json.loads((case_dir / "goals.json").read_text(encoding="utf-8"))
            results = json.loads((case_dir / "results.json").read_text(encoding="utf-8"))
            manifest = json.loads((case_dir / "manifest.json").read_text(encoding="utf-8"))
            if (not isinstance(manifest, dict) or manifest.get("module") != target["module"]
                    or manifest.get("declaration") != target["declaration"]):
                raise ValueError("analysis manifest does not match the requested target")
            canonical = manifest.get("canonical_declaration")
            if not isinstance(canonical, str) or not canonical:
                raise ValueError("analysis manifest is missing the canonical declaration")
            record["defining_module"] = manifest.get("defining_module")
            record["canonical_declaration"] = canonical
            record["goals"] = summarize(target, goals, results, canonical)
            record["status"] = "complete" if all(x["status"] in {"valid", "falsified"} for x in record["goals"]) else "unresolved"
        except (OSError, ValueError, TypeError, IndexError, KeyError) as exc:
            record.update(status="failed", error=str(exc))
        except subprocess.TimeoutExpired:
            (out / record["run_log"]).write_text(f"Analysis exceeded {args.case_timeout} seconds.\n", encoding="utf-8")
            record.update(status="failed", error="case timeout")
        return index, record

    records = [None] * len(targets)
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        futures = [executor.submit(run_target, i, target) for i, target in enumerate(targets)]
        for future in as_completed(futures):
            i, record = future.result()
            records[i] = record
            print(f"{record['declaration']}: {record['status']}", flush=True)
    case_counts = Counter(record["status"] for record in records)
    goal_counts = Counter(goal["status"] for record in records for goal in record.get("goals", []))
    report = {"schema_version": 1, "target_count": len(targets),
              "configuration": {"working_directory": str(Path.cwd()), "lean": args.lean, "project": str(Path(args.project).resolve()),
                  "source_root": args.source_root, "lake": args.lake, "lean_paths": args.lean_path,
                  "blaster_path": args.blaster_path, "z3": args.z3, "jobs": args.jobs,
                  "timeout": args.timeout, "lake_timeout": args.lake_timeout, "case_timeout": args.case_timeout,
                  "test_budget": args.test_budget, "test_timeout": args.test_timeout,
                  "comparison_mode": args.comparison_mode,
                  "no_preprocess": args.no_preprocess, "test_fallback": not args.no_test_fallback},
              "case_counts": {x: case_counts[x] for x in ("complete", "unresolved", "failed")},
              "goal_counts": {x: goal_counts[x] for x in ("valid", "falsified", "unknown", "error", "not_run")},
              "targets": records}
    (out / "batch.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Report: {out / 'batch.json'}", flush=True)
    return 1 if case_counts["failed"] else 2 if case_counts["unresolved"] else 0


if __name__ == "__main__":
    sys.exit(main())
