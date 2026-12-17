"""Generate Lean function goals and optionally submit them to Lean-blaster.

This is an experimental adapter, not a verified Lean-to-SMT translator.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import subprocess
import sys

if __package__:
    from .backend import extract_smt, parse_result
    from .testing import search_counterexample
else:
    from backend import extract_smt, parse_result
    from testing import search_counterexample

ROOT = Path(__file__).resolve().parent
IDENT = re.compile(r"^[^\W\d]\w*(?:\.[^\W\d]\w*)*$", re.UNICODE)


def run(command: list[str], *, cwd: Path, env: dict[str, str], timeout: int):
    try:
        return subprocess.run(command, cwd=cwd, env=env, capture_output=True,
                              text=True, encoding="utf-8", errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError(f"timeout after {timeout}s: {command[0]}") from exc
    except OSError as exc:
        raise RuntimeError(f"cannot start {command[0]}: {exc}") from exc


def valid_name(value: str) -> str:
    if not IDENT.fullmatch(value):
        raise argparse.ArgumentTypeError("expected a simple fully qualified Lean name")
    return value


def universe_declaration(goal: dict) -> str:
    levels = goal.get("universe_parameters", [])
    if not all(IDENT.fullmatch(level) for level in levels):
        raise RuntimeError("unsupported universe parameter name in generated goal")
    return f"universe {' '.join(levels)}\n\n" if levels else ""


def select_solver_goal(goal: dict, no_preprocess: bool) -> tuple[str, bool]:
    applied = bool(goal.get("preprocessing")) and not no_preprocess
    return (goal["solver_goal"] if applied else goal["goal"], applied)


def parse_extracted_goals(output: str, nonce: str, declaration: str) -> list[dict]:
    """Validate the nonce-scoped goal stream and its completion envelope."""
    prefix, end_prefix = f"SA_GOAL_{nonce}:", f"SA_GOAL_END_{nonce}:"
    lines = output.splitlines()
    goal_lines = [line[len(prefix):] for line in lines if line.startswith(prefix)]
    end_lines = [line[len(end_prefix):] for line in lines if line.startswith(end_prefix)]
    if len(end_lines) != 1:
        raise RuntimeError("goal extraction has missing or duplicate completion marker")
    end_index = next(i for i, line in enumerate(lines) if line.startswith(end_prefix))
    if any(line.startswith(prefix) for line in lines[end_index + 1:]):
        raise RuntimeError("goal extraction emitted goals after completion")
    try:
        end = json.loads(end_lines[0])
        goals = [json.loads(line) for line in goal_lines]
    except (json.JSONDecodeError, ValueError) as exc:
        raise RuntimeError("goal extraction returned invalid structured JSON") from exc
    if not isinstance(end, dict) or set(end) != {"declaration", "requested_declaration", "parameter_count", "is_predicate", "goal_count"}:
        raise RuntimeError("goal extraction has invalid completion metadata")
    count, predicate = end["parameter_count"], end["is_predicate"]
    canonical = end["declaration"]
    if (end["requested_declaration"] != declaration or not isinstance(canonical, str) or not canonical
            or type(count) is not int or count < 0
            or type(predicate) is not bool or type(end["goal_count"]) is not int
            or end["goal_count"] != count + (2 if predicate else 1) or len(goals) != end["goal_count"]):
        raise RuntimeError("goal extraction completion metadata does not match requested declaration")
    expected = {(kind, None) for kind in (("always_true", "always_false") if predicate else ("constant",))}
    expected.update(("independent", i) for i in range(count))
    seen = set()
    common = None
    required = {"declaration", "defining_module", "kind", "parameter_index", "unfold_dependencies", "binders",
                "goal", "universe_parameters", "comparison", "solver_goal", "preprocessing", "is_predicate", "definition_safe"}
    for item in goals:
        if not isinstance(item, dict) or set(item) != required:
            raise RuntimeError("goal extraction returned invalid goal fields")
        kind, index = item["kind"], item["parameter_index"]
        if not isinstance(kind, str) or (index is not None and type(index) is not int):
            raise RuntimeError("goal extraction returned invalid goal identity")
        key = (kind, index)
        if key not in expected or key in seen or item["declaration"] != canonical:
            raise RuntimeError("goal extraction returned an unexpected or duplicate goal")
        seen.add(key)
        comparison = item["comparison"]
        if (not isinstance(comparison, str) or comparison not in {"ordinary", "heterogeneous", "heterogeneous_fiberwise"}
                or (kind != "independent" and comparison == "heterogeneous_fiberwise")
                or (kind == "independent" and comparison == "heterogeneous")
                or (predicate and kind != "independent" and comparison != "ordinary")):
            raise RuntimeError("goal extraction returned invalid comparison metadata")
        binders = item["binders"]
        expected_binders = (count + 1 if comparison == "ordinary" and kind == "independent" else
                            2 * count if comparison != "ordinary" or kind == "constant" else count)
        if (not isinstance(binders, list) or len(binders) != expected_binders
                or not all(isinstance(b, dict) and isinstance(b.get("name"), str)
                           and isinstance(b.get("type"), str) and isinstance(b.get("binder_info"), str) and b.get("binder_info") in
                           {"explicit", "implicit", "strict_implicit", "instance"}
                           and isinstance(b.get("type_shape"), dict) for b in binders)):
            raise RuntimeError("goal extraction returned invalid binder metadata")
        if (type(item["is_predicate"]) is not bool or item["is_predicate"] != predicate
                or type(item["definition_safe"]) is not bool
                or not isinstance(item["goal"], str) or not item["goal"]
                or not isinstance(item["solver_goal"], str) or not item["solver_goal"]
                or item["preprocessing"] not in (None, "unused_in_elaborated_body", "definitionally_equal_applications", "simp_nat_sub_self_unused")
                or not isinstance(item["universe_parameters"], list)
                or not all(isinstance(x, str) for x in item["universe_parameters"])
                or not isinstance(item["unfold_dependencies"], list)
                or not all(isinstance(x, str) for x in item["unfold_dependencies"])
                or (item["defining_module"] is not None and not isinstance(item["defining_module"], str))):
            raise RuntimeError("goal extraction returned invalid goal metadata")
        if item["preprocessing"] is not None and (kind != "independent" or comparison != "ordinary"):
            raise RuntimeError("goal extraction returned invalid preprocessing metadata")
        shared = (item["is_predicate"], item["definition_safe"], item["defining_module"],
                  item["universe_parameters"], item["unfold_dependencies"])
        if common is not None and shared != common:
            raise RuntimeError("goal extraction returned inconsistent goal metadata")
        common = shared
    if seen != expected:
        raise RuntimeError("goal extraction omitted one or more goals")
    return goals


def lake_environment(args, lean, project, env):
    lake_env = None
    lake_vars = None
    lake_paths = []
    if args.lake:
        lake = str(Path(args.lake).resolve())
        lake_env = os.environ.copy()
        # Do not let inherited module paths shadow the workspace build.
        lake_env.pop("LEAN_PATH", None)
        lake_env.pop("LEAN_SRC_PATH", None)
        lake_info = run([lake, "env"], cwd=project, env=lake_env, timeout=args.timeout)
        if lake_info.returncode:
            raise RuntimeError("lake env failed; check the project and Lake executable")
        lake_vars = dict(line.split("=", 1) for line in lake_info.stdout.splitlines() if "=" in line)
        if not lake_vars.get("LEAN_PATH") or not lake_vars.get("LEAN_GITHASH"):
            raise RuntimeError("lake env did not provide LEAN_PATH and LEAN_GITHASH")
        git_hash = run([lean, "--githash"], cwd=project, env=lake_env, timeout=args.timeout)
        if git_hash.returncode or git_hash.stdout.strip() != lake_vars["LEAN_GITHASH"]:
            raise RuntimeError("--lean and Lake use different Lean toolchains")
        for key in ("LEAN_SYSROOT", "LEAN_SRC_PATH", "LEAN_AR", "LEAN_CC", "PATH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"):
            if key in lake_vars:
                env[key] = lake_vars[key]
        lake_paths = [path for path in lake_vars["LEAN_PATH"].split(os.pathsep) if path]
    return lake_env, lake_vars, lake_paths


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, help="path to the target Lean executable")
    parser.add_argument("--project", type=Path, required=True, help="Lean project root")
    source_mode = parser.add_mutually_exclusive_group()
    source_mode.add_argument("--source-root", type=Path, help="compile the requested module from this source root before analysis")
    source_mode.add_argument("--lake", type=Path, help="Lake executable: build the module and dependencies before analysis")
    parser.add_argument("--lake-timeout", type=int, default=300, help="seconds allowed for the Lake build")
    parser.add_argument("--module", required=True, type=valid_name)
    parser.add_argument("--decl", required=True, type=valid_name)
    parser.add_argument("--lean-path", action="append", default=[], help="extra Lean module directory; repeatable")
    parser.add_argument("--out", type=Path, required=True, help="new or empty output directory")
    parser.add_argument("--timeout", type=int, default=30)
    parser.add_argument("--blaster-path", type=Path, help="directory containing compiled Blaster.olean")
    parser.add_argument("--z3", type=Path, help="path to z3 executable used by Lean-blaster")
    parser.add_argument("--no-preprocess", action="store_true", help="submit original goals without independence preprocessing")
    parser.add_argument("--no-test-fallback", action="store_true", help="disable bounded concrete testing after backend failure")
    parser.add_argument("--test-budget", type=int, default=32, help="maximum concrete test cases per failed goal")
    parser.add_argument("--test-timeout", type=int, default=30, help="seconds allowed for each concrete test run")
    args = parser.parse_args()
    if args.timeout <= 0 or args.test_budget <= 0 or args.test_timeout <= 0 or args.lake_timeout <= 0:
        parser.error("timeouts and --test-budget must be positive")
    project = args.project.resolve()
    if not project.is_dir():
        parser.error("--project must be an existing directory")
    source = None
    source_root = None
    if args.source_root:
        source_root = args.source_root.resolve()
        if not source_root.is_dir():
            parser.error("--source-root must be an existing directory")
        if args.module.split(".")[0].casefold() == "smt_route":
            parser.error("--source-root cannot compile a module in the reserved smt_route namespace")
        source = source_root.joinpath(*args.module.split(".")).with_suffix(".lean").resolve()
        if not source.is_relative_to(source_root) or not source.is_file():
            parser.error("--source-root must contain the module's matching .lean file")
    lean = str(Path(args.lean).resolve())
    out = args.out.resolve()
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        parser.error("--out must be a new or empty directory")
    out.mkdir(parents=True, exist_ok=True)
    build = out / "build" / "smt_route"
    build.mkdir(parents=True)
    env = os.environ.copy()
    lake_env, lake_vars, lake_paths = lake_environment(args, lean, project, env)
    if args.lake:
        lake = str(args.lake.resolve())
    paths = [str(out / "build"), *lake_paths, *(str(Path(p).resolve()) for p in args.lean_path)]
    if args.blaster_path:
        if not (args.blaster_path.resolve() / "Blaster.olean").is_file():
            parser.error("--blaster-path must contain a compiled Blaster.olean")
        paths.append(str(args.blaster_path.resolve()))
    if args.z3:
        z3 = args.z3.resolve()
        if not z3.is_file():
            parser.error("--z3 must point to an existing executable")
        env["PATH"] = str(z3.parent) + os.pathsep + env.get("PATH", "")
    if not args.lake and env.get("LEAN_PATH"):
        paths.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(paths)
    version = run([lean, "--version"], cwd=project, env=env, timeout=args.timeout)
    z3_version = None
    if args.z3:
        z3_result = run([str(args.z3.resolve()), "--version"], cwd=project, env=env, timeout=args.timeout)
        if z3_result.returncode:
            raise RuntimeError("configured z3 executable failed its version check")
        z3_version = z3_result.stdout.strip()
    (out / "lean_version.txt").write_text(version.stdout + version.stderr, encoding="utf-8")
    manifest = {"project": str(project), "module": args.module,
        "declaration": args.decl, "lean": lean, "lean_version": version.stdout.strip(),
        "blaster_path": str(args.blaster_path.resolve()) if args.blaster_path else None,
        "z3": str(args.z3.resolve()) if args.z3 else None, "z3_version": z3_version,
        "lean_path": paths, "timeout_seconds": args.timeout, "no_preprocess": args.no_preprocess,
        "test_fallback": not args.no_test_fallback, "test_budget": args.test_budget,
        "test_timeout_seconds": args.test_timeout,
        "target_build": {"mode": "precompiled", "freshness": "not_checked"}}
    def write_manifest():
        (out / "manifest.json").write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    write_manifest()
    if args.lake:
        manifest["target_build"] = {"mode": "lake", "lake": lake, "target": f"+{args.module}:olean",
                                    "lean_githash": lake_vars["LEAN_GITHASH"], "status": "building"}
        write_manifest()
        try:
            lake_build = run([lake, "build", f"+{args.module}:olean"], cwd=project,
                             env=lake_env, timeout=args.lake_timeout)
        except RuntimeError as exc:
            (out / "lake-build.log").write_text(str(exc) + "\n", encoding="utf-8")
            manifest["target_build"]["status"] = "error"
            write_manifest()
            raise RuntimeError("Lake build failed; see lake-build.log") from exc
        (out / "lake-build.log").write_text(lake_build.stdout + lake_build.stderr, encoding="utf-8")
        if lake_build.returncode:
            manifest["target_build"]["status"] = "error"
            write_manifest()
            raise RuntimeError("Lake build failed; see lake-build.log")
        manifest["target_build"]["status"] = "built"
        write_manifest()
    compilation = run([lean, "-o", str(build / "Goals.olean"), str(ROOT / "Goals.lean")],
                      cwd=ROOT.parent, env=env, timeout=args.timeout)
    (out / "generator-build.log").write_text(compilation.stdout + compilation.stderr, encoding="utf-8")
    if compilation.returncode:
        raise RuntimeError("goal generator failed to compile; see generator-build.log")
    adapter_error = None
    if args.blaster_path:
        try:
            adapter = run([lean, "-o", str(build / "Backend.olean"), str(ROOT / "Backend.lean")],
                          cwd=ROOT.parent, env=env, timeout=args.timeout)
            (out / "backend-build.log").write_text(adapter.stdout + adapter.stderr, encoding="utf-8")
            if adapter.returncode:
                adapter_error = "structured backend adapter failed to compile; see backend-build.log"
        except RuntimeError as exc:
            adapter_error = f"structured backend adapter could not compile: {exc}"
            (out / "backend-build.log").write_text(str(exc) + "\n", encoding="utf-8")
    if source is not None:
        target_olean = (out / "build").joinpath(*args.module.split(".")).with_suffix(".olean")
        target_olean.parent.mkdir(parents=True, exist_ok=True)
        digest_before = hashlib.sha256(source.read_bytes()).hexdigest()
        manifest["target_build"] = {"mode": "source", "source_root": str(source_root),
                                    "source": str(source), "source_sha256": digest_before,
                                    "status": "building", "dependencies_freshness": "not_checked"}
        write_manifest()
        try:
            built = run([lean, f"--root={source_root}", "-o", str(target_olean), str(source)],
                        cwd=project, env=env, timeout=args.timeout)
        except RuntimeError as exc:
            (out / "target-build.log").write_text(str(exc) + "\n", encoding="utf-8")
            manifest["target_build"]["status"] = "error"
            write_manifest()
            raise RuntimeError("target module build failed; see target-build.log") from exc
        (out / "target-build.log").write_text(built.stdout + built.stderr, encoding="utf-8")
        digest_after = hashlib.sha256(source.read_bytes()).hexdigest()
        if built.returncode or digest_after != digest_before or not target_olean.is_file():
            manifest["target_build"]["status"] = "error"
            manifest["target_build"]["source_sha256_after"] = digest_after
            write_manifest()
            raise RuntimeError("target module build failed or source changed during build; see target-build.log")
        manifest["target_build"].update(status="built", olean=str(target_olean),
            olean_sha256=hashlib.sha256(target_olean.read_bytes()).hexdigest())
        write_manifest()
    input_file = out / "extract.lean"
    extraction_nonce = secrets.token_hex(16)
    input_file.write_text(f'import smt_route.Goals\nimport {args.module}\n\n#semantic_goals_v2 "{extraction_nonce}" {args.decl}\n', encoding="utf-8")
    extracted = run([lean, str(input_file)], cwd=project, env=env, timeout=args.timeout)
    (out / "extract.log").write_text(extracted.stdout + extracted.stderr, encoding="utf-8")
    if extracted.returncode:
        raise RuntimeError("goal generation failed; see extract.log")
    goals = parse_extracted_goals(extracted.stdout, extraction_nonce, args.decl)
    manifest["canonical_declaration"] = goals[0]["declaration"]
    defining_modules = {goal.get("defining_module") for goal in goals}
    if len(defining_modules) != 1:
        raise RuntimeError("goal generator returned inconsistent declaration provenance")
    defining_module = next(iter(defining_modules))
    manifest["defining_module"] = defining_module
    write_manifest()
    if (args.source_root or args.lake) and defining_module != args.module:
        raise RuntimeError(f"declaration is defined in module {defining_module!r}, not the rebuilt module {args.module!r}; "
                           "use its defining module when rebuilding the target")
    (out / "goals.json").write_text(json.dumps(goals, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    results = []
    for i, goal in enumerate(goals):
        result = {**goal, "backend": "lean-blaster", "status": "not_run", "reason": "no compiled Lean-blaster specified"}
        if args.blaster_path:
            source = out / f"query-{i:03d}.lean"
            nonce = secrets.token_hex(16)
            solver_goal, preprocessing_applied = select_solver_goal(goal, args.no_preprocess)
            result["preprocessing_applied"] = preprocessing_applied
            result["submitted_goal"] = solver_goal
            original = ""
            if preprocessing_applied:
                original = "-- Original goal before independence preprocessing:\n" + "".join(
                    f"-- {line}\n" for line in goal["goal"].splitlines()) + "\n"
            source.write_text(f"import smt_route.Backend\nimport {args.module}\n\n{universe_declaration(goal)}{original}#sa_blaster \"{nonce}\" {args.timeout} [{solver_goal}]\n", encoding="utf-8")
            try:
                if adapter_error is not None:
                    result.update(status="error", reason=adapter_error, log="backend-build.log")
                else:
                    proc = run([lean, str(source)], cwd=project, env=env, timeout=args.timeout + 10)
                    output = proc.stdout + proc.stderr
                    (out / f"query-{i:03d}.log").write_text(output, encoding="utf-8")
                    result.update(parse_result(output, proc.returncode, nonce, source))
                    dumped = extract_smt(output, nonce) if result["status"] != "error" else None
                    if dumped is not None:
                        (out / f"query-{i:03d}.smt2").write_text(dumped, encoding="utf-8")
                        result["smt_query"] = f"query-{i:03d}.smt2"
                    result["exit_code"] = proc.returncode
                    result["log"] = f"query-{i:03d}.log"
            except RuntimeError as exc:
                result.update(status="unknown" if str(exc).startswith("timeout") else "error", reason=str(exc))
                (out / f"query-{i:03d}.log").write_text(str(exc) + "\n", encoding="utf-8")
                result["log"] = f"query-{i:03d}.log"
            result["backend_status"] = result["status"]
            result["backend_reason"] = result["reason"]
            if result["status"] in {"unknown", "error"} and not args.no_test_fallback:
                try:
                    testing = search_counterexample(lean, project, args.module, goal, env, out, i,
                                                    args.test_budget, args.test_timeout)
                except Exception as exc:
                    testing = {"engine": "bounded_concrete", "status": "error", "reason": str(exc)}
                result["testing"] = testing
                if testing["status"] == "counterexample_found":
                    result.update(status="falsified", result_source="concrete_testing",
                                  reason="concrete execution found a counterexample to the generated goal")
            if result["status"] in {"valid", "falsified"} and "result_source" not in result:
                result["result_source"] = "backend"
        results.append(result)
        parameter = f"[{goal['parameter_index']}]" if goal["parameter_index"] is not None else ""
        backend_status = result.get("backend_verdict", result.get("backend_status", "not_run"))
        source = result.get("result_source", "unresolved")
        testing_status = result.get("testing", {}).get("status")
        testing_text = f", testing={testing_status}" if testing_status else ""
        print(f"{goal['kind']}{parameter}: {result['status']} (backend={backend_status}, source={source}{testing_text})", flush=True)
    (out / "results.json").write_text(json.dumps(results, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Generated {len(goals)} goals: {out / 'goals.json'}")
    print(f"Results: {out / 'results.json'}")
    return 0 if args.blaster_path and all(r["status"] not in {"error", "not_run"} for r in results) else 2


if __name__ == "__main__":
    try:
        sys.exit(main())
    except RuntimeError as exc:
        print(f"error: {exc}", file=sys.stderr)
        sys.exit(1)
