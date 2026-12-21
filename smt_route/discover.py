"""Discover reviewable definition candidates from one compiled Lean module."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import secrets
import sys

if __package__:
    from .lean_env import run, valid_name
else:
    from lean_env import run, valid_name

ROOT = Path(__file__).resolve().parent


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--project", type=Path, required=True)
    parser.add_argument("--module", type=valid_name, required=True)
    parser.add_argument("--namespace", type=valid_name, help="include only candidates under this namespace")
    parser.add_argument("--lean-path", action="append", default=[])
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--timeout", type=int, default=30)
    args = parser.parse_args()
    if args.timeout < 1:
        parser.error("timeout must be positive")
    project = args.project.resolve()
    if not project.is_dir():
        parser.error("--project must be an existing directory")
    out = args.out.resolve()
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        parser.error("--out must be a new or empty directory")
    out.mkdir(parents=True, exist_ok=True)
    build = out / "build" / "smt_route"
    build.mkdir(parents=True)
    env = os.environ.copy()
    paths = [str(out / "build"), *(str(Path(path).resolve()) for path in args.lean_path)]
    if env.get("LEAN_PATH"):
        paths.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(paths)
    lean = str(Path(args.lean).resolve())
    version = run([lean, "--version"], cwd=project, env=env, timeout=args.timeout)
    if version.returncode:
        raise RuntimeError("Lean version check failed")
    build_result = run([lean, "-o", str(build / "Discover.olean"), str(ROOT / "Discover.lean")],
                       cwd=ROOT.parent, env=env, timeout=args.timeout)
    (out / "discover-build.log").write_text(build_result.stdout + build_result.stderr, encoding="utf-8")
    if build_result.returncode:
        raise RuntimeError("discovery adapter failed to compile; see discover-build.log")
    nonce = secrets.token_hex(16)
    source = out / "discover.lean"
    source.write_text(f'import smt_route.Discover\nimport {args.module}\n\n#sa_discover "{nonce}" {args.module}\n', encoding="utf-8")
    result = run([lean, str(source)], cwd=project, env=env, timeout=args.timeout)
    (out / "discover.log").write_text(result.stdout + result.stderr, encoding="utf-8")
    if result.returncode:
        raise RuntimeError("module discovery failed; see discover.log")
    prefix = f"SA_DISCOVERY_{nonce}:"
    messages = [line[len(prefix):] for line in result.stdout.splitlines() if line.startswith(prefix)]
    if len(messages) != 1:
        raise RuntimeError("invalid discovery output; see discover.log")
    try:
        data = json.loads(messages[0])
        if not isinstance(data, dict) or data.get("module") != args.module or not isinstance(data.get("definitions"), list):
            raise ValueError("invalid module data")
        candidates, excluded, seen = [], [], set()
        for entry in data["definitions"]:
            if not isinstance(entry, dict) or set(entry) != {"declaration", "definition_safe", "excluded_reason"}:
                raise ValueError("invalid definition record")
            name = entry["declaration"]
            if not isinstance(name, str) or type(entry["definition_safe"]) is not bool or name in seen:
                raise ValueError("invalid or duplicate definition name")
            seen.add(name)
            reason = entry["excluded_reason"]
            if reason not in (None, "private", "internal_name", "compiler_auxiliary"):
                raise ValueError("invalid exclusion reason")
            try:
                valid_name(name)
            except argparse.ArgumentTypeError:
                reason = reason or "unsupported_identifier"
            if reason is None and args.namespace and not (name == args.namespace or name.startswith(args.namespace + ".")):
                reason = "outside_namespace"
            item = {**entry, "excluded_reason": reason}
            (excluded if reason else candidates).append(item)
    except (ValueError, TypeError, KeyError) as exc:
        raise RuntimeError(f"invalid discovery data: {exc}") from exc
    candidates.sort(key=lambda x: x["declaration"])
    excluded.sort(key=lambda x: x["declaration"])
    report = {"module": args.module, "namespace": args.namespace, "mode": "precompiled",
              "freshness": "not_checked", "project": str(project), "lean": lean,
              "lean_version": version.stdout.strip(), "lean_path": paths,
              "candidates": candidates, "excluded": excluded}
    targets = {"schema_version": 1, "targets": [{"module": args.module, "declaration": x["declaration"]} for x in candidates]}
    (out / "discovery.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    (out / "targets.json").write_text(json.dumps(targets, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Found {len(candidates)} candidates, excluded {len(excluded)}; review {out / 'targets.json'}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except RuntimeError as exc:
        print(f"error: {exc}", file=sys.stderr)
        sys.exit(1)
