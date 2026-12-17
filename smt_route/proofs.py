"""Scan Lean theorem dependencies and analyze their definitions and predicate calls."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import secrets
import sys

from . import batch
from .analyze import IDENT, lake_environment, run, valid_name
from .proof_report import write_reports

ROOT = Path(__file__).resolve().parent
ROLES = {"conclusion", "premise", "parameter_type", "proof", "definition", "type"}


def save(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def checked(cmd, cwd, env, log, timeout):
    try:
        result = run(cmd, cwd=cwd, env=env, timeout=timeout)
    except RuntimeError as exc:
        log.write_text(str(exc), encoding="utf-8")
        raise
    log.write_text(result.stdout + result.stderr, encoding="utf-8")
    if result.returncode:
        raise RuntimeError(f"Lean command failed, see {log}")
    return result.stdout


def source_build(lean, root, module, project, build, env, out, timeout):
    output = checked([lean, "--run", str(ROOT / "ProofImports.lean"), str(root), module],
                     project, env, out / "imports.log", timeout)
    order = json.loads(output)
    if (not isinstance(order, list) or not order or order[-1] != module
            or not all(isinstance(n, str) and IDENT.fullmatch(n) for n in order)
            or len(set(order)) != len(order)):
        raise ValueError("invalid import order or missing source module")
    sources = {}
    for name in order:
        if name.split(".")[0].casefold() == "smt_route":
            raise ValueError("reserved smt_route module name")
        path = root.joinpath(*name.split(".")).with_suffix(".lean").resolve()
        if not path.is_relative_to(root) or not path.is_file():
            raise ValueError(f"invalid source path for {name}")
        sources[name] = (path, hashlib.sha256(path.read_bytes()).hexdigest())
    records = []
    for i, (name, (path, digest)) in enumerate(sources.items()):
        target = build.joinpath(*name.split(".")).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        checked([lean, f"--root={root}", "-o", str(target), str(path)], project, env,
                out / f"build-{i:04d}.log", timeout)
        records.append({"module": name, "source": str(path), "sha256": digest,
                        "olean_sha256": hashlib.sha256(target.read_bytes()).hexdigest()})
    for path, digest in sources.values():
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"source changed during compilation: {path}")
    return records


def local_modules(project, out, suffix=".lean"):
    # Do not include dependency packages, other build products or hidden folders.
    for directory, dirs, files in os.walk(project):
        dirs[:] = [d for d in dirs if not d.startswith(".") and d != "sa-output"
                   and Path(directory) / d != out]
        for file in files:
            if file.endswith(suffix):
                path = (Path(directory) / file).relative_to(project).with_suffix("")
                name = ".".join(path.parts)
                if IDENT.fullmatch(name):
                    yield name


def parse_graph(output, nonce, module, scope, selected, limit, contexts):
    marker = f"SA_PROOFS_{nonce}:"
    records = [s[len(marker):] for s in output.splitlines() if s.startswith(marker)]
    if len(records) != 1:
        raise ValueError("missing or ambiguous proof scan result")
    g = json.loads(records[0])
    lists = {"roots", "nodes", "edges", "calls", "outside_scope", "truncated"}
    if (not isinstance(g, dict) or set(g) != lists | {"module"} or g["module"] != module
            or not all(isinstance(g[k], list) for k in lists)):
        raise ValueError("invalid proof scan envelope")
    for key in ("roots", "outside_scope", "truncated"):
        if not all(isinstance(n, str) and n for n in g[key]) or len(set(g[key])) != len(g[key]):
            raise ValueError(f"invalid {key} names")
    roots = set(g["roots"])
    if selected and roots != set(selected):
        raise ValueError("theorem selection mismatch")
    nodes = {}
    for node in g["nodes"]:
        name = node["name"]
        if (not isinstance(name, str) or not name or name in nodes or node["module"] not in scope
                or type(node["depth"]) is not int or not 0 <= node["depth"] <= limit
                or (node["depth"] == 0) != (name in roots)
                or node["kind"] not in {"theorem", "definition", "axiom", "opaque",
                                        "inductive", "constructor", "recursor", "quotient"}):
            raise ValueError("invalid or duplicate dependency node")
        if name in roots and (node["module"] != module or node["kind"] != "theorem"
                              or node["excluded_reason"] or not isinstance(node["statement"], str)):
            raise ValueError("invalid theorem root")
        if not IDENT.fullmatch(name):
            node["excluded_reason"] = node["excluded_reason"] or "unsupported_identifier"
        nodes[name] = node
    cut = set(g["truncated"])
    if not roots <= nodes.keys() or cut.intersection(nodes):
        raise ValueError("missing root or inconsistent truncation")
    edges = set()
    reachable = set(roots)
    for edge in g["edges"]:
        if (edge["kind"] not in ROLES or edge["from"] not in nodes
                or (edge["to"] not in nodes and edge["to"] not in cut)):
            raise ValueError("invalid dependency edge")
        key = (edge["from"], edge["to"], edge["kind"], edge.get("binder_index"))
        if key in edges:
            raise ValueError("duplicate dependency edge")
        edges.add(key)
        src_depth = nodes[edge["from"]]["depth"]
        dst_depth = nodes[edge["to"]]["depth"] if edge["to"] in nodes else limit + 1
        if dst_depth > src_depth + 1:
            raise ValueError("invalid dependency depth")
        if dst_depth == src_depth + 1:
            reachable.add(edge["to"])
    if reachable != (nodes.keys() | cut):
        raise ValueError("dependency graph contains unreachable declarations")
    wrappers = set()
    for i, call in enumerate(g["calls"]):
        if (call["theorem"] not in roots or call["callee"] not in nodes
                or nodes[call["callee"]]["kind"] != "definition"
                or call["kind"] not in {"premise", "conclusion"}
                or (call["theorem"], call["callee"], call["kind"], call["binder_index"]) not in edges
                or type(call["whole_clause"]) is not bool or not isinstance(call["expression"], str)
                or not isinstance(call["arguments"], list) or not isinstance(call["assumptions"], list)
                or not all(isinstance(arg, str) for arg in call["arguments"])
                or not all(type(idx) is int and idx >= 0 for idx in call["assumptions"])):
            raise ValueError("invalid call site")
        if call["wrapper"] is not None:
            if (not contexts or call["wrapper"] != f"SAProof{nonce}.call{i}"
                    or call["skipped"] is not None or call["wrapper"] in wrappers):
                raise ValueError("invalid call wrapper")
            wrappers.add(call["wrapper"])
        elif call["skipped"] not in {"contexts_disabled", "non_predicate", "excluded_declaration", "nested_binder"}:
            raise ValueError("missing call status")
    g["roots"].sort()
    g["nodes"].sort(key=lambda n: (n["depth"], n["name"]))
    g["edges"].sort(key=lambda e: (e["from"], e["kind"], e["to"], e["binder_index"] or 0))
    g["schema_version"] = 1
    return g


def scan(args, project, out):
    build = out / "build"
    build.mkdir(parents=True)
    lean = str(Path(args.lean).resolve())
    env = os.environ.copy()
    lake_env, _, lake_paths = lake_environment(args, lean, project, env)
    paths = [str(build), *(str((project / p).resolve()) for p in lake_paths),
             *(str(Path(p).resolve()) for p in args.lean_path)]
    if not args.lake and env.get("LEAN_PATH"):
        paths.extend(str((project / p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p)
    env["LEAN_PATH"] = os.pathsep.join(paths)
    version = checked([lean, "--version"], project, env, out / "lean_version.txt", args.timeout)
    manifest = {"module": args.module, "project": str(project), "lean": lean,
                "lean_version": version.strip(), "lean_paths": paths, "max_depth": args.max_depth,
                "contexts": args.contexts, "mode": "precompiled", "scan_only": args.scan_only}
    if args.source_root:
        root = Path(args.source_root).resolve()
        records = source_build(lean, root, args.module, project, build, env, out, args.timeout)
        manifest.update(mode="source", builds=records)
        scope = {r["module"] for r in records}
    else:
        if args.lake:
            lake = str(Path(args.lake).resolve())
            checked([lake, "build", f"+{args.module}:olean"], project, lake_env,
                    out / "lake-build.log", args.lake_timeout)
            manifest.update(mode="lake", lake=lake)
        scope = set(local_modules(project, out))
        if args.lake:
            scope.update(local_modules(project / ".lake" / "build" / "lib" / "lean", out, ".olean"))
    scope.update([args.module, *args.include_module])
    manifest["scope"] = sorted(scope)
    save(out / "manifest.json", manifest)
    nonce = secrets.token_hex(12)
    # Lean resolves a package prefix from one path. A second smt_route directory
    # would be hidden by the batch worker's Goals/Backend build directory.
    adapter = "SAProofAdapter" + nonce
    adapter_source = build / (adapter + ".lean")
    adapter_source.write_bytes((ROOT / "Proofs.lean").read_bytes())
    checked([lean, f"--root={build}", "-o", str(adapter_source.with_suffix(".olean")), str(adapter_source)],
            project, env, out / "adapter.log", args.timeout)
    generated = "SAProof" + nonce
    source = build / (generated + ".lean")
    source.write_text(f"import {adapter}\nimport {args.module}\n"
                      f'#sa_proofs "{nonce}" {args.module} {args.max_depth} {int(args.contexts)} '
                      f'"{",".join(sorted(scope))}" "{",".join(args.theorem)}"\n', encoding="utf-8")
    output = checked([lean, f"--root={build}", "-o", str(source.with_suffix(".olean")), str(source)],
                     project, env, out / "scan.log", args.timeout)
    graph = parse_graph(output, nonce, args.module, scope, args.theorem, args.max_depth, args.contexts)
    targets = [{"module": n["module"], "declaration": n["name"]} for n in graph["nodes"]
               if n["kind"] == "definition" and not n["excluded_reason"]]
    contexts = [{"module": generated, "declaration": c["wrapper"]} for c in graph["calls"] if c["wrapper"]]
    save(out / "dependencies.json", graph)
    save(out / "targets.json", {"schema_version": 1, "targets": targets})
    save(out / "context-targets.json", {"schema_version": 1, "targets": contexts})
    print(f"{len(graph['roots'])} theorems, {len(targets)} definitions, {len(contexts)} context targets",
          flush=True)
    # Reuse the exact module search order from scanning, including rebuilt local imports.
    env.pop("LEAN_PATH", None)
    return graph, targets + contexts, paths, env


def main():
    p = argparse.ArgumentParser(description=__doc__)
    batch.add_analysis_options(p)
    p.set_defaults(timeout=90)
    entry = p.add_mutually_exclusive_group(required=True)
    entry.add_argument("--module", type=valid_name)
    entry.add_argument("--file", type=Path, help="build a .lean file relative to --source-root or --project")
    p.add_argument("--theorem", type=valid_name, action="append", default=[], help="fully qualified, repeatable")
    p.add_argument("--include-module", type=valid_name, action="append", default=[], help="additional module in scope")
    p.add_argument("--max-depth", type=int, default=12)
    p.add_argument("--contexts", action="store_true", help="also analyze specialized statement predicate calls")
    p.add_argument("--scan-only", action="store_true", help="write graph and batch targets without solving")
    args = p.parse_args()
    batch.validate_options(p, args)
    project = Path(args.project).resolve()
    if not project.is_dir() or args.max_depth < 1:
        p.error("expected an existing project and positive --max-depth")
    if args.file:
        root = Path(args.source_root).resolve() if args.source_root else project
        file = args.file.resolve()
        if (not file.is_file() or not file.is_relative_to(root)) and not args.file.is_absolute():
            file = (root / args.file).resolve()
        if not file.is_file() or not file.is_relative_to(root) or file.suffix != ".lean":
            p.error("--file must be an existing .lean file under the source root")
        args.module = ".".join(file.relative_to(root).with_suffix("").parts)
        if (not IDENT.fullmatch(args.module)
                or root.joinpath(*args.module.split(".")).with_suffix(".lean").resolve() != file):
            p.error("unsupported file name")
        if not args.lake:
            args.source_root = str(root)
    out = args.out.resolve()
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        p.error("--out must be new or empty")
    out.mkdir(parents=True, exist_ok=True)
    graph, targets, paths, env = scan(args, project, out)
    code, records = 0, []
    if not args.scan_only and targets:
        options = argparse.Namespace(**vars(args))
        options.source_root = options.lake = None
        options.lean_path = paths
        code = batch.run_batch(options, targets, out / "analysis", env=env)
        records = json.loads((out / "analysis" / "batch.json").read_text(encoding="utf-8"))["targets"]
        for record in records:
            if record["status"] != "failed" and (record["defining_module"] != record["module"]
                    or record["canonical_declaration"] != record["declaration"]):
                raise ValueError("analyzed declaration does not match scanned module")
    write_reports(out, graph, records, args.scan_only, args.max_depth)
    print(f"Report: {out / 'report.md'}")
    if code == 0 and (graph["truncated"] or not graph["roots"] or (not args.scan_only and not targets)):
        return 2
    return code


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, RuntimeError, OSError, KeyError, TypeError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        sys.exit(1)
