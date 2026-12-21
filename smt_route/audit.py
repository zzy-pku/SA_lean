"""Scan a Lean 4 module for ineffective parameters, clauses and weak postconditions."""
from __future__ import annotations

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import secrets
import shutil
import sys
import time

from .lean_env import IDENT, ROOT, checked, lake_environment, save, source_build, valid_name

ENGINES = ("clauses", "influence")


def parse_scan(text, nonce, module, requested):
    prefix = f"SA_AUDIT_{nonce}:"
    payloads = [line[len(prefix):] for line in text.splitlines() if line.startswith(prefix)]
    if len(payloads) != 1:
        raise ValueError("expected exactly one completed audit")
    data = json.loads(payloads[0])
    if not isinstance(data, dict) or data.get("module") != module or not isinstance(data.get("definitions"), list):
        raise ValueError("unexpected module in audit response")
    seen = set()
    for row in data["definitions"]:
        name = row.get("declaration")
        if not isinstance(name, str) or not name or name in seen:
            raise ValueError("missing or duplicate declaration")
        seen.add(name)
        for key in ENGINES:
            engine = row.get(key)
            if not isinstance(engine, dict) or not isinstance(engine.get("stats"), dict) or not isinstance(engine.get("findings"), list):
                raise ValueError(f"invalid {key} result for {name}")
            for f in engine["findings"]:
                if (not isinstance(f, dict) or not all(isinstance(f.get(k), str) for k in
                        ("kind", "reason", "expression", "status", "path")) or
                        not isinstance(f.get("evidence"), list) or not all(isinstance(s, str) for s in f["evidence"])):
                    raise ValueError(f"invalid {key} evidence for {name}")
                # A transfer rule is not a kernel proof. Expose the distinction
                # even if the engine uses "proved" for its internal lattice fact.
                f["engine_status"] = f["status"]
                f["status"] = "static"
                if f["kind"] == "independent":
                    f["variation"] = variation(row["parameters"], f.get("parameter_index"))
    if requested and seen != set(requested):
        raise ValueError("audited declaration set differs from the requested set")
    return data


def variation(params, index):
    if type(index) is not int or not 0 <= index < len(params) or any(not p.get("samples") for p in params):
        return None
    left = [p["samples"][0] for p in params]
    right = left.copy()
    right[index] = params[index]["samples"][1]
    return {"left": left, "right": right, "source": "closed_builtin_arguments"}


def cli(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    src = p.add_mutually_exclusive_group(required=True)
    src.add_argument("--demo", action="store_true", help="run the bundled AuditDemo including two output searches")
    src.add_argument("--file", type=Path, help="Lean source; resolve imports from its directory unless --source-root is given")
    src.add_argument("--module", type=valid_name, help="module name, precompiled unless --source-root or --lake is used")
    p.add_argument("--project", type=Path, default=Path.cwd(), help="working directory for Lean and Lake")
    p.add_argument("--lean", default=os.environ.get("SA_LEAN") or "lean")
    build = p.add_mutually_exclusive_group()
    build.add_argument("--source-root", type=Path)
    build.add_argument("--lake", type=Path, help="Lake executable to build the requested module")
    p.add_argument("--lean-path", action="append", type=Path, default=[])
    p.add_argument("--decl", action="append", type=valid_name, default=[], help="repeat to select specific definitions")
    p.add_argument("--output-param", action="append", default=[], metavar="DECL:PARAM",
                   help="look for two acceptable values of this explicit result parameter")
    p.add_argument("--budget", type=int, default=4096, help="maximum input/output combinations per postcondition")
    p.add_argument("--no-refs", action="store_true", help="skip in-module theorem references and their axioms")
    p.add_argument("--timeout", type=int, default=120, help="seconds per Lean process")
    p.add_argument("--out", type=Path, help="new or empty directory, defaults to sa-output/audit-<unique id>")
    backend = p.add_mutually_exclusive_group()
    backend.add_argument("--verify", action="store_true", help="try kernel-checked global proofs and counterexample tests")
    backend.add_argument("--blaster-path", type=Path, help="run existing global SMT and testing pipeline instead")
    p.add_argument("--z3", type=Path)
    p.add_argument("--test-budget", type=int, default=8, help="bounded tests per unresolved global goal")
    args = p.parse_args(argv)
    if min(args.timeout, args.budget, args.test_budget) < 1:
        p.error("timeout and budgets must be positive")
    if args.z3 and not args.blaster_path:
        p.error("--z3 requires --blaster-path")
    if args.blaster_path and not (args.blaster_path / "Blaster.olean").is_file():
        p.error("--blaster-path must contain Blaster.olean")
    if args.z3 and not args.z3.is_file():
        p.error("--z3 must be an executable path")
    if args.demo:
        if args.source_root or args.lake:
            p.error("--demo builds from its own source root")
        args.file = ROOT.parent / "examples" / "AuditDemo.lean"
        if not args.output_param:
            args.output_param = [f"{n}:result" for n in ("AuditDemo.change", "AuditDemo.changeChecked")
                                 if not args.decl or n in args.decl]
    if args.file:
        if args.lake or not args.file.is_file() or args.file.suffix != ".lean":
            p.error("--file needs an existing .lean file; use --module for Lake")
        args.source_root = (args.source_root or args.file.resolve().parent).resolve()
        try:
            parts = args.file.resolve().relative_to(args.source_root).with_suffix("").parts
        except ValueError:
            p.error("--file must be inside --source-root")
        if any("." in part or not IDENT.fullmatch(part) for part in parts):
            p.error("source path must consist of simple Lean identifiers")
        args.module = ".".join(parts)
    if args.module.split(".")[0].casefold() == "smt_route":
        p.error("smt_route is reserved for the analyzer")
    args.outputs = {}
    for item in args.output_param:
        decl, _, param = item.partition(":")
        if (not IDENT.fullmatch(decl) or not IDENT.fullmatch(param) or "." in param or
                decl in args.outputs or (args.decl and decl not in args.decl)):
            p.error("use one --output-param DECL:PARAM per selected declaration")
        args.outputs[decl] = param
    exe = shutil.which(args.lean)
    if not exe and args.lean == "lean":
        bundled = ROOT.parent.parent / "lean-4.24.0-windows/bin/lean.exe"
        if bundled.is_file():
            exe = str(bundled)
    if not exe:
        p.error("Lean executable not found; pass --lean or set SA_LEAN")
    args.lean = str(Path(exe).absolute())
    args.project = args.project.resolve()
    if not args.project.is_dir():
        p.error("project directory does not exist")
    args.out = (args.out or ROOT.parent / "sa-output" / ("audit-" + secrets.token_hex(5))).resolve()
    if args.out.exists() and (not args.out.is_dir() or any(args.out.iterdir())):
        p.error("--out must be new or empty")
    return args


def prepare(args):
    out, project, lean = args.out, args.project, args.lean
    build = out / "build"
    (build / "smt_route").mkdir(parents=True)
    env = os.environ.copy()
    lake_env, _, lake_paths = lake_environment(args, lean, project, env)
    paths = [str(build), *lake_paths, *(str(p.resolve()) for p in args.lean_path)]
    if not args.lake and env.get("LEAN_PATH"):
        paths.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(paths)
    version = checked([lean, "--version"], project, env, out / "lean_version.txt", args.timeout).strip()
    manifest = {"lean_version": version, "lean": lean, "project": str(project), "paths": paths,
                "module": args.module, "requested": args.decl, "mode": "precompiled", "sources": [],
                "timeout": args.timeout, "references": not args.no_refs, "budget": args.budget,
                "outputs": args.outputs, "verification": "smt" if args.blaster_path else "lean" if args.verify else "off"}
    if args.source_root:
        manifest["mode"] = "source"
        manifest["sources"] = source_build(lean, args.source_root.resolve(), args.module, project,
                                           build, env, out, args.timeout)
    elif args.lake:
        checked([str(args.lake.resolve()), "build", f"+{args.module}:olean"], project, lake_env,
                out / "lake-build.log", max(args.timeout, 300))
        manifest["mode"] = "lake"
    save(out / "manifest.json", manifest)
    for name in ("Clauses", "Influence", "Goals", "Audit"):
        target = build / "smt_route" / (name + ".olean")
        checked([lean, "-o", str(target), str(ROOT / (name + ".lean"))], ROOT.parent, env,
                out / f"{name}-build.log", args.timeout)
    return env, manifest


def scan(args, env):
    nonce = secrets.token_hex(12)
    query = args.out / "scan.lean"
    names = ",".join(args.decl)
    query.write_text(f'import smt_route.Audit\nimport {args.module}\n\nset_option maxHeartbeats 2000000 in\n'
                     f'#sa_audit "{nonce}" {args.module} "{names}" {int(not args.no_refs)}\n', encoding="utf-8")
    raw = checked([args.lean, str(query)], args.project, env, args.out / "scan.log", args.timeout)
    return parse_scan(raw, nonce, args.module, args.decl)


def check_definitions(args, env, rows):
    """Run optional checks on selected rows, keeping per-declaration errors."""
    rows.sort(key=lambda row: (row.get("line") or 10**10, row["declaration"]))
    missing = args.outputs.keys() - {r["declaration"] for r in rows}
    if missing:
        raise ValueError("output search target not in scan: " + ", ".join(sorted(missing)))
    errors = []
    for i, row in enumerate(rows):
        name = row["declaration"]
        for engine in ENGINES:
            if row[engine].get("error"):
                errors.append(f"{name} / {engine}: {row[engine]['error']}")
        if name in args.outputs:
            from .ambiguity import search
            work = args.out / f"output-{i:04d}"
            work.mkdir()
            row["ambiguity"] = search(args.lean, args.project, args.module, name, args.outputs[name],
                                      work, env, args.timeout, args.budget)
            row["ambiguity"]["directory"] = work.name
            if row["ambiguity"]["status"] in {"unsupported", "error", "timeout"}:
                errors.append(f"{name} / output: {row['ambiguity'].get('reason', row['ambiguity']['status'])}")
        if args.verify or args.blaster_path:
            from .recheck import verify
            if args.decl or row["influence"]["findings"]:
                try:
                    verify(args, row, env, i)
                except (RuntimeError, ValueError, OSError) as exc:
                    errors.append(f"{name} / verification: {exc}")
    return errors


def main(argv=None):
    args = cli(argv)
    start = time.monotonic()
    args.out.mkdir(parents=True, exist_ok=True)
    print(f"SA Lean  ·  {args.module}  ·  {args.out}", flush=True)
    env, manifest = prepare(args)
    data = scan(args, env)
    rows = data["definitions"]
    errors = check_definitions(args, env, rows)
    findings = [f for r in rows for k in (*ENGINES, "ambiguity") for f in r.get(k, {}).get("findings", [])]
    data.update(schema_version=1, errors=errors, manifest=manifest, elapsed_seconds=round(time.monotonic() - start, 2),
                counts={"definitions": len(rows), "findings": len(findings), "errors": len(errors),
                        "by_kind": dict(Counter(f["kind"] for f in findings))})
    save(args.out / "audit.json", data)
    from .audit_report import write_reports
    write_reports(args.out, data)
    print(f"{len(rows)} definitions, {len(findings)} findings, {len(errors)} errors. {args.out / 'report.html'}")
    return 2 if errors else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, RuntimeError, OSError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        sys.exit(1)
