"""Scan fixed mathematical data modules with the project's own #sa_audit command.

From the SA_lean root use Python 3.10+, Lean 4.24.0 and optionally compiled
Mathlib v4.24.0. A fresh output directory is required. modules.json is frozen
to the released Lean distribution and the locally available Mathlib subset.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import secrets
import shutil
import subprocess
import sys

ROOT = Path.cwd()
sys.path.insert(0, str(ROOT))
from smt_route.audit import parse_scan
from smt_route.lean_env import IDENT


def write(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--mathlib", type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--build", type=Path, help="Optional existing build directory from a prior audit")
    parser.add_argument("--group", action="append")
    args = parser.parse_args()
    lean = Path(shutil.which(args.lean)).absolute()
    std = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip())
    groups = json.loads(Path(__file__).with_name("modules.json").read_text(encoding="utf8"))
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    if not args.build:
        subprocess.run([sys.executable,"-m","smt_route.audit","--lean",str(lean),"--module",
                        "Std.Time.Date.PlainDate","--no-refs","--out",str(out/"initial")],check=True)
        args.build = out/"initial"/"build"
    assert (args.build/"smt_route"/"Audit.olean").is_file()
    manifest = {"lean":subprocess.check_output([lean, "--version"],text=True).strip(),"groups":{}}
    for name,modules in groups.items():
        if args.group and name not in args.group:
            continue
        paths = [args.build.resolve()]
        sources = std/"src"/"lean"
        if name=="library":
            if args.mathlib is None:
                continue
            sources = args.mathlib.resolve()
            libs = [sources, *sorted((sources/".lake"/"packages").glob("*/"))]
            paths += [p/".lake"/"build"/"lib"/"lean" for p in libs]
        assert len(set(modules))==len(modules) and all(IDENT.fullmatch(m) for m in modules)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)))
        tag = secrets.token_hex(10)
        src = "import smt_route.Audit\n"+"".join(f"import {m}\n" for m in modules)
        for i,m in enumerate(modules):
            src += f'set_option maxHeartbeats 2000000 in\n#sa_audit "{tag}_{i}" {m} "" 0\n'
        runner = out/(name+".lean")
        runner.write_text(src,encoding="utf8")
        print("Checking",name,len(modules),"modules",flush=True)
        proc = subprocess.run([str(lean),str(runner)],env=env,stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT,timeout=240,encoding="utf8")
        (out/(name+".log")).write_text(proc.stdout,encoding="utf8")
        if proc.returncode:
            print("Failed",name,proc.returncode,proc.stdout[:300],flush=True)
            manifest["groups"][name] = {"error":"Lean process failed"}
            continue
        lines = {s.split(":",1)[0]:s for s in proc.stdout.splitlines() if s.startswith("SA_AUDIT_")}
        assert len(lines)==len(modules)
        data = []
        for i,m in enumerate(modules):
            row = parse_scan(lines[f"SA_AUDIT_{tag}_{i}"],f"{tag}_{i}",m,[])
            f = sources.joinpath(*m.split(".")).with_suffix(".lean")
            row["source_sha256"] = hashlib.sha256(f.read_bytes()).hexdigest() if f.is_file() else None
            data.append(row)
        write(out/(name+".json"),data)
        rows = [r for module in data for r in module["definitions"]]
        summary = {"modules":len(data),"with_defs":sum(bool(m["definitions"]) for m in data),
                   "definitions":len(rows),"excluded":sum(m["excluded"] for m in data),
                   "scalar":sum(bool(r["influence"]["stats"].get("supported")) for r in rows),
                   "visits_capped":sum(bool(r["clauses"]["stats"].get("budget_hits")) for r in rows),
                   "errors":sum("error" in r[k] for r in rows for k in ("influence","clauses")),
                   "findings":sum(len(r[k]["findings"]) for r in rows for k in ("influence","clauses"))}
        manifest["groups"][name] = summary
        write(out/"summary.json",manifest)
        print(name,summary,flush=True)
    write(out/"summary.json",manifest)
    return int(any("error" in s for s in manifest["groups"].values()))


if __name__=="__main__":
    sys.exit(main())
