"""Batch SA Lean audit of the pinned VERINA task declarations (no proof stubs).
Run from a checkout of SA Lean. Requires Lean 4.24.0 on PATH or --lean.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import sys
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from smt_route import ambiguity

REF = "66b3ce5014edafb20cb26b87c681e7f31847249f"
SOURCE_DIGEST = "6b0840c4277c413db80c985271fa382f639f73dc8a22a2fa1d1031e996d1dd03"
MODULE = "VerinaBatch"
BUDGET = 7225


def save(file, obj):
    file.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def load_tasks(archive):
    tasks = {}
    with ZipFile(archive) as z:
        for entry in z.infolist():
            m = re.fullmatch(r"[^/]+/datasets/verina/verina_(advanced|basic)_(\d+)/task\.lean", entry.filename)
            if not m:
                continue
            key = m.group(1)[0].upper() + m.group(2)
            if key in tasks or entry.file_size > 200_000:
                raise ValueError("unexpected task entry")
            tasks[key] = z.read(entry)
    h = hashlib.sha256()
    for k, raw in sorted(tasks.items()):
        h.update(k.encode() + b"\0" + hashlib.sha256(raw).digest())
    if len(tasks) != 189 or h.hexdigest() != SOURCE_DIGEST:
        raise ValueError("Expected the 189 task files at " + REF)
    return {k: raw.decode("utf-8") for k, raw in sorted(tasks.items(), key=lambda v:(v[0][0],int(v[0][1:])))}


def extract(tasks):
    chunks, specs, excluded = {}, {}, {}
    for k, source in tasks.items():
        s, marker, _ = source.partition("-- !benchmark @start proof_aux")
        if not marker:
            raise ValueError("no proof boundary in " + k)
        if re.search(r"(?m)^(?:axiom|instance|unsafe|initialize|#|elab|macro|syntax)\b", s):
            excluded[k] = "custom instance or axiom"
            continue
        # One import context. Do not add substitute definitions for missing libraries.
        stripped = re.sub(r"(?m)^import [^\n]*", "", s)
        [post] = re.findall(r"(?m)^def (\w+_postcond)\b", stripped)
        specs[k] = k + "." + post
        chunks[k] = f"namespace {k}\n{stripped}\nend {k}\n"
    return chunks, specs, excluded


def checked_batch(lean, header, chunks, folder, name, env):
    """Drop whole failing tasks, then require a clean run. Keep exclusion evidence."""
    live = dict(chunks)
    skipped = {}
    for attempt in range(8):
        lines = [header]
        owners = {}
        pos = header.count("\n") + 1
        for k, s in live.items():
            assert s.endswith("\n")
            lines.append(s)
            owners.update(dict.fromkeys(range(pos, pos + s.count("\n")), k))
            pos += s.count("\n")
        src = "".join(lines)
        res = subprocess.run([lean, "--stdin"], input=src, env=env, cwd=ROOT, text=True,
                             encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
        log = folder / f"{name}-{attempt}.log"
        log.write_text(res.stdout, encoding="utf-8")
        if res.returncode == 0:
            (folder / f"{name}.lean").write_text(src, encoding="utf-8")
            return live, skipped, res.stdout
        failed = {}
        for lineno, msg in re.findall(r"^<stdin>:(\d+):\d+: error[^:]*:([^\n]*)", res.stdout, re.M):
            k = owners.get(int(lineno))
            if k is None:
                raise RuntimeError("unexpected shared failure in " + str(log))
            failed.setdefault(k, msg.strip()[:300])
        if not failed:
            raise RuntimeError("unclassified Lean failure, see " + str(log))
        for k, message in failed.items():
            skipped[k] = message
            del live[k]
        print(name, "excluded", len(failed), "remaining", len(live), flush=True)
    raise RuntimeError("could not prepare a clean sample")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.getenv("SA_LEAN", "lean"))
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(exist_ok=False, parents=True)
    lean = shutil.which(args.lean)
    if not lean:
        parser.error("pass --lean")
    lean = str(Path(lean).absolute())
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    chunks, specs, excluded = extract(load_tasks(args.archive))
    live, failed, _ = checked_batch(lean, "import Std\n", chunks, out, MODULE, env)
    save(out / "inventory.json", {"ref":REF, "excluded":excluded, "compile_errors":failed,
                                  "included":{k:specs[k] for k in live}})
    subprocess.run([sys.executable, "-m", "smt_route.audit", "--lean", lean,
                    "--file", str(out / (MODULE + ".lean")), "--out", str(out / "static"),
                    "--timeout", "300"], cwd=ROOT, env=env, check=True)
    audit = json.loads((out / "static/audit.json").read_text(encoding="utf-8"))
    assert {specs[k] for k in live} <= {r["declaration"] for r in audit["definitions"]}
    search(lean, out, live, specs, env)


def search(lean, out, live, specs, env):
    """Use the existing SA Lean output engine and protocol, amortizing Lean startup."""
    env = {**env, "LEAN_PATH": str(out / "static/build")}
    tags = {k: "VERINA_" + secrets.token_hex(12) + ":" for k in live}
    header = f"import {MODULE}\n" + ambiguity.ENGINE.read_text(encoding="utf-8") + "\n"
    queries = {k:f'#eval sa_ambiguity% {specs[k]} "result" {BUDGET} "{tags[k]}"\n' for k in live}
    clean, failed, log = checked_batch(lean, header, queries, out, "Search", env)
    rows = {}
    for k in clean:
        data = ambiguity._parse(log, tags[k], "result", BUDGET)
        status = "found" if data["witness"] else "unknown"
        rows[k] = {"decl":specs[k], "status":status, **data}
        if data["witness"]:
            print(k, specs[k], data["witness"], flush=True)
    save(out / "search.json", {"budget":BUDGET,"excluded":failed,"results":rows})
    print("Search",Counter(r["status"] for r in rows.values()),sum(r['tested'] for r in rows.values()))


if __name__ == "__main__":
    main()
