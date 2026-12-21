"""Re-run the order-preservation and deduplication controls using the public audit CLI.

The original VERINA repository was not built. This extracts only the definitions,
excluding the subsequent proof stubs. Every selected source is pinned independently
so a snapshot with an altered task cannot silently replace a benchmark.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import secrets
import shutil
import subprocess
import sys
from zipfile import BadZipFile, ZipFile


ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = Path("verina.zip")
COMMIT = "66b3ce5014edafb20cb26b87c681e7f31847249f"
CASES = {
    "34": ("V34.findEvenNumbers_postcond", "1e52d35a3833d046a4d518f7fcded95e3731f90dd31c0de5a6452d1c5c7c2c5d"),
    "89": ("V89.SetToSeq_postcond", "2e5f8c5d60115339ea91c23bba64bde938559c8ed176e419d4f6f5e33afa9f29"),
}


def extract(archive: Path) -> str:
    parts = ["import Std"]
    with ZipFile(archive) as z:
        if z.comment and z.comment != COMMIT.encode("ascii"):
            raise ValueError("unexpected VERINA archive revision")
        for n, (_, sha) in CASES.items():
            suffix = f"/datasets/verina/verina_basic_{n}/task.lean"
            entries = [item for item in z.infolist() if item.filename.endswith(suffix)]
            if len(entries) != 1 or entries[0].file_size > 100_000:
                raise ValueError(f"missing, duplicate or oversized task {n}")
            raw = z.read(entries[0])
            if hashlib.sha256(raw).hexdigest() != sha:
                raise ValueError(f"task {n} differs from revision {COMMIT}")
            declarations, stop, _ = raw.decode("utf-8").partition("-- !benchmark @start proof_aux")
            if not stop:
                raise ValueError(f"missing proof boundary in task {n}")
            parts.append(f"namespace V{n}\n{declarations.strip()}\nend V{n}")
    return "\n\n".join(parts) + "\n"


def verify(report: Path):
    definitions = json.loads(report.read_text(encoding="utf-8"))["definitions"]
    rows = {row["declaration"]: row["ambiguity"] for row in definitions}
    for n, (decl, _) in CASES.items():
        row = rows[decl]
        stats = row["stats"]
        print(f"V{n}: {row['status']}, tested {stats.get('tested')} of {stats.get('possible')}")
        if n == "34":
            wit = row.get("witness", {})
            if (row["status"] != "found" or wit["inputs"][0]["value"] != [0, 0, 2]
                    or wit["outputs"] != [[0, 0, 2], [0, 2, 0]]):
                raise ValueError("V34 did not reproduce the expected order witness")
            print(json.dumps(wit, ensure_ascii=False))
        elif (row["status"] != "unknown" or row["findings"]
              or stats.get("tested") != 7225 or stats.get("possible") != 7225):
            raise ValueError("V89 bounded control did not complete as expected")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, default=ARCHIVE, help=f"VERINA zip at {COMMIT}")
    p.add_argument("--out", type=Path, help="fresh output directory, defaults to sa-output/verina-<id>")
    p.add_argument("--lean", default=os.environ.get("SA_LEAN", "lean"))
    p.add_argument("--extract-only", action="store_true", help="validate archive and prepare the module only")
    args = p.parse_args()
    out = (args.out or ROOT / "sa-output" / ("verina-" + secrets.token_hex(5))).resolve()
    code = extract(args.archive)
    out.mkdir(parents=True, exist_ok=False)
    source = out / "VerinaCases.lean"
    source.write_text(code, encoding="utf-8")
    print(f"Extracted {source} at {COMMIT}", flush=True)
    if args.extract_only:
        return 0
    exe = shutil.which(args.lean)
    command = [sys.executable, "-m", "smt_route.audit", "--file", str(source),
               "--lean", str(Path(exe).absolute()) if exe else args.lean,
               "--budget", "7225", "--out", str(out / "audit")]
    for decl, _ in CASES.values():
        command += ["--decl", decl, "--output-param", f"{decl}:result"]
    result = subprocess.run(command, cwd=ROOT)
    if result.returncode:
        return result.returncode
    verify(out / "audit" / "audit.json")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, BadZipFile, KeyError, IndexError) as exc:
        print(f"Failed VERINA replay: {exc}", file=sys.stderr)
        sys.exit(1)
