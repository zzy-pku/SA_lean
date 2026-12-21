"""Analyze the ∨ subset of CLEVER, or export its compilable definitions for auditing."""
import argparse
import hashlib
import os
import re
import subprocess
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile, is_zipfile

HERE = Path(__file__).resolve().parent
ARCHIVE = Path("clever.zip")
SHA256 = "e2106d6c03e6a3564ef2609392904c1573e900cc19f9ce5df266425213c878af"
# Hosting services can change the archive prefix or compression. Pin all
# consumed source files independently of the archive's container bytes.
SOURCES = "0817e3bb6eb42ea529ba2d77978ddb041663ec3e2101334783c70a533ecfc632"


def same_sources(z):
    paths = sorted((x.split("/", 1)[1], x) for x in z.namelist()
                   if x.endswith("/Imports/AllImports.lean") or
                   ("/lean4/human_eval/problem_" in x and x.endswith(".lean")))
    if len(paths) != 162 or sum(z.getinfo(x).file_size for _, x in paths) > 16_000_000:
        return False
    digest = hashlib.sha256()
    for relative, name in paths:
        digest.update(relative.encode() + b"\0" + hashlib.sha256(z.read(name)).digest())
    return digest.hexdigest() == SOURCES


def samples(z):
    for path in z.namelist():
        match = re.search(r"/lean4/human_eval/problem_(\d+)\.lean$", path)
        if not match:
            continue
        text = z.read(path).decode("utf-8")
        spec = text.split("-- start_def problem_spec\n", 1)[1].split("-- end_def problem_spec", 1)[0]
        if "∨" in re.sub(r"--.*", "", spec):
            yield int(match[1]), spec.strip()


def helpers(z):
    [filename] = [x for x in z.namelist() if x.endswith("/src/lean4/Imports/AllImports.lean")]
    lib = z.read(filename).decode("utf-8")
    for name in ("balanced_paren_non_computable", "is_subsequence", "digit_sum"):
        start = lib.index("def " + name)
        yield lib[start:lib.index("\n--", start)].strip()


def check(lean, specs, mathlib, helper_src, export):
    # Batch definitions, identify failed elaborations, then rerun a clean batch.
    # Never count a declaration from a failed Lean run as a finding.
    if export is None:
        src = (HERE / "ClausePilot.lean").read_text(encoding="utf-8").split("-- Local test fixture.")[0]
    else:
        src = "import Lean\n-- CLEVER 8348039a7ff7730a126d761e71d0439735eeb3e2, human_eval\n"
    env = os.environ.copy()
    if mathlib:
        lake = mathlib.resolve() / ".lake"
        roots = [mathlib.resolve(), *sorted((lake / "packages").glob("*/"))]
        env["LEAN_PATH"] = os.pathsep.join(str(root / ".lake/build/lib/lean") for root in roots)
        src = "import Mathlib.Data.Nat.Prime.Basic\nimport Mathlib.Data.List.Sort\n" + src
    else:
        src += 'local notation "ℕ" => Nat\n'
    src += helper_src + "\n"
    owners = {}
    for number, spec in sorted(specs.items()):
        chunk = f"namespace C{number}\n{spec}\nend C{number}\n"
        line = src.count("\n") + 1
        owners.update(dict.fromkeys(range(line, line + chunk.count("\n")), number))
        src += chunk
    if export is None:
        for number in sorted(specs):
            src += f"run_meta do discard <| RedundantOr.scan ``C{number}.problem_spec\n"
    proc = subprocess.run([lean, "--stdin"], input=src, env=env, text=True, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
    if not proc.returncode:
        if export is not None:
            export.mkdir(parents=True, exist_ok=False)
            target = export / "CleverAudit.lean"
            target.write_text(src, encoding="utf-8")
            print(f"Exported {len(specs)} specifications to {target}")
            return
        results = {int(n): int(h) for n, h in re.findall(r"^C(\d+)\.problem_spec: (\d+) redundant", proc.stdout, re.M)}
        if results.keys() != specs.keys():
            raise RuntimeError(proc.stdout)
        print(proc.stdout)
        print("Analyzed:", len(results), "Findings:", {n: h for n, h in results.items() if h})
        return
    bad = {}
    for pos, msg in re.findall(r"^<stdin>:(\d+):\d+: error[^:]*:(.*)", proc.stdout, re.M):
        if int(pos) in owners:
            bad.setdefault(owners[int(pos)], msg.strip())
    if not bad or len(bad) == len(specs):
        raise RuntimeError(proc.stdout)
    for n, msg in sorted(bad.items()):
        print(f"Skipped C{n} (elaboration): {msg}")
    check(lean, {n: spec for n, spec in specs.items() if n not in bad}, mathlib, helper_src, export)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", nargs="?", default="lean")
    parser.add_argument("--mathlib", type=Path, help="Path to a built Mathlib 4.24.0")
    parser.add_argument("--archive", type=Path, default=ARCHIVE,
                        help="Pinned CLEVER ZIP archive (revision 8348039a, SHA-256 checked)")
    parser.add_argument("--export", type=Path, metavar="DIR",
                        help="Write compilable definitions to a new DIR/CleverAudit.lean without running the pilot")
    args = parser.parse_args()
    if args.export is not None and args.export.exists():
        parser.error("--export requires a new directory")
    if not args.archive.is_file():
        parser.error("supply the CLEVER ZIP with --archive (default: clever.zip)")
    data = args.archive.read_bytes()
    if not is_zipfile(BytesIO(data)):
        parser.error("Expected the pinned CLEVER archive at revision 8348039a")
    with ZipFile(BytesIO(data)) as archive:
        if hashlib.sha256(data).hexdigest() != SHA256 and not same_sources(archive):
            parser.error("Expected the pinned CLEVER archive at revision 8348039a")
        selected = dict(samples(archive))
        helper_src = "\n\n".join(helpers(archive))
    print("Selected:", len(selected))
    check(args.lean, selected, args.mathlib, helper_src, args.export)
