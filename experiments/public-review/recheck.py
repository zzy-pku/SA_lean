"""Replay the human review on the pinned sources. The main scanner is not modified.

This fast check does not substitute for the full discovery runs. It keeps only
reviewed problem declarations, their import context and the checked proofs.
"""
import argparse
from pathlib import Path
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "clever"))
sys.path.insert(0, str(HERE / "verina"))
from scan import IMPORTS, environment, extract
import scan_verina


def read(f):
    return f.read_text(encoding="utf-8-sig")


def body(f, module):
    expected = "import " + module + "\n"
    src = read(f)
    if not src.startswith(expected):
        raise ValueError("unexpected proof file " + f.name)
    return src[len(expected):]


def check(lean, out, env, name, src):
    source = out / (name + ".lean")
    source.write_text(src, encoding="utf8")
    run = subprocess.run([lean, str(source)], env=env, capture_output=True,
                         encoding="utf8", timeout=300)
    log = run.stdout + run.stderr
    dest = source.with_suffix(".log")
    dest.write_text(log, encoding="utf8")
    expected = re.findall(r"^#print axioms (\w+)", src, re.M)
    found = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: .*)", log, re.M)
    if (run.returncode or not expected or "sorry" in log or
            [n.split(".")[-1] for n in found] != expected):
        raise RuntimeError("check Lean diagnostics in " + str(dest))
    for group in re.findall(r"depends on axioms: \[([^]]*)\]", log):
        if set(map(str.strip, group.split(","))) - {"propext", "Quot.sound", "Classical.choice"}:
            raise RuntimeError("unrecognized axiom in " + str(dest))
    print(f"{name}: {len(found)} checked declarations", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--lean", default=os.environ.get("SA_LEAN", "lean"))
    p.add_argument("--clever", type=Path)
    p.add_argument("--verina", type=Path)
    p.add_argument("--mathlib", type=Path)
    args = p.parse_args()
    if not (args.clever or args.verina):
        p.error("pass --clever and/or --verina")
    if args.clever and not args.mathlib:
        p.error("CLEVER requires --mathlib")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    if args.verina:
        env = os.environ.copy()
        env.pop("LEAN_PATH", None)
        chunks, _, _ = scan_verina.extract(scan_verina.load_tasks(args.verina))
        code = "import Std\n" + "\n".join(chunks[k] for k in ["B11", "A74", "B34"])
        code += body(HERE / "verina/ReviewVerina.lean", "VerinaBatch")
        check(args.lean, out, env, "VerinaReview", code)
    if args.clever:
        root = HERE / "clever"
        chunks, meta = extract(args.clever)
        review = json.loads(read(root / "evidence.json"))["review"]
        pal = read(args.mathlib / "Mathlib/Data/List/Palindrome.lean")
        code = IMPORTS + "import Mathlib.Data.List.Induction\n\n"
        code += pal.split("import Mathlib.Data.List.Induction", 1)[1] + "\n"
        for item in review:
            decl = f"C{item['problem']}.problem_spec"
            if item["spec"]["sha256"] != meta[decl]["sha256"]:
                raise ValueError("source differs for " + decl)
            code += chunks[decl] + "\n\n"
        for filename, module in [("ManualReview", "CleverAll"), ("WillFly", "CleverRelations"),
                                 ("Automatic126", "CleverAll")]:
            code += body(root / (filename + ".lean"), module) + "\n"
        env = environment(args.mathlib)
        check(args.lean, out, env, "CleverReview", code)
        proposed = read(root / "Proposed.lean") + "\n" + body(root / "ReviewProposed.lean", "Proposed")
        check(args.lean, out, env, "ProposedReview", proposed)


if __name__ == "__main__":
    main()
