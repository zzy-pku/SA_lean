"""Optional independent validation of declaration-level findings.

The existing goal generator defines the equality and the input telescope.
These checks never turn a failed proof or a sample into a universal claim.
"""
from __future__ import annotations

import json
import secrets
import sys

from .goal_protocol import parse_extracted_goals, universe_declaration
from .lean_env import IDENT, ROOT, checked, run
from .testing import search_counterexample


def proof_text(module, goal, marker):
    name = goal["declaration"]
    if not IDENT.fullmatch(module) or not IDENT.fullmatch(name):
        raise ValueError("unsupported declaration name for proof generation")
    deps = [n for n in goal["unfold_dependencies"] if IDENT.fullmatch(n) and n != name][:12]
    lemmas = ", ".join([name, *deps])
    return f"""import Lean
import {module}
{universe_declaration(goal)}
set_option maxHeartbeats 400000 in
theorem saAuditChecked_{marker} : {goal['goal']} := by
  intros
  first
  | rfl
  | (simp [{name}] <;> omega)
  | (simp [{lemmas}] <;> omega)

run_meta do
  let ax ← Lean.collectAxioms ``saAuditChecked_{marker}
  IO.println ("SA_AXIOMS_{marker}:" ++ (Lean.toJson (ax.map Lean.Name.toString)).compress)
"""


def check_one(args, goal, env, work, i):
    marker = secrets.token_hex(12)
    source = work / f"proof-{i:03d}.lean"
    source.write_text(proof_text(args.module, goal, marker), encoding="utf-8")
    result = {"status": "unknown", "source": source.name, "goal": goal["goal"],
              "kind": goal["kind"], "parameter_index": goal["parameter_index"], "comparison": goal["comparison"]}
    try:
        p = run([args.lean, str(source)], cwd=args.project, env=env, timeout=args.timeout)
        text = p.stdout + p.stderr
    except RuntimeError as exc:
        text = str(exc)
        p = None
    source.with_suffix(".log").write_text(text, encoding="utf-8")
    if p is not None and p.returncode == 0:
        prefix = f"SA_AXIOMS_{marker}:"
        lines = [line[len(prefix):] for line in p.stdout.splitlines() if line.startswith(prefix)]
        if len(lines) != 1:
            raise ValueError("missing or duplicate axiom audit")
        axioms = json.loads(lines[0])
        if not isinstance(axioms, list) or not all(isinstance(a, str) for a in axioms):
            raise ValueError("malformed axiom list")
        result["axioms"] = axioms
        if set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}:
            return {**result, "status": "valid", "result_source": "lean_kernel"}
        result["reason"] = "证明依赖额外公理，未采纳"
    test = search_counterexample(args.lean, args.project, args.module, goal, env, work, i,
                                 args.test_budget, args.timeout)
    result["testing"] = test
    if test["status"] == "counterexample_found":
        result.update(status="falsified", result_source="concrete_testing")
    return result


def native(args, name, env, work, wanted):
    target = args.out / "build/smt_route/Goals.olean"
    if not target.exists():
        checked([args.lean, "-o", str(target), str(ROOT / "Goals.lean")], ROOT.parent, env,
                args.out / "Goals-build.log", args.timeout)
    src = work / "extract.lean"
    nonce = secrets.token_hex(16)
    src.write_text(f'import smt_route.Goals\nimport {args.module}\n#semantic_goals_v2 "{nonce}" {name}\n',
                   encoding="utf-8")
    raw = checked([args.lean, str(src)], args.project, env, work / "extract.log", args.timeout)
    goals = parse_extracted_goals(raw, nonce, name)
    results = []
    for i, goal in enumerate(goals):
        goal["parameter_count"] = sum(g["kind"] == "independent" for g in goals)
        if wanted is None or (goal["kind"], goal["parameter_index"]) in wanted:
            result = check_one(args, goal, env, work, i)
            pos = goal["parameter_index"]
            result["data_parameter"] = pos is not None and goal["binders"][pos]["role"] == "data"
            results.append(result)
    return results


def legacy(args, name, env, work):
    cmd = [sys.executable, "-m", "smt_route.analyze", "--project", str(args.project), "--lean", args.lean,
           "--module", args.module, "--decl", name, "--out", str(work), "--timeout", str(args.timeout),
           "--test-budget", str(args.test_budget), "--blaster-path", str(args.blaster_path.resolve())]
    if args.z3:
        cmd.extend(["--z3", str(args.z3.resolve())])
    # The legacy CLI has its own per-query deadlines, including finite/testing fallbacks.
    proc = run(cmd, cwd=ROOT.parent, env=env, timeout=None)
    (work / "backend.log").write_text(proc.stdout + proc.stderr, encoding="utf-8")
    if proc.returncode not in (0, 2) or not (work / "results.json").exists():
        raise RuntimeError(f"global analysis failed, see {work.name}/backend.log")
    return json.loads((work / "results.json").read_text(encoding="utf-8"))


def verify(args, row, env, index):
    name = row["declaration"]
    if not IDENT.fullmatch(name):
        raise ValueError("unsupported declaration spelling for verification")
    work = args.out / f"verify-{index:04d}"
    work.mkdir()
    findings = row["influence"]["findings"]
    existing = {(f["kind"], f.get("parameter_index")): f for f in findings}
    results = (legacy(args, name, env, work) if args.blaster_path else
               native(args, name, env, work, None if args.decl else set(existing)))
    row["verification"] = {"directory": work.name, "results": results}
    conflicts = []
    for r in results:
        key = (r["kind"], r["parameter_index"])
        f = existing.get(key)
        if f is None:
            # Allow kernel-proved global facts beyond the scalar domain, while
            # keeping solver-only positives and unreferenced binders separate.
            params = row["parameters"]
            pos = key[1]
            if (r.get("result_source") == "lean_kernel" and r.get("status") == "valid"
                    and r["comparison"] == "ordinary" and any(p["used"] for p in params)
                    and (pos is None or (params[pos]["used"] and r["data_parameter"]))):
                extra = {"kind": key[0], "expression": r["goal"], "status": "kernel",
                         "reason": "在原声明的完整输入域上，Lean 已核验此目标。", "path": "body",
                         "evidence": [f"证明文件 {work.name}/{r['source']}"], "engine_status": "native"}
                if pos is not None:
                    extra.update(parameter_index=pos, parameter=params[pos]["name"])
                findings.append(extra)
            continue
        if r["status"] == "valid" and r["comparison"] == "ordinary":
            f["status"] = "kernel" if r.get("result_source") == "lean_kernel" else "solver"
            f["evidence"].append("复核目标 " + r["goal"])
            if r.get("source"):
                f["evidence"].append(f"证明文件 {work.name}/{r['source']}")
        elif r["status"] == "falsified" and r["comparison"] == "ordinary":
            f["status"] = "conflict"
            conflicts.append(str(key))
    if conflicts:
        raise ValueError("静态结果与复核冲突，请查看证据 " + ", ".join(conflicts))
    if any(r["status"] in {"error", "not_run"} for r in results):
        raise RuntimeError("部分后端查询失败，请查看复核目录")
