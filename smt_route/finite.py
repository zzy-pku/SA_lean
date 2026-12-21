"""Exact finite-domain SMT lowering for closed integer subtypes and Bool."""
from itertools import product
import json
from pathlib import Path
import secrets


def parameters(goal):
    # Goals also quantify a second tuple (constant) or one alternative (independent).
    bs = goal["binders"]
    if goal["kind"] == "constant":
        return bs[:len(bs) // 2]
    if goal["kind"] == "independent":
        return bs[:-1]
    return bs


def eligible(goal):
    bs = parameters(goal)
    shapes = [b["type_shape"] for b in bs]
    return (goal["definition_safe"] and not goal["universe_parameters"]
            and goal["comparison"] == "ordinary" and 1 <= len(bs) <= 10
            and all(b["binder_info"] != "instance" for b in bs)
            and {"kind": "subtype"} in shapes
            and all(s in ({"kind": "subtype"}, {"kind": "base", "name": "Bool"}) for s in shapes))


def validate(table, goal):
    bs = parameters(goal)
    if (not isinstance(table, dict) or table.get("declaration") != goal["declaration"]
            or not isinstance(table.get("domains"), list) or len(table["domains"]) != len(bs)):
        raise ValueError("finite table does not match declaration")
    axes = []
    count = 1
    for d, b in zip(table["domains"], bs):
        if b["type_shape"] == {"kind": "base", "name": "Bool"} and d == {"kind": "bool"}:
            lo, hi = 0, 1
        elif (b["type_shape"] == {"kind": "subtype"} and isinstance(d, dict)
              and d.get("kind") == "int_interval" and type(d.get("lo")) is type(d.get("hi")) is int):
            lo, hi = d["lo"], d["hi"]
        else:
            raise ValueError("invalid finite domain")
        count *= hi - lo + 1
        if not 1 <= count <= 1024:
            raise ValueError("empty or excessive finite domain")
        axes.append(range(lo, hi + 1))
    values, kind = table.get("outputs"), table.get("output_kind")
    if (kind not in ("prop", "bool", "int", "nat", "interval")
            or (kind == "prop") != goal["is_predicate"]
            or not isinstance(values, list) or len(values) != count
            or any(type(v) is not int or (kind in ("prop", "bool") and v not in (0, 1))
                   or (kind == "nat" and v < 0) for v in values)):
        raise ValueError("invalid or incomplete finite table")
    return axes


def numeral(n):
    return str(n) if n >= 0 else f"(- {-n})"


def query(axes, values, goal):
    # The last argument varies fastest, as in Finite.lean. Each branch is
    # exact on its interval. All uses of f below constrain every argument.
    def tree(i, vs):
        if len(vs) == 1 or min(vs) == max(vs):
            return numeral(vs[0])
        axis = axes[i]
        stride = len(vs) // len(axis)

        def split(lo, hi):
            if hi - lo == 1:
                return tree(i + 1, vs[lo * stride:hi * stride])
            mid = (lo + hi) // 2
            l, r = split(lo, mid), split(mid, hi)
            return l if l == r else f"(ite (< x{i} {numeral(axis[mid])}) {l} {r})"

        return split(0, len(axis))

    args = " ".join(f"(x{i} Int)" for i in range(len(axes)))
    lines = ["(set-logic QF_LIA)", f"(define-fun f ({args}) Int {tree(0, values)})"]
    kind = goal["kind"]
    left, right = [], []
    for i, axis in enumerate(axes):
        a = f"a{i}"
        same = kind != "constant" and goal["parameter_index"] != i
        left.append(a)
        right.append(a if same else f"b{i}")
        for x in ([a] if same else [a, right[-1]]):
            lines += [f"(declare-const {x} Int)",
                      f"(assert (<= {numeral(axis[0])} {x} {numeral(axis[-1])}))"]
    call = f"(f {' '.join(left)})"
    if kind in ("always_true", "always_false"):
        neg = f"(= {call} {0 if kind == 'always_true' else 1})"
    elif kind in ("constant", "independent"):
        neg = f"(distinct {call} (f {' '.join(right)}))"
    else:
        raise ValueError("unsupported finite goal")
    return "\n".join([*lines, f"(assert {neg})", "(check-sat)", ""])


def witness(axes, table, goal):
    """Cross-check the SMT verdict and give a deterministic concrete witness."""
    seen = {}
    kind, i = goal["kind"], goal["parameter_index"]
    for xs, y in zip(product(*axes), table["outputs"]):
        row = {"inputs": [bool(x) if d["kind"] == "bool" else x for x, d in zip(xs, table["domains"])],
               "output": bool(y) if table["output_kind"] in ("prop", "bool") else y}
        if kind in ("always_true", "always_false"):
            if y != int(kind == "always_true"):
                return [row]
        else:
            key = () if kind == "constant" else xs[:i] + xs[i+1:]
            prev = seen.setdefault(key, row)
            if prev["output"] != row["output"]:
                return [prev, row]
    return None


def read_table(run, lean, module, declaration, out, options):
    nonce = secrets.token_hex(16)
    src = out / "finite-table.lean"
    code = Path(__file__).with_name("Finite.lean").read_text(encoding="utf-8")
    code = code.replace("import Lean\n", f"import Lean\nimport {module}\n", 1)
    src.write_text(code + f'\nset_option maxHeartbeats 5000000\n#sa_table "{nonce}" {declaration}\n',
                   encoding="utf-8")
    proc = run([lean, str(src)], **options)
    (out / "finite-table.log").write_text(proc.stdout + proc.stderr, encoding="utf-8")
    prefix = f"SA_TABLE_{nonce}:"
    data = [line[len(prefix):] for line in proc.stdout.splitlines() if line.startswith(prefix)]
    if proc.returncode or len(data) != 1:
        raise ValueError("no complete, reducible finite domain; see finite-table.log")
    return json.loads(data[0])


def solve(run, lean, z3, module, declaration, out, goal, index, cache, **options):
    # A single analysis process handles one declaration. Cache failures too.
    if not cache:
        try:
            cache["table"] = read_table(run, lean, module, declaration, out, options)
        except (RuntimeError, ValueError, OSError) as exc:
            cache["failure"] = str(exc)
    if "failure" in cache:
        return {"status": "unsupported", "reason": cache["failure"]}
    table = cache["table"]
    axes = validate(table, goal)
    path = out / "finite-table.json"
    if not path.exists():
        path.write_text(json.dumps(table, ensure_ascii=False) + "\n", encoding="utf-8")
    smt = out / f"finite-{index:03d}.smt2"
    log = smt.with_suffix(".log")
    smt.write_text(query(axes, table["outputs"], goal), encoding="utf-8")
    proc = run([str(z3), "-smt2", str(smt)], **options)
    log.write_text(proc.stdout + proc.stderr, encoding="utf-8")
    evidence = {"rows": len(table["outputs"]), "table": path.name, "query": smt.name, "log": log.name}
    answer = proc.stdout.strip()
    if proc.returncode or proc.stderr.strip() or answer not in ("sat", "unsat"):
        return dict(evidence, status="unknown", reason="no conclusive finite SMT result")
    example = witness(axes, table, goal)
    if (answer == "sat") != bool(example):
        return dict(evidence, status="error", reason="finite SMT and table disagree")
    if example:
        return dict(evidence, status="falsified", reason="finite SMT counterexample", witness=example)
    return dict(evidence, status="valid", reason="negated goal unsatisfiable on the complete finite domain")
