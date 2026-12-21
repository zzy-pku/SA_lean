"""Bounded concrete counterexample search; this is not symbolic execution."""
from __future__ import annotations

from collections import deque
from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations, islice
from pathlib import Path
import json
import re
import secrets
import subprocess


NAT_SAMPLES = (0, 1, 2, 3)
VALUES = {
    "Nat": [f"({n} : Nat)" for n in NAT_SAMPLES],
    "Int": ["(0 : Int)", "(1 : Int)", "(-1 : Int)", "(2 : Int)", "(-2 : Int)"],
    "Bool": ["false", "true"],
    "Nat → Nat": ["(fun _ : Nat => (0 : Nat))", "(fun _ : Nat => (1 : Nat))",
                  "(fun x : Nat => x)", "(fun x : Nat => x + 1)",
                  "(fun x : Nat => if x == 0 then 1 else 0)",
                  "(fun x : Nat => if x == 1 then 1 else 0)"],
    "Int → Int": ["(fun _ : Int => (0 : Int))", "(fun _ : Int => (1 : Int))",
                  "(fun x : Int => x)", "(fun x : Int => -x)",
                  "(fun x : Int => if x == 0 then 1 else 0)"],
    "Nat → Bool": ["(fun _ : Nat => false)", "(fun _ : Nat => true)",
                   "(fun x : Nat => x == 0)", "(fun x : Nat => x % 2 == 0)"],
    "Int → Bool": ["(fun _ : Int => false)", "(fun _ : Int => true)",
                   "(fun x : Int => x == 0)", "(fun x : Int => decide (x < 0))"],
    "Nat → Prop": ["(fun _ : Nat => True)", "(fun _ : Nat => False)",
                   "(fun x : Nat => x = 0)", "(fun x : Nat => x = 1)"],
    "Int → Prop": ["(fun _ : Int => True)", "(fun _ : Int => False)",
                   "(fun x : Int => x = 0)", "(fun x : Int => x < 0)"],
    "Bool → Bool": ["(fun _ : Bool => false)", "(fun _ : Bool => true)",
                    "(fun x : Bool => x)", "(fun x : Bool => !x)"],
    "Bool → Nat": ["(fun _ : Bool => (0 : Nat))", "(fun _ : Bool => (1 : Nat))",
                   "(fun x : Bool => if x then 1 else 0)"],
    "(Nat → Nat) → Nat": ["(fun _ : Nat → Nat => (0 : Nat))",
                          "(fun _ : Nat → Nat => (1 : Nat))",
                          "(fun f : Nat → Nat => f 0)", "(fun f : Nat → Nat => f 1)"],
}
IDENT = re.compile(r"^[^\W\d]\w*(?:\.[^\W\d]\w*)*$", re.UNICODE)


class Unsupported(ValueError):
    pass


def _parse_type(text: str):
    text = text.strip()
    while text.startswith("(") and text.endswith(")"):
        depth = 0
        encloses_all = True
        for i, char in enumerate(text):
            depth += (char == "(") - (char == ")")
            if depth == 0 and i < len(text) - 1:
                encloses_all = False
                break
        if not encloses_all:
            break
        text = text[1:-1].strip()
    depth = 0
    for i, char in enumerate(text):
        depth += (char == "(") - (char == ")")
        if depth < 0:
            raise Unsupported(f"malformed type {text}")
        if char == "→" and depth == 0:
            return ("arrow", _parse_type(text[:i]), _parse_type(text[i + 1:]))
    if depth != 0 or text not in {"Nat", "Int", "Bool", "Prop"}:
        raise Unsupported(f"no concrete generator for {text}")
    return ("base", text)


def _shape_type(shape, depth=0):
    if depth > 3 or not isinstance(shape, dict):
        raise Unsupported("unsupported or deeply nested type shape")
    kind = shape.get("kind")
    if kind == "fin" and set(shape) == {"kind", "bound"}:
        bound = shape["bound"]
        if type(bound) is not int or not 1 <= bound <= 2**64:
            raise Unsupported("empty or unsupported Fin bound")
        return ("fin", bound)
    if kind == "base" and set(shape) == {"kind", "name"} and shape["name"] in {"Nat", "Int", "Bool", "Prop"}:
        return ("base", shape["name"])
    if kind == "enum" and set(shape) == {"kind", "name", "constructors"}:
        name, constructors = shape["name"], shape["constructors"]
        if (not isinstance(name, str) or not IDENT.fullmatch(name) or not isinstance(constructors, list)
                or not constructors or not all(isinstance(c, str) and IDENT.fullmatch(c) and c.startswith(name + ".") for c in constructors)
                or len(set(constructors)) != len(constructors)):
            raise Unsupported("unsupported or empty enumeration")
        return ("enum", name, tuple(constructors[:8]))
    if kind == "inductive" and set(shape) in ({"kind", "name", "constructors"}, {"kind", "name", "constructors", "recursive"}):
        name, constructors = shape["name"], shape["constructors"]
        recursive = shape.get("recursive", False)
        if type(recursive) is not bool:
            raise Unsupported("invalid recursive metadata")
        if not isinstance(name, str) or not IDENT.fullmatch(name) or not isinstance(constructors, list):
            raise Unsupported("unsupported inductive metadata")
        usable = []
        seen = set()
        for constructor in constructors[:8]:
            if (not isinstance(constructor, dict) or set(constructor) != {"name", "usable", "fields"}
                    or type(constructor["usable"]) is not bool or not isinstance(constructor["fields"], list)):
                raise Unsupported("malformed constructor metadata")
            cname = constructor["name"]
            if not isinstance(cname, str) or not IDENT.fullmatch(cname) or not cname.startswith(name + ".") or cname in seen:
                raise Unsupported("invalid constructor name")
            seen.add(cname)
            if not constructor["usable"] or len(constructor["fields"]) > 4:
                continue
            try:
                fields = tuple(("recursive_ref", name) if recursive and isinstance(field, dict)
                               and field == {"kind": "recursive_ref", "name": name}
                               else _shape_type(field, depth + 1) for field in constructor["fields"])
            except Unsupported:
                continue
            usable.append((cname, fields))
        if not usable:
            raise Unsupported("no supported constructors for inductive type")
        return ("inductive", name, tuple(usable))
    if kind in {"list", "option"} and set(shape) == {"kind", "element"}:
        return (kind, _shape_type(shape["element"], depth + 1))
    if kind in {"arrow", "product"}:
        fields = ("domain", "codomain") if kind == "arrow" else ("first", "second")
        if set(shape) == {"kind", *fields}:
            return (kind, *(_shape_type(shape[field], depth + 1) for field in fields))
    raise Unsupported(f"no concrete generator for type shape {kind}")


def _type_text(ty) -> str:
    if ty[0] == "fin":
        return f"(Fin {ty[1]})"
    if ty[0] in {"base", "enum", "inductive"}:
        return ty[1]
    if ty[0] in {"list", "option"}:
        return f"({'List' if ty[0] == 'list' else 'Option'} {_type_text(ty[1])})"
    op = "→" if ty[0] == "arrow" else "×"
    return f"({_type_text(ty[1])} {op} {_type_text(ty[2])})"


def _type_depth(ty) -> int:
    if ty[0] in {"base", "enum", "recursive_ref", "fin"}:
        return 0
    if ty[0] == "inductive":
        return 1 + max((_type_depth(field) for _, fields in ty[2] for field in fields), default=-1)
    if ty[0] in {"list", "option"}:
        return 1 + _type_depth(ty[1])
    return 1 + max(_type_depth(ty[1]), _type_depth(ty[2]))


def _type_values(ty, depth: int = 0) -> list[str]:
    if depth > 3:
        raise Unsupported("function nesting depth exceeds generator limit")
    if ty[0] == "base":
        return ["True", "False"] if ty[1] == "Prop" else VALUES[ty[1]]
    if ty[0] == "fin":
        bound = ty[1]
        samples = sorted({i for i in (0, 1, 2, bound - 1) if i < bound})
        return [f"(⟨{i}, by decide⟩ : Fin {bound})" for i in samples]
    if ty[0] == "enum":
        return [f"({constructor} : {ty[1]})" for constructor in ty[2]]
    if ty[0] == "inductive":
        @lru_cache(maxsize=3)
        def build(remaining: int) -> list[tuple[str, int]]:
            groups = []
            for constructor, fields in ty[2]:
                if remaining == 0 and any(field[0] == "recursive_ref" for field in fields):
                    continue
                try:
                    domains = []
                    for field in fields:
                        if field[0] == "recursive_ref":
                            candidates = build(remaining - 1)
                            if not candidates:
                                domains.append([])
                                continue
                            shallowest = min(candidates, key=lambda item: item[1])
                            deepest = max(candidates, key=lambda item: item[1])
                            domains.append([shallowest] if deepest == shallowest else [shallowest, deepest])
                        else:
                            domains.append([(value, 0) for value in _type_values(field, depth + 1)[:2]])
                except Unsupported:
                    continue
                if any(not domain for domain in domains):
                    continue
                is_recursive = any(field[0] == "recursive_ref" for field in fields)
                groups.append([(f"({constructor}{''.join(' ' + value for value, _ in values)} : {ty[1]})",
                                1 + max((level for _, level in values), default=0) if is_recursive else 0)
                               for values in _balanced_product(domains, 4)])
            return [group[i] for i in range(4) for group in groups if i < len(group)][:16]
        values = [value for value, _ in build(2)]
        if not values:
            raise Unsupported("no values generated for inductive type")
        return values
    if ty[0] in {"list", "option"}:
        if ty[1] == ("base", "Prop"):
            raise Unsupported("container of propositions is not supported")
        elements = _type_values(ty[1], depth + 1)[:2]
        type_text = _type_text(ty)
        if ty[0] == "option":
            return [f"(none : {type_text})"] + [f"(some {x} : {type_text})" for x in elements]
        return [f"([] : {type_text})"] + [f"([{x}] : {type_text})" for x in elements] + [f"([{', '.join(elements)}] : {type_text})"]
    if ty[0] == "product":
        left = _type_values(ty[1], depth + 1)[:2]
        right = _type_values(ty[2], depth + 1)[:2]
        return [f"(({a}, {b}) : {_type_text(ty)})" for a, b in _balanced_product([left, right], 4)]
    arg, result = ty[1], ty[2]
    result_values = _type_values(result, depth + 1)
    arg_text = _type_text(arg)
    values = [f"(fun _ : {arg_text} => {value})" for value in result_values[:2]]
    if arg == result:
        values.append(f"(fun x : {arg_text} => x)")
    if (arg[0] == "fin" or arg[0] == "base" and arg[1] in {"Nat", "Int", "Bool"}) and len(result_values) >= 2:
        for sample in _type_values(arg, depth + 1)[:2]:
            values.append(f"(fun x : {arg_text} => if x == {sample} then {result_values[1]} else {result_values[0]})")
    if arg[0] == "arrow" and arg[1][0] in {"base", "fin"} and arg[1][1] != "Prop" and arg[2] == result:
        for sample in _type_values(arg[1], depth + 1)[:2]:
            values.append(f"(fun f : {arg_text} => f {sample})")
    return values


def values_for_type(text: str) -> list[str]:
    text = text.replace(" -> ", " → ")
    if text in VALUES:
        return VALUES[text]
    ty = _parse_type(text)
    if ty == ("base", "Prop"):
        raise Unsupported("proposition-valued input requires a dedicated generator")
    if _type_depth(ty) > 3:
        raise Unsupported("function nesting depth exceeds generator limit")
    return _type_values(ty)


def _domains(binders: list[dict]) -> list[list[str]]:
    result = []
    for binder in binders:
        implicit_nat = (binder.get("binder_info") in ("implicit", "strict_implicit")
                        and binder.get("type_shape") == {"kind": "base", "name": "Nat"})
        if binder.get("binder_info") != "explicit" and not implicit_nat:
            raise Unsupported("implicit, instance or missing binder metadata")
        if "type_shape" not in binder:
            result.append(values_for_type(binder["type"]))
            continue
        ty = _shape_type(binder["type_shape"])
        if ty == ("base", "Prop"):
            raise Unsupported("proposition-valued input requires a dedicated generator")
        curated = next((values for name, values in VALUES.items() if "→" in name and _parse_type(name) == ty), None)
        result.append(curated if curated is not None else _type_values(ty))
    return result


def _balanced_product(domains: list[list], limit: int):
    """Enumerate small tuples fairly without materializing the full product."""
    if any(not domain for domain in domains):
        return
    start = (0,) * len(domains)
    pending = [(0, start)]
    seen = {start}
    produced = 0
    while pending and produced < limit:
        _, indices = heappop(pending)
        yield tuple(domains[i][value] for i, value in enumerate(indices))
        produced += 1
        for i, value in enumerate(indices):
            if value + 1 < len(domains[i]):
                next_indices = indices[:i] + (value + 1,) + indices[i + 1:]
                if next_indices not in seen:
                    seen.add(next_indices)
                    heappush(pending, (sum(next_indices), next_indices))


def _domain_groups(binders: list[dict], selected: int | None, limit: int):
    """Fix the Nat indices first, then construct only well-typed Fin inputs."""
    bounds = {}
    minima = {}
    for i, binder in enumerate(binders):
        shape = binder.get("type_shape")
        if not isinstance(shape, dict) or shape.get("kind") != "fin_from_nat":
            continue
        source, offset = shape.get("parameter_index"), shape.get("offset")
        if (set(shape) != {"kind", "parameter_index", "offset"} or
                type(source) is not int or not 0 <= source < i or source == selected or
                binders[source].get("type_shape") != {"kind": "base", "name": "Nat"} or
                type(offset) is not int or not 0 <= offset <= 8):
            raise Unsupported("invalid or varying Fin bound")
        bounds[i] = (source, offset)
        # Exclude empty types and require a distinct pair for a varied index.
        minima[source] = max(minima.get(source, 0), (2 if selected == i else 1) - offset)
    if not bounds:
        yield _domains(binders)
        return
    choices = [[n for n in NAT_SAMPLES if n >= minimum] for minimum in minima.values()]
    for assignment in _balanced_product(choices, limit):
        fixed = dict(zip(minima, assignment))
        concrete = binders.copy()
        for i, (source, offset) in bounds.items():
            concrete[i] = {**binders[i], "type_shape": {"kind": "fin", "bound": fixed[source] + offset}}
        domains = _domains(concrete)
        for i, n in fixed.items():
            domains[i] = [f"({n} : Nat)"]
        yield domains


def _interleave(streams):
    pending = deque(iter(stream) for stream in streams)
    while pending:
        stream = pending.popleft()
        try:
            yield next(stream)
        except StopIteration:
            continue
        pending.append(stream)


def _independent_pairs(domains, index, budget):
    # Interleave pairs and contexts while varying only the selected parameter.
    contexts = [d if j != index else [None] for j, d in enumerate(domains)]
    pairs = list(combinations(domains[index], 2))
    if not pairs:
        return
    samples = []
    remaining = iter(_balanced_product(contexts, budget))
    for diagonal in range(budget):
        ctx = next(remaining, None)
        if ctx is not None:
            samples.append(ctx)
        if diagonal >= len(samples) + len(pairs) - 1:
            return
        for pair_index in range(max(0, diagonal - len(samples) + 1), min(len(pairs), diagonal + 1)):
            ctx = samples[diagonal - pair_index]
            left, right = list(ctx), list(ctx)
            left[index], right[index] = pairs[pair_index]
            yield {"left": left, "right": right}


def _matching_input_types(left: dict, right: dict, shift: int) -> bool:
    # Lean renames shadowed variables when printing a doubled telescope.
    # Compare dependent bounds by binder position, never by display name.
    first, second = left.get("type_shape"), right.get("type_shape")
    if any(isinstance(s, dict) and s.get("kind") == "fin_from_nat" for s in (first, second)):
        if not isinstance(first, dict) or type(first.get("parameter_index")) is not int:
            return False
        return second == {**first, "parameter_index": first["parameter_index"] + shift}
    return left["type"] == right["type"]


def _shared_fin_pairs(goal, budget):
    """Vary a Nat bound, reusing exactly the same index in both legal domains."""
    count, i = goal.get("parameter_count"), goal.get("parameter_index")
    bs = goal["binders"]
    nat = {"kind": "base", "name": "Nat"}
    if (type(count) is not int or type(i) is not int or not 0 <= i < count < len(bs)
            or bs[i]["type_shape"] != nat or bs[count]["type_shape"] != nat):
        raise Unsupported("missing shared Fin telescope")
    offsets = {}
    for j, b in enumerate(bs[:count]):
        shape = b["type_shape"]
        if shape.get("kind") != "fin_from_nat":
            continue
        off = shape.get("offset")
        if (shape.get("parameter_index") != i or j <= i or type(off) is not int
                or not 0 <= off <= 8 or b["binder_info"] != "explicit"):
            raise Unsupported("unsupported shared Fin dependency")
        offsets[j] = off
    if not offsets or len(bs) != count + 1 + len(offsets):
        raise Unsupported("only shared Fin inputs without additional proofs are executable")
    for b, off in zip(bs[count+1:], offsets.values()):
        if b["type_shape"] != {"kind": "fin_from_nat", "parameter_index": count, "offset": off}:
            raise Unsupported("inconsistent shared Fin bounds")

    def pairs(n, m):
        if any(n + off == 0 for off in offsets.values()):
            return
        concrete = bs[:count]
        for j in offsets:
            concrete[j] = {**bs[j], "type_shape": nat}
        domains = _domains(concrete)
        domains[i] = [f"({n} : Nat)"]
        for j, off in offsets.items():
            k = n + off
            domains[j] = sorted(x for x in {0, 1, 2, k - 1} if x < k)
        for row in _balanced_product(domains, budget):
            left, right = list(row), list(row)
            right[i] = f"({m} : Nat)"
            for j, off in offsets.items():
                left[j] = f"(⟨{row[j]}, by decide⟩ : Fin {n+off})"
                right[j] = f"(⟨{row[j]}, by decide⟩ : Fin {m+off})"
            yield {"left": left, "right": right}

    streams = (pairs(n, m) for n, m in combinations(NAT_SAMPLES, 2))
    return list(islice(_interleave(streams), budget))


def generate_cases(goal: dict, budget: int) -> list[dict]:
    if budget < 1:
        raise Unsupported("test budget must be positive")
    if goal.get("definition_safe") is not True:
        raise Unsupported("target is unsafe, partial, or missing safety metadata")
    comparison = goal.get("comparison", "ordinary")
    if goal.get("universe_parameters") or comparison.startswith("heterogeneous"):
        raise Unsupported("dependent or universe-polymorphic goal")
    binders = goal["binders"]
    kind = goal["kind"]
    if comparison in ("shared_value", "shared_value_projected") and kind == "independent":
        return _shared_fin_pairs(goal, budget)
    if comparison not in ("ordinary", "projected"):
        raise Unsupported("no concrete generator for guarded inputs")
    if comparison == "projected" and kind == "independent" and len(binders) != goal.get("parameter_count", -1) + 1:
        raise Unsupported("projected output with additional dependent inputs")
    if kind == "independent":
        if len(binders) < 2:
            raise Unsupported("invalid independent goal binders")
        actual = binders[:-1]
        index = goal.get("parameter_index")
        if not isinstance(index, int) or index < 0 or index >= len(actual):
            raise Unsupported("invalid parameter index")
        if not _matching_input_types(actual[index], binders[-1], 0):
            raise Unsupported("alternative parameter type differs")
        groups = _domain_groups(actual, index, budget)
        return list(islice(_interleave(_independent_pairs(ds, index, budget) for ds in groups), budget))
    if kind == "constant":
        if len(binders) % 2:
            raise Unsupported("invalid constant goal binders")
        count = len(binders) // 2
        actual = binders[:count]
        if not all(_matching_input_types(a, b, count) for a, b in zip(actual, binders[count:])):
            raise Unsupported("input tuple types differ")
        groups = _domain_groups(actual, None, budget + 1)
        rows = _interleave(_balanced_product(ds, budget + 1) for ds in groups)
        tuples = list(islice(rows, budget + 1))
        return [{"left": list(a), "right": list(b)} for a, b in islice(combinations(tuples, 2), budget)]
    if kind in ("always_true", "always_false"):
        groups = _domain_groups(binders, None, budget)
        rows = _interleave(_balanced_product(ds, budget) for ds in groups)
        return [{"left": list(xs)} for xs in islice(rows, budget)]
    raise Unsupported(f"unsupported goal kind {kind}")


def _application(goal: dict, arguments: list[str]) -> str:
    explicit = any(b.get("binder_info") in ("implicit", "strict_implicit") for b in goal["binders"])
    name = ("@" if explicit else "") + goal["declaration"]
    return "(" + " ".join([name, *arguments]) + ")"


def _observed(goal: dict, arguments: list[str]) -> str:
    app = _application(goal, arguments)
    if not goal.get("is_predicate"):
        return app + ".val" if goal.get("comparison") in ("projected", "shared_value_projected") else app
    # This synthesizes an executable Decidable instance; it does not prove the
    # analysis goal. Failure to synthesize is reported as unsupported testing.
    dependencies = [d for d in goal.get("unfold_dependencies", []) if IDENT.fullmatch(d)]
    steps = "; ".join([f"unfold {goal['declaration']}", *(f"try unfold {d}" for d in dependencies), "infer_instance"])
    return f"(letI : Decidable {app} := (by {steps}); decide {app})"


def render_test(module: str, goal: dict, cases: list[dict], marker: str) -> str:
    if not IDENT.fullmatch(module) or not IDENT.fullmatch(goal["declaration"]):
        raise Unsupported("unsupported declaration name")
    lines = [f"import {module}", "import Lean", "open Lean", "", "#eval do", "  let mut found := false", "  let mut tested : Nat := 0"]
    for i, case in enumerate(cases):
        left = _observed(goal, case["left"])
        lines.extend(["  if !found then", "    tested := tested + 1", f"    let left := {left}"])
        if goal["kind"] in ("always_true", "always_false"):
            condition = "!left" if goal["kind"] == "always_true" else "left"
            lines.extend([f"    if {condition} then", "      found := true",
                          f'      IO.println ("SA_TEST_WITNESS_{marker}:{i}:" ++ (Json.mkObj [("left", toJson (reprStr left))]).compress)'])
        else:
            right = _observed(goal, case["right"])
            lines.extend([f"    let right := {right}", "    if !(decide (left = right)) then", "      found := true",
                          f'      IO.println ("SA_TEST_WITNESS_{marker}:{i}:" ++ (Json.mkObj [("left", toJson (reprStr left)), ("right", toJson (reprStr right))]).compress)'])
    lines.append(f'  IO.println s!"SA_TEST_COUNT_{marker}:{{tested}}"')
    return "\n".join(lines) + "\n"


def search_counterexample(lean: str, project: Path, module: str, goal: dict, env: dict[str, str],
                          out: Path, index: int, budget: int, timeout: int) -> dict:
    result = {"engine": "bounded_concrete", "budget": budget, "timeout_seconds": timeout}
    try:
        cases = generate_cases(goal, budget)
        if not cases:
            raise Unsupported("no distinct concrete input pairs generated")
        marker = secrets.token_hex(12)
        source = render_test(module, goal, cases, marker)
    except Unsupported as exc:
        return {**result, "status": "unsupported", "reason": str(exc)}
    src = out / f"test-{index:03d}.lean"
    log = out / f"test-{index:03d}.log"
    src.write_text(source, encoding="utf-8")
    try:
        proc = subprocess.run([lean, str(src)], cwd=project, env=env, capture_output=True,
                              text=True, encoding="utf-8", errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired:
        log.write_text(f"Concrete evaluation timed out after {timeout}s\n", encoding="utf-8")
        return {**result, "status": "timeout", "source": src.name, "log": log.name}
    except OSError as exc:
        log.write_text(str(exc), encoding="utf-8")
        return {**result, "status": "error", "reason": str(exc), "source": src.name, "log": log.name}
    output = proc.stdout + proc.stderr
    log.write_text(output, encoding="utf-8")
    if proc.returncode:
        return {**result, "status": "error", "reason": "concrete evaluation or instance synthesis failed",
                "source": src.name, "log": log.name}
    counts = re.findall(rf"(?m)^SA_TEST_COUNT_{marker}:(\d+)\s*$", output)
    if len(counts) != 1 or not 0 < int(counts[0]) <= len(cases):
        return {**result, "status": "error", "reason": "invalid evaluation completion marker", "source": src.name, "log": log.name}
    result.update(tested=int(counts[0]), generated=len(cases), source=src.name, log=log.name)
    matches = re.findall(rf"(?m)^SA_TEST_WITNESS_{marker}:(\d+):([^\r\n]*)", output)
    if not matches:
        return {**result, "status": "no_counterexample"}
    if len(matches) != 1:
        return {**result, "status": "error", "reason": "multiple evaluation witness markers"}
    case_index = int(matches[0][0])
    if case_index >= result["tested"]:
        return {**result, "status": "error", "reason": "invalid evaluation witness index"}
    try:
        outputs = json.loads(matches[0][1])
    except json.JSONDecodeError:
        return {**result, "status": "error", "reason": "invalid evaluation witness output"}
    required_outputs = {"left", "right"} if "right" in cases[case_index] else {"left"}
    if not isinstance(outputs, dict) or set(outputs) != required_outputs or not all(isinstance(x, str) for x in outputs.values()):
        return {**result, "status": "error", "reason": "invalid evaluation witness outputs"}
    case = cases[case_index]
    params = goal["binders"]
    if "parameter_count" in goal:
        params = params[:goal["parameter_count"]]
    elif goal["kind"] == "independent":
        params = params[:-1]
    elif goal["kind"] == "constant":
        params = params[:len(params) // 2]
    def describe(values: list[str]) -> list[dict]:
        return [{"parameter_index": i, "name": binder["name"], "type": binder["type"], "expression": value}
                for i, (binder, value) in enumerate(zip(params, values))]
    witness = {"left": describe(case["left"]), "outputs": outputs, "case_index": case_index}
    if "right" in case:
        witness["right"] = describe(case["right"])
    return {**result, "status": "counterexample_found", "witness": witness}
