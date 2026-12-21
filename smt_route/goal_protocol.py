"""Validate the global-goal stream from Goals.lean before proof or SMT use."""
from __future__ import annotations

import json

if __package__:
    from .lean_env import IDENT
else:
    from lean_env import IDENT


def universe_declaration(goal: dict) -> str:
    levels = goal.get("universe_parameters", [])
    if not all(IDENT.fullmatch(level) for level in levels):
        raise RuntimeError("unsupported universe parameter name in generated goal")
    return f"universe {' '.join(levels)}\n\n" if levels else ""


def select_solver_goal(goal: dict, no_preprocess: bool) -> tuple[str, bool]:
    applied = bool(goal.get("preprocessing")) and not no_preprocess
    return (goal["solver_goal"] if applied else goal["goal"], applied)


def parse_extracted_goals(output: str, nonce: str, declaration: str) -> list[dict]:
    """Validate the nonce-scoped goal stream and its completion envelope."""
    prefix, end_prefix = f"SA_GOAL_{nonce}:", f"SA_GOAL_END_{nonce}:"
    lines = output.splitlines()
    goal_lines = [line[len(prefix):] for line in lines if line.startswith(prefix)]
    end_lines = [line[len(end_prefix):] for line in lines if line.startswith(end_prefix)]
    if len(end_lines) != 1:
        raise RuntimeError("goal extraction has missing or duplicate completion marker")
    end_index = next(i for i, line in enumerate(lines) if line.startswith(end_prefix))
    if any(line.startswith(prefix) for line in lines[end_index + 1:]):
        raise RuntimeError("goal extraction emitted goals after completion")
    try:
        end = json.loads(end_lines[0])
        goals = [json.loads(line) for line in goal_lines]
    except (json.JSONDecodeError, ValueError) as exc:
        raise RuntimeError("goal extraction returned invalid structured JSON") from exc
    if not isinstance(end, dict) or set(end) != {"declaration", "requested_declaration", "parameter_count", "is_predicate", "goal_count"}:
        raise RuntimeError("goal extraction has invalid completion metadata")
    count, predicate = end["parameter_count"], end["is_predicate"]
    canonical = end["declaration"]
    if (end["requested_declaration"] != declaration or not isinstance(canonical, str) or not canonical
            or type(count) is not int or count < 0
            or type(predicate) is not bool or type(end["goal_count"]) is not int
            or end["goal_count"] != count + (2 if predicate else 1) or len(goals) != end["goal_count"]):
        raise RuntimeError("goal extraction completion metadata does not match requested declaration")
    expected = {(kind, None) for kind in (("always_true", "always_false") if predicate else ("constant",))}
    expected.update(("independent", i) for i in range(count))
    seen = set()
    common = None
    required = {"declaration", "defining_module", "kind", "parameter_index", "unfold_dependencies", "binders",
                "goal", "universe_parameters", "comparison", "solver_goal", "preprocessing", "is_predicate", "definition_safe"}
    for item in goals:
        if not isinstance(item, dict) or set(item) != required:
            raise RuntimeError("goal extraction returned invalid goal fields")
        kind, index = item["kind"], item["parameter_index"]
        if not isinstance(kind, str) or (index is not None and type(index) is not int):
            raise RuntimeError("goal extraction returned invalid goal identity")
        key = (kind, index)
        if key not in expected or key in seen or item["declaration"] != canonical:
            raise RuntimeError("goal extraction returned an unexpected or duplicate goal")
        seen.add(key)
        comparison = item["comparison"]
        allowed = {"ordinary"}
        if kind == "independent":
            allowed.update({"heterogeneous_fiberwise", "proof_guarded", "shared_value"})
            if not predicate:
                allowed.update({"projected", "shared_value_projected"})
        elif kind == "constant":
            allowed.update({"heterogeneous", "projected"})
        if not isinstance(comparison, str) or comparison not in allowed:
            raise RuntimeError("goal extraction returned invalid comparison metadata")
        binders = item["binders"]
        if kind == "constant" or comparison == "heterogeneous_fiberwise":
            lower = upper = 2 * count
        elif kind != "independent":
            lower = upper = count
        elif comparison == "ordinary":
            lower = upper = count + 1
        else:
            lower, upper = count + (1 if comparison == "projected" else 2), 2 * count - index
        if (not isinstance(binders, list) or not lower <= len(binders) <= upper
                or not all(isinstance(b, dict) and isinstance(b.get("name"), str)
                           and b.get("role", "data") in ("data", "proof", "instance", "type")
                           and isinstance(b.get("type"), str) and isinstance(b.get("binder_info"), str) and b.get("binder_info") in
                           {"explicit", "implicit", "strict_implicit", "instance"}
                           and isinstance(b.get("type_shape"), dict) for b in binders)):
            raise RuntimeError("goal extraction returned invalid binder metadata")
        if (type(item["is_predicate"]) is not bool or item["is_predicate"] != predicate
                or type(item["definition_safe"]) is not bool
                or not isinstance(item["goal"], str) or not item["goal"]
                or not isinstance(item["solver_goal"], str) or not item["solver_goal"]
                or item["preprocessing"] not in (None, "unused_in_elaborated_body", "definitionally_equal_applications", "simp_nat_sub_self_unused",
                                                 "equal_observations", "observation_is_premise")
                or not isinstance(item["universe_parameters"], list)
                or not all(isinstance(x, str) for x in item["universe_parameters"])
                or not isinstance(item["unfold_dependencies"], list)
                or not all(isinstance(x, str) for x in item["unfold_dependencies"])
                or (item["defining_module"] is not None and not isinstance(item["defining_module"], str))):
            raise RuntimeError("goal extraction returned invalid goal metadata")
        if item["preprocessing"] in ("equal_observations", "observation_is_premise"):
            if (not item["definition_safe"] or item["solver_goal"] != "True"
                    or comparison not in {"ordinary", "proof_guarded", "shared_value", "projected", "shared_value_projected"}
                    or (kind != "independent" and not (kind == "constant" and comparison == "projected"))
                    or (item["preprocessing"] == "observation_is_premise" and not comparison.startswith("shared_value"))):
                raise RuntimeError("invalid dependent preprocessing metadata")
        elif item["preprocessing"] is not None and (kind != "independent" or comparison != "ordinary"):
            raise RuntimeError("goal extraction returned invalid preprocessing metadata")
        shared = (item["is_predicate"], item["definition_safe"], item["defining_module"],
                  item["universe_parameters"], item["unfold_dependencies"])
        if common is not None and shared != common:
            raise RuntimeError("goal extraction returned inconsistent goal metadata")
        common = shared
    if seen != expected:
        raise RuntimeError("goal extraction omitted one or more goals")
    return goals
