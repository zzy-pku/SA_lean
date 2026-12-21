"""Join declaration-level results to theorems without claiming the theorem is defective."""
from collections import defaultdict, deque
import json

ROLES = {"parameter_type": "参数类型", "premise": "前提", "conclusion": "结论", "proof": "证明体"}
LABELS = {"always_true": "恒真", "always_false": "恒假", "empty_domain": "输入域为空，两项全称目标均成立",
          "varies": "有真有假", "unresolved": "未解决", "not_run": "未运行", "failed": "执行失败",
          "non_predicate": "非谓词调用", "nested_binder": "含内层绑定变量",
          "contexts_disabled": "仅记录调用", "excluded_declaration": "已排除的声明", "complete": "已判定"}


def paths_for(root, edges, limit):
    """One shortest path for each initial role and destination, including shared subgraphs."""
    result = defaultdict(list)
    queue = deque((edge["kind"], [root, edge["to"]]) for edge in edges[root])
    seen = set()
    while queue:
        role, path = queue.popleft()
        name = path[-1]
        if (role, name) in seen or name == root:
            continue
        seen.add((role, name))
        result[name].append({"role": role, "path": path})
        if len(path) <= limit:
            for edge in edges[name]:
                queue.append((role, path + [edge["to"]]))
    return result


def verdict(record):
    if not record:
        return "not_run"
    if record["status"] == "failed":
        return "failed"
    results = {g["kind"]: g["status"] for g in record["goals"]}
    yes, no = results.get("always_true"), results.get("always_false")
    if yes == no == "valid":
        return "empty_domain"
    if yes == "valid":
        return "always_true"
    if no == "valid":
        return "always_false"
    if yes == no == "falsified":
        return "varies"
    if yes == no == "not_run":
        return "not_run"
    return "unresolved"


def goal_text(goal):
    label = goal["kind"]
    if label == "independent":
        label += f"[{goal['parameter_index']} {goal['parameter_name']}]"
        if goal.get("parameter_role") in ("proof", "type", "instance"):
            label += f" ({goal['parameter_role']})"
    if goal.get("comparison") not in (None, "ordinary"):
        label += f" [{goal['comparison']}]"
    source = goal.get("result_source")
    return f"{label}={goal['status']}" + (f" ({source})" if source else "")


def describe(goal):
    status = goal["status"]
    if status not in {"valid", "falsified"}:
        return "未运行" if status == "not_run" else "未解决"
    if goal["kind"] == "independent":
        if goal.get("parameter_role") == "proof" and status == "valid":
            return "同一命题的证明无影响"
        if goal.get("comparison") == "heterogeneous_fiberwise" and status == "valid":
            return "仅在 HEq 约束下独立"
        if goal.get("comparison") in ("shared_value", "shared_value_projected", "projected"):
            return "按底层值比较时独立" if status == "valid" else "按底层值比较时有影响"
        if goal.get("comparison") == "proof_guarded":
            return "合法输入间独立" if status == "valid" else "合法输入间有影响"
        return "参数独立" if status == "valid" else "参数有影响"
    if goal.get("comparison") == "projected":
        return "底层值恒定" if status == "valid" else "底层值可变"
    prop = {"always_true": "恒真", "always_false": "恒假", "constant": "常值"}[goal["kind"]]
    if status == "valid":
        return prop
    return {"恒真": "存在使其为假的输入", "恒假": "存在使其为真的输入", "常值": "输出可变"}[prop]


def evidence(record):
    if record.get("error"):
        return [f"  - {record['error']}，详见 [运行日志](analysis/{record['run_log']})"]
    directory = record["directory"]
    lines = [f"  - [目标与证据](analysis/{directory}/results.json)"]
    empty = verdict(record) == "empty_domain"
    for goal in record["goals"]:
        title = "空真" if empty and goal["status"] == "valid" else describe(goal)
        line = f"  - {title} · `{goal_text(goal)}`"
        if goal.get("result_source") == "finite_smt":
            data = goal["finite_smt"]
            line += (f" · [完整表 {data['rows']} 行](analysis/{directory}/{data['table']})"
                     f" · [SMT](analysis/{directory}/{data['query']})")
            if data.get("witness"):
                line += " · 反例 " + "，".join(
                    f"`{json.dumps(r['inputs'])} → {json.dumps(r['output'])}`" for r in data["witness"])
        if goal["status"] in {"error", "unknown"}:
            log = goal.get("log")
            if log:
                line += f" · [后端日志](analysis/{directory}/{log})"
            if goal.get("testing"):
                line += f" · 测试 {goal['testing']['status']}"
        lines.append(line)
    return lines


def write_reports(out, graph, records, scan_only, limit):
    nodes = {n["name"]: n for n in graph["nodes"]}
    index = {r["declaration"]: r for r in records}
    edges = defaultdict(list)
    for edge in graph["edges"]:
        edges[edge["from"]].append(edge)
    calls = defaultdict(list)
    for call in graph["calls"]:
        result = index.get(call["wrapper"])
        status = verdict(result) if call["wrapper"] else "skipped"
        calls[call["theorem"]].append({**call, "status": status,
                                      "directory": result["directory"] if result else None})
    items = []
    lines = [f"# 证明依赖分析 · {graph['module']}", "",
             f"命名定理 {len(graph['roots'])} 个，深度上限 {limit}，"
             f"范围外声明 {len(graph['outside_scope'])} 个，深度截断 {len(graph['truncated'])} 个。", "",
             "全局结果描述定义本身。调用点只在该定理中先前的参数和前提下比较。"
             "两项全称目标同时成立时标为 `empty_domain`。定义退化本身不能说明定理有误。", ""]
    if scan_only:
        lines += ["本次只扫描依赖，未求解。", ""]
    elif records:
        goals = [g for r in records for g in r.get("goals", [])]
        unresolved = sum(g["status"] not in {"valid", "falsified"} for g in goals)
        failures = sum(r["status"] == "failed" for r in records)
        lines += [f"去重后的定义和调用点共提交 {len(records)} 项，执行失败 {failures} 项。"
                  f"已返回的 {len(goals)} 个目标中，{unresolved} 个未判定。", ""]
    if graph["truncated"]:
        lines += ["**依赖图不完整**。详见 dependencies.json 的 truncated 字段。", ""]
    for root in graph["roots"]:
        node = nodes[root]
        paths = paths_for(root, edges, limit)
        definitions = []
        location = f" · L{node['line']}" if node.get("line") else ""
        lines += [f"## {root}{location}", "", "```lean", node["statement"], "```", "", "### 依赖定义", ""]
        for name, routes in sorted(paths.items()):
            dep = nodes.get(name)
            if not dep or dep["kind"] != "definition" or dep["excluded_reason"]:
                continue
            record = index.get(name)
            status = record["status"] if record else "not_run"
            definitions.append({"declaration": name, "module": dep["module"], "paths": routes,
                                "status": status, "directory": record["directory"] if record else None})
            lines.append(f"- `{name}` · {LABELS[status]}")
            for route in routes:
                lines.append(f"  - {ROLES[route['role']]} · `{' → '.join(route['path'])}`")
            if record:
                lines.extend(evidence(record))
        if not definitions:
            lines.append("范围内无可提交的依赖定义。")
        if calls[root]:
            lines += ["", "### 陈述中的调用", ""]
        for call in calls[root]:
            label = ROLES[call["kind"]]
            if call["binder_index"] is not None:
                label += f"[{call['binder_index']}]"
            status = call["skipped"] or call["status"]
            if not call.get("whole_clause"):
                label += "中的子表达式"
            lines.append(f"- {label} · `{call['expression'] or call['callee']}` → **{LABELS[status]}**")
            if call.get("whole_clause") and call["kind"] == "premise" and status == "always_false":
                lines.append("  - 该前提无法满足，请检查后续结论是否空真。")
            if call["assumptions"]:
                lines.append(f"  - 已引入的前提索引 {call['assumptions']}")
            if call["directory"]:
                lines.extend(evidence(index[call["wrapper"]]))
        lines.append("")
        items.append({"theorem": root, "statement": node["statement"], "line": node["line"],
                      "definitions": definitions, "calls": calls[root]})
    report = {"schema_version": 1, "module": graph["module"], "scan_only": scan_only,
              "max_depth": limit, "truncated": graph["truncated"], "theorems": items,
              "results": index}
    (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    (out / "report.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
