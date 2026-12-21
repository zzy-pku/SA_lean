"""Render a portable, offline report. All input-dependent HTML is text-escaped."""
from __future__ import annotations

import hashlib
from html import escape
import json
from pathlib import Path
import re

LABELS = {
    "redundant_or": "冗余析取项", "redundant_and": "冗余合取项", "dead_branch": "不可达分支",
    "vacuous_implication": "蕴含前提矛盾", "independent": "参数无影响", "constant": "返回值恒定",
    "always_true": "谓词恒真", "always_false": "谓词恒假", "ambiguous_output": "同一输入有多个输出",
}
STATUS = {"static": "静态推断", "kernel": "Lean 已核验", "solver": "后端判定",
          "witness": "执行见证", "conflict": "结果冲突"}
HELP = ("告警需要结合需求审阅。静态推断不等于内核证明。冗余项按单独移除分析，"
        "多个输出只在要求唯一答案时暴露问题。未告警不能保证正确。")


def findings(row):
    return [f for k in ("clauses", "influence", "ambiguity") for f in row.get(k, {}).get("findings", [])]


def evidence(f):
    steps = list(f["evidence"])
    pair = f.get("variation")
    if pair:
        steps.append("可变输入（按声明顺序）  (" + ", ".join(pair["left"]) + ")  /  (" + ", ".join(pair["right"]) + ")")
    elif f["kind"] == "independent":
        steps.append("尚未验证可区分的合法输入对")
    return steps


def notes(row):
    c, i = row["clauses"]["stats"], row["influence"]["stats"]
    if row.get("axioms"):
        yield "定义的传递公理 " + ", ".join(row["axioms"])
    yield f"子式 {c.get('visited', 0)} · 条件细化 {c.get('refinements', 0)} · 路径分裂 {c.get('splits', 0)}"
    if c.get("budget_hits"):
        yield f"子句分析预算触限 {c['budget_hits']} 次，部分条件保守处理"
    if not i.get("supported"):
        yield "该签名未做标量参数摘要"
    else:
        yield f"函数摘要 {i.get('summaries', 0)} · 调用代入 {i.get('calls', 0)} · 未知节点 {i.get('opaque_nodes', 0)}"
    if a := row.get("ambiguity"):
        yield f"输出搜索 {a['status']} · 检查 {a['stats'].get('tested', 0)} 组 · {a.get('reason', a['directory'])}"
    for r in row["references"]:
        yield "定理陈述引用 " + r["name"] + " · 传递公理 " + (", ".join(r["axioms"]) or "无")
    if v := row.get("verification"):
        for r in v["results"]:
            idx = r.get("parameter_index")
            label = r["kind"] + (f"[{idx}]" if idx is not None else "")
            yield f"{label} · {r['status']} · {r.get('result_source', '未判定')} · {r.get('comparison', '')} · {v['directory']}"
            if r.get("axioms") is not None:
                yield "核验公理 " + (", ".join(r["axioms"]) or "无")
            if w := (r.get("testing") or {}).get("witness"):
                yield "反例 " + json.dumps(w, ensure_ascii=False)


def location(row):
    return f"L{row['line']}" if row.get("line") else "行号未知"


def source_lines(data):
    for src in data["manifest"].get("sources", []):
        if src["module"] == data["module"]:
            content = Path(src["source"]).read_bytes()
            if hashlib.sha256(content).hexdigest() == src["sha256"]:
                return content.decode("utf-8-sig").splitlines()
    return []


def excerpt(lines, row):
    if not lines or not row.get("line"):
        return ""
    first = row["line"]
    last = row.get("last_line") or first
    text = [f"{i:4d}   {lines[i-1]}" for i in range(first, min(last, first + 39, len(lines)) + 1)]
    if last >= first + 40:
        text.append("…")
    return "\n".join(text)


def code(text):
    text = " ".join(str(text).splitlines())
    fence = "`" * (1 + max((len(m) for m in re.findall(r"`+", text)), default=0))
    return f"{fence} {text} {fence}"


def markdown(data):
    cnt = data["counts"]
    out = [f"# SA Lean · {data['module']}", "",
           f"分析 {cnt['definitions']} 个定义，得到 {cnt['findings']} 条提示，{cnt['errors']} 项执行异常。", "",
           HELP, "", "[交互报告](report.html) · [结构化结果](audit.json) · [环境记录](manifest.json)", ""]
    if data["errors"]:
        out.extend(["## 运行异常", "", *["- " + code(e) for e in data["errors"]], ""])
    for row in data["definitions"]:
        out.extend([f"## {code(row['declaration'])} · {location(row)}", ""])
        fs = findings(row)
        if not fs:
            out.extend(["本轮无告警。", ""])
        for f in fs:
            out.extend([f"### {LABELS[f['kind']]} · {STATUS[f['status']]}", "",
                        f["reason"], "", code(f["expression"]), "", "位置 " + code(f["path"]), "",
                        *["- " + code(x) for x in evidence(f)], ""])
        out.extend(["- " + code(x) for x in notes(row)])
        out.append("")
    return "\n".join(out)


def card(row, lines):
    fs = findings(row)
    kinds = " ".join(sorted({f["kind"] for f in fs})) or "none"
    html = [f'<article data-kinds="{escape(kinds)}"><header><h2>{escape(row["declaration"])}</h2>'
            f'<span>{location(row)}</span></header>']
    if not fs:
        html.append('<p class="muted">本轮无告警</p>')
    if "sorryAx" in row.get("axioms", []):
        html.append('<p class="error">该定义依赖 sorryAx。请先核对未完成的实现或前提。</p>')
    for f in fs:
        html.append(f'<section><b>{LABELS[f["kind"]]}</b> <span class="tag {f["status"]}">'
                    f'{STATUS[f["status"]]}</span><p>{escape(f["reason"])}</p>'
                    f'<pre>{escape(f["expression"])}</pre><small>{escape(f["path"])}</small>'
                    '<ol>' + "".join(f"<li>{escape(t)}</li>" for t in evidence(f)) + "</ol></section>")
    src = excerpt(lines, row)
    html.append('<details><summary>分析详情' + ("与声明源码" if src else "") + '</summary>')
    if src:
        html.append(f'<pre>{escape(src)}</pre>')
    html.extend(f"<p>{escape(s)}</p>" for s in notes(row))
    html.append("</details></article>")
    return "".join(html)


def write_reports(out, data):
    (out / "report.md").write_text(markdown(data), encoding="utf-8")
    c = data["counts"]
    lines = source_lines(data)
    body = "".join(card(row, lines) for row in data["definitions"])
    opts = "".join(f'<option value="{key}">{LABELS[key]} · {n}</option>' for key, n in sorted(c["by_kind"].items()))
    errors = "".join(f'<p class="error">{escape(e)}</p>' for e in data["errors"])
    template = Path(__file__).with_name("report.html").read_text(encoding="utf-8")
    head = (f'<h1>{escape(data["module"])}</h1><div class="summary"><strong>{c["definitions"]}</strong> 个定义'
            f'　<strong>{c["findings"]}</strong> 条提示　<strong>{c["errors"]}</strong> 项异常'
            f'　{data["elapsed_seconds"]:.2f} s</div><p class="muted">{HELP}</p>{errors}')
    page = template.replace("<!--options-->", opts).replace("<!--summary-->", head).replace("<!--cards-->", body)
    (out / "report.html").write_text(page, encoding="utf-8")
