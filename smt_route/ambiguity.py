"""Find bounded witnesses of non-functional Lean postconditions.

The output name is explicit. It is never guessed from a position or naming
convention. Several witnesses can be intentional, so a finding does not by
itself label the specification as defective.
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import secrets
import subprocess

NAME = re.compile(r"[^\W\d]\w*'*(?:\.[^\W\d]\w*'*)*")
ENGINE = Path(__file__).with_name("Ambiguity.lean")


def _source(module: str, declaration: str, parameter: str, budget: int, marker: str) -> str:
    if not all(NAME.fullmatch(s) for s in (module, declaration, parameter)):
        raise ValueError("模块、声明或结果参数名称不受支持")
    if type(budget) is not int or budget <= 0:
        raise ValueError("budget 须为正整数")
    return (f"import {module}\n" + ENGINE.read_text(encoding="utf-8")
            + f'\n#eval sa_ambiguity% {declaration} "{parameter}" {budget} "{marker}"\n')


def _parse(log: str, marker: str, parameter: str, budget: int) -> dict:
    rows = [line[len(marker):] for line in log.splitlines() if line.startswith(marker)]
    if len(rows) != 1:
        raise ValueError("执行结果缺失或重复")
    data = json.loads(rows[0])
    keys = ("visited", "accepted", "tested", "possible")
    if (not isinstance(data, dict) or set(data) != {*keys, "witness"}
            or any(type(data[k]) is not int for k in keys)
            or not 0 <= data["accepted"] <= data["tested"] <= min(budget, data["possible"])
            or not 1 <= data["visited"] <= data["tested"]):
        raise ValueError("枚举统计不一致")
    witness = data["witness"]
    if witness is None:
        if data["tested"] != min(budget, data["possible"]):
            raise ValueError("枚举提前结束")
        return data
    if (data["accepted"] < 2 or not isinstance(witness, dict)
            or witness.get("output_name") != parameter
            or not isinstance(witness.get("output_type"), str)
            or not isinstance(witness.get("inputs"), list)
            or not all(isinstance(arg, dict) and isinstance(arg.get("name"), str)
                       and isinstance(arg.get("type"), str) and "value" in arg
                       for arg in witness["inputs"])
            or not isinstance(witness.get("outputs"), list) or len(witness["outputs"]) != 2
            or witness["outputs"][0] == witness["outputs"][1]):
        raise ValueError("执行结果无法确认两个不同的输出")
    return data


def _display(value, ty: str) -> str:
    text = json.dumps(value, ensure_ascii=False)
    return "#" + text if ty.startswith("Array ") else text


def _finding(declaration: str, witness: dict) -> dict:
    parameter = witness["output_name"]
    arguments = [f"{a['name']} = {_display(a['value'], a['type'])}" for a in witness["inputs"]]
    left, right = [_display(v, witness["output_type"]) for v in witness["outputs"]]
    return {
        "kind": "ambiguous_output",
        "status": "witness",
        "expression": declaration,
        "path": f"output.{parameter}",
        "reason": "同一组输入存在两个满足原规格的不同输出。若题意允许多解，该行为可符合预期。",
        "evidence": [
            "固定输入 " + (", ".join(arguments) if arguments else "（无其他数据参数）"),
            f"Lean 执行接受 {parameter} = {left}",
            f"Lean 执行接受 {parameter} = {right}",
        ],
    }


def search(lean: Path, project: Path, module: str, declaration: str, output_parameter: str,
           out: Path, env: dict[str, str], timeout: int, budget: int) -> dict:
    """Run one typed Lean evaluator. Budget counts input/output combinations."""
    result = {
        "status": "unknown", "findings": [], "stats": {"budget": budget},
        "engine": "bounded_lean_evaluation", "output_parameter": output_parameter,
    }
    marker = f"SA_AMBIGUITY_{secrets.token_hex(16)}:"
    src = Path(out).resolve() / "ambiguity.lean"
    log = src.with_suffix(".log")
    try:
        code = _source(module, declaration, output_parameter, budget, marker)
        src.write_text(code, encoding="utf-8")
        result.update(source=src.name, log=log.name)
        proc = subprocess.run([str(lean), str(src)], cwd=project, env=env, capture_output=True,
                              text=True, encoding="utf-8", errors="replace", timeout=timeout)
        output = proc.stdout + "\n" + proc.stderr
        log.write_text(output, encoding="utf-8")
    except subprocess.TimeoutExpired:
        reason = f"Lean 执行超过 {timeout} 秒，未得出结论"
        log.write_text(reason + "\n", encoding="utf-8")
        return {**result, "status": "timeout", "reason": reason}
    except (OSError, ValueError) as exc:
        return {**result, "status": "error", "reason": str(exc)}

    if proc.returncode:
        failure = re.search(r"error: SA_AMBIGUITY_UNSUPPORTED ([^\r\n]+)", output)
        if failure:
            return {**result, "status": "unsupported", "reason": failure[1]}
        return {**result, "status": "error", "reason": "Lean 编译或执行失败，详见 ambiguity.log"}
    if re.search(r"(?im)\bPANIC(?: at|:)|declaration uses 'sorry'", output):
        return {**result, "status": "error", "reason": "执行出现异常或占位证明，已忽略结果"}
    try:
        data = _parse(output, marker, output_parameter, budget)
    except ValueError as exc:
        return {**result, "status": "error", "reason": str(exc)}
    witness = data.pop("witness")
    result["stats"].update(data)
    if witness is None:
        return {**result, "reason": "已检查的样本中未发现多个输出，不能据此推断唯一性。"}
    return {**result, "status": "found", "witness": witness,
            "findings": [_finding(declaration, witness)]}
