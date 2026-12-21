"""Cross-check saved evidence and export the manually classified candidate index."""
import csv
import json
from pathlib import Path
from collections import Counter

ROOT = Path(__file__).resolve().parent


def read(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))


# Each row is one specification or declaration, not one warning.
CASES = {
    "C5": ("直接定位", "输入 [1]，分隔符 4。应为 [1]，规格还允许 [1,4]。"),
    "C12": ("直接定位", "非空输入只要求返回 some，结果可以不来自输入。"),
    "C30": ("待确认", "正数顺序与示例不同，题面未明确保序。"),
    "C35": ("排除", "空列表不在最大值约束范围内，任意非空输入已证明唯一。"),
    "C44": ("人工发现", "自然数下界冗余。8 转二进制还允许 1!!! 和空串。"),
    "C45": ("直接定位", "底为 5、高为 3 时应得 7.5，恒零实现却对所有输入成立。"),
    "C68": ("直接定位", "首轮求值异常作废。限制候选长度至少为 2 后，[0] 仍允许三项 [0,1,0]。"),
    "C69": ("直接定位", "空列表作废。限制为非空正数列表后，[1] 仍同时允许 1 和 -1。"),
    "C70": ("排除", "自然数索引下界重复，未确认行为偏差。"),
    "C72": ("直接定位", "原实现和恒假函数均对任意输入通过。上游样例 [3]、5 要求真。"),
    "C85": ("直接定位", "任意实现通过。样例 [4,2,6,7] 应得 2，实际允许 0。"),
    "C109": ("人工发现", "下标先作自然数减法。[3,5,4,1,2] 被错误允许返回真。"),
    "C110": ("人工发现", "冗余提示未给出缺失的逆命题。两个列表合计仅 3 个偶数，仍允许回答能把长度为 4 的首个列表全部换成偶数。"),
    "C122": ("人工发现", "前 1 项为 111，正确和为 0。规格要求一定有合格项，导致无解。"),
    "C126": ("直接定位", "自动证明任意实现通过。未排序的 [1,3,2,4,5] 也允许返回真。"),
    "C134": ("人工发现", "自然数减法截断。感叹号被当成字母，正确的假被拒绝。"),
    "C159": ("直接定位", "三个输入均为 0 时，库存可凭空多出 1。"),
    "A74": ("排除", "空输入违反前提，合法输入上已证明唯一。自然数结果的下界冗余。"),
    "B11": ("排除", "自然数结果的下界冗余。已证明规格等价于余数。"),
    "B34": ("直接定位", "保序过滤对 [0,0,2] 还允许 [0,2,0]，只检查了每个值首次出现的位置。"),
    "Nat.div2Induction": ("排除", "正数路径上显式消去 n = 0 的矛盾。"),
    "Finset.decidableNonempty": ("排除", "平凡条件用于合成有限集合判定实例，已证明等价。"),
}


def main():
    c = read("clever/evidence.json")
    v = read("verina/evidence.json")
    lib = read("library/library-summary.json")
    rows = {}

    def add(key, repo, alerts, first, retry, proof, names, url):
        verdict, note = CASES[key]
        previous = "是" if key in {"C12", "B34"} else "否"
        assert key not in rows
        rows[key] = [repo, key, len(alerts), " + ".join(a["kind"] for a in alerts),
                     first, retry, verdict, previous, note, proof, names, url]

    for r in c["review"]:
        n = str(r["problem"])
        add("C"+n, "CLEVER", r["alerts"], c["output_search"].get(n, {}).get("status", ""),
            c["guarded_search"].get(n, {}).get("status", ""), "clever/"+r["proof"],
            " ".join(r["theorems"]), r["origin"])
    for key, names in [("A74", "empty_invalid valid_unique"), ("B11", "digit_iff"), ("B34", "even_order")]:
        decl = v["included"][key]
        url = next(t["source"] for t in read("verina/review-by-task.json") if t["id"] == key)
        add(key, "VERINA", v["static_findings"].get(decl, []),
            v["output_search"]["results"].get(key, {}).get("status", ""), "",
            "verina/ReviewVerina.lean", names, url)
    for row in lib["findings"]:
        key = row["declaration"]
        is_mathlib = key.startswith("Finset.")
        add(key, "Mathlib" if is_mathlib else "Lean", [row["finding"]], "", "",
            "library/ReviewFinset.lean" if is_mathlib else "library/Review.lean",
            "sameNonempty sameDecision" if is_mathlib else "noZeroBranch zeroInput", row["url"])
    assert set(rows) == set(CASES)
    for row in rows.values():
        src = (ROOT / row[9]).read_text(encoding="utf8")
        assert all(name in src for name in row[10].split())
    assert sum(r[2] for r in rows.values()) == 23
    assert [sum(r[i] == "found" for r in rows.values()) for i in (4, 5)] == [9, 3]
    assert {k for k, x in v["output_search"]["results"].items() if x["status"] == "found"} == {"A74", "B34"}
    assert Counter(r[6] for r in rows.values()) == {"直接定位": 10, "人工发现": 5, "排除": 6, "待确认": 1}
    with (ROOT / "逐项复核.csv").open("w", newline="", encoding="utf-8-sig") as f:
        writer = csv.writer(f)
        writer.writerow(["仓库", "题号或声明", "原始静态告警数", "告警种类", "首次输出检查", "限制后复查",
                         "人工结论", "原课程实验已确认", "判定依据", "核验文件", "核验定理", "上游源码"])
        writer.writerows(rows.values())
    print(len(rows), "reviewed", Counter(r[6] for r in rows.values()))


if __name__ == "__main__":
    main()
