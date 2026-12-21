# 公开仓库扫描与人工复核

[逐项复核表](逐项复核.csv) · [CLEVER 逐题证据](clever/README.md) · [VERINA 逐题证据](verina/README.md) · [Lean 和 Mathlib](library/README.md) · [课程报告中的六个案例](../../docs/课程项目报告.md#43-公开案例与对照)

本轮从 4 个公开仓库的固定版本中筛出 **22 个候选**。按题目或声明去重后，确认 15 份参考规格与题意冲突，排除 6 项，保留 1 项待确认。**其中 10 份由 SA Lean 直接定位，另 5 份由人工阅读告警所在定义时发现。** 15 份都来自基准题库。Lean 与 Mathlib 样本中未确认功能错误。

原课程实验已确认 C12 和 B34。扣除这两题，本轮为项目补充 **13 个案例，其中 8 个由工具直接定位**。这个数字表示相对本项目此前记录的增量。上游已有公开讨论，不能据此主张首次发现。

## 如何判断一项错误是否由工具发现

先看原始告警或执行见证是否直接指向错误行为，再看证明由谁写出。下表给出课程报告中六题的原始记录。自动发现问题后仍可能需要手写证明。

| 发现方式 | 原始记录 | 后续核验 |
| --- | --- | --- |
| 自动找到同一输入的相反答案或不同排列 | [CLEVER 72](clever/evidence.json#L603-L626)、[VERINA 34](verina/evidence.json#L1046-L1078) | 对照上游样例和保序要求，用 Lean 核对实现与错误答案 |
| 自动指出控制关键检查的前提互相矛盾 | [CLEVER 85](clever/evidence.json#L1091-L1116)、[CLEVER 126](clever/evidence.json#L1299-L1396)、[CLEVER 45](clever/evidence.json#L793-L852) | 126 的全称证明由工具生成，85 和 45 的全称证明为手写 |
| 人工阅读同一份规格时另发现问题 | [CLEVER 122](clever/evidence.json#L1244-L1291) 仅报告自然数下界冗余 | 人工发现规格强制要求存在合格项，[证明一类合法输入无解](clever/ManualReview.lean#L203-L209) |

## 为什么第 72 题值得复核

[CLEVER 第 72 题](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_72.lean#L3-L101)要求当列表为回文且总和不超过重量上限时返回真。输入 `[3]` 和 `5` 满足这两个条件。

| 实现 | 对 `[3], 5` 的回答 | 符合官方样例 | 对所有输入满足同一份 `problem_spec` |
| --- | --- | --- | --- |
| 上游实现 | `true` | 是 | 是，重验原证明 `correctness` |
| 恒返回 `false` | `false` | 否 | 是，独立证明 `alwaysFalse` |

规格只要求“若结果为真，则列表为回文且总和不超限”。另两条约束重复了这两条蕴含的逆否命题，缺少从条件成立推出结果为真的方向。工具报告两处冗余，并在非空输入 `[0], 1` 上找到两个相反答案。随后人工用官方样例和[两份实现的 Lean 证明](clever/WillFly.lean)复核。四项[公理检查](clever/fly-axioms.txt)均未依赖 `sorryAx`。原文件另有留空的基准任务，本结论只使用其中的参考规格、实现和对应正确性证明。

## 扫描范围与判定

| 样本 | 原始定义数 | 静态告警数 | 进入输出搜索的规格 | 去重候选 | 直接定位 | 人工发现 | 排除 | 待确认 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [CLEVER](clever/README.md) | 130 | 19 | 18 | 17 | 9 | 5 | 2 | 1 |
| [VERINA](verina/README.md) | 766 | 2 | 124 | 3 | 1 | 0 | 2 | 0 |
| [Lean 和 Mathlib](library/README.md) | 7,000 | 2 | 未做 | 2 | 0 | 0 | 2 | 0 |
| **合计** | **7,896** | **23** | **142** | **22** | **10** | **5** | **6** | **1** |

静态告警按原定义计数。CLEVER 输出检查额外构造了经 Lean 证明等价的关系，转换后重复出现的告警不再相加。两套题库首次搜索共 9 份双输出，限制范围复查又有 3 份，其中 C69、C72 已在首轮出现。把这些结果与静态告警按声明合并，得到表中的 22 个候选。C68 首轮短列表求值异常，作废后限制候选长度再查。没有将未编译、未判定或求值异常视为通过。

1. **先确认检查对象。** CLEVER 的[解析器](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/clever_bench/lean_parser_spec.py#L101-L105)明确区分参考 `problem_spec` 与待生成的 `generated_spec`。VERINA 的[仓库说明](https://github.com/sunblaze-ucb/verina/blob/66b3ce5014edafb20cb26b87c681e7f31847249f/README.md)标明参考实现、规格与测试数据。待填空、故意错误的候选和 `unexpected` 测试数据均不作为缺陷。
2. **核对合法输入及预期输出。** 用题意、显式前提、官方样例和原实现交叉判断。若存在错误答案通过、正确答案被拒绝，或合法输入无解，再用 Lean 检查该行为。数学证明刻画形式定义，判断它是否违反题意仍需人工阅读。无法从代码断言作者的主观意图。
3. **区分诊断与人工推断。** C12、C45、C85、C126 的失效子句直接指向错误。C5、C68、C69、C72、C159、B34 有合法输入上的错误输出见证。其余 C44、C109、C110、C122、C134 需要人工找出遗漏条件或算术语义问题。例如 C122 只报了自然数下界恒真，人工检查才发现 `[111], k=1` 要求和为 0，却没有任何答案满足规格。
4. **记录有理由的排除项。** C35、A74 的空输入不符合前提，合法输入上的唯一性已证明。C70、B11 仅发现自然数下界冗余。`Nat.div2Induction` 在证明中显式排除矛盾，`Finset.decidableNonempty` 通过平凡谓词构造可判定实例。C30 只有样例暗示保序，文字没有明确要求，故保留待确认。

**自动证明与手写证据分列。** 对 C85、C126 追加 `--verify` 后，工具为 C126 [自动生成证明](clever/Automatic126.lean)，由 Lean 内核确认任意实现均通过。C85 的自动证明返回 `unknown`，随后由人工写出[全称证明](clever/ManualReview.lean)。两项的[自动结果](clever/comparison.json)均保留。

## 用公开修订交叉验证

上游已有 [CLEVER #78](https://github.com/trishullab/clever/pull/78)、[CLEVER #79](https://github.com/trishullab/clever/pull/79) 和 [VERINA #29](https://github.com/sunblaze-ucb/verina/issues/29) 等记录。本轮另选 #79 [固定提交](https://github.com/trishullab/clever/tree/de60d673eeea9976640626d79b1be7ba58e07a01/src/lean4/human_eval)的 7 份对应规格作对照。核对时两份 CLEVER 提案均未合并。对照结果只针对这 7 个反例。

| 题号 | 原规格的反例 | 修订提案下的结果 | 原始 → 修订静态告警 |
| --- | --- | --- | ---: |
| C44 | `8` 转二进制允许 `"1!!!"` | 拒绝 | 1 → 0 |
| C45 | 底 5 高 3，面积为 0 | 拒绝 | 2 → 0 |
| C85 | `[4,2,6,7]` 返回 0 | 拒绝 | 3 → 0 |
| C109 | `[3,5,4,1,2]` 返回可旋转成有序数组 | 拒绝 | 2 → 2 |
| C122 | `[111], 1` 无解 | 接受正确结果 0 | 1 → 1 |
| C126 | `[1,3,2,4,5]` 返回有序 | 拒绝 | 3 → 2 |
| C134 | `"!"` 被识别为字母 | 拒绝 | 1 → 0 |

[对照源码](clever/Proposed.lean) · [7 条回归证明](clever/ReviewProposed.lean) · [公理输出](clever/proposed-axioms.txt) · [告警明细与源码链接](clever/comparison.json)

7 个具体反例均已消失，13 条静态告警仍保留 5 条。C109、C122 仍含自然数下界，C126 保留互为逆否的条件。告警数量不能代替行为复核，也不能由这 7 项通过断言提案已经解决所有问题。

## 复现

使用 Python 3.10+、Lean 4.24.0。CLEVER 另需已构建相关模块的 Mathlib v4.24.0。先将 [CLEVER 固定归档](https://github.com/trishullab/clever/archive/8348039a7ff7730a126d761e71d0439735eeb3e2.zip) 和 [VERINA 固定归档](https://github.com/sunblaze-ucb/verina/archive/66b3ce5014edafb20cb26b87c681e7f31847249f.zip) 分别放在项目根目录，命名为 `clever.zip` 和 `verina.zip`。脚本按源码内容校验。仅使用可信的源码和编译环境。CLEVER 摘录沿用[上游许可](../clever/CLEVER-LICENSE)。

**快速复核。** 在项目根目录执行。第一条 Python 命令从归档提取涉及的原始定义，核验 VERINA 4 项、CLEVER 29 项和修订对照 7 项。这里的数字是检查过依赖公理的声明数量。第二条按已保存的结果核对计数并重建 CSV。

```powershell
$lean = (Get-Command lean).Source
$lib = (Resolve-Path ../mathlib4).Path
python -X utf8 experiments/public-review/recheck.py --lean $lean --mathlib $lib --clever clever.zip --verina verina.zip --out sa-output/public-proofs
python -X utf8 experiments/public-review/build_index.py
```

**重新扫描。** [CLEVER 步骤](clever/README.md#复现)、[VERINA 步骤](verina/README.md#复现)、[Lean 和 Mathlib 步骤](library/README.md#复现)分别给出批量命令。完成 CLEVER 扫描后，可追加下列自动证明和提案对照。每次运行使用新的输出目录。

```powershell
$old = $env:LEAN_PATH
try {
    $env:LEAN_PATH = (@("$lib/.lake/build/lib/lean") + @((Get-ChildItem -Directory "$lib/.lake/packages").FullName | ForEach-Object { "$_/.lake/build/lib/lean" })) -join [IO.Path]::PathSeparator
    python -X utf8 -m smt_route.audit --lean $lean --module CleverAll --lean-path sa-output/repeat-clever/run01/audit/build --decl C85.problem_spec --decl C126.problem_spec --verify --timeout 180 --out sa-output/repeat-verify
    python -X utf8 -m smt_route.audit --lean $lean --file experiments/public-review/clever/Proposed.lean --timeout 240 --out sa-output/repeat-proposed
} finally {
    $env:LEAN_PATH = $old
}
```

## 结果适用范围

- CLEVER 161 份中 130 份进入静态分析。VERINA 189 题中 183 题进入静态分析。两者均提取定义并调整导入环境，未整库构建。上游默认 Lean 分别为 4.27 和 4.18，本轮仅在 4.24.0 复核。VERINA 另有 185 题、1,094 个参考输出与上游测试一致，这只验证了所运行的测试。
- 库样本限定于 534 个模块，包含实例和自动生成的定义。整个批次共 150 个定义支持标量摘要，5 个定义的子句检查触及预算。样本和分析能力都有限，无法据此估计整库错误率或工具召回率。
- 扫描沿用仓库现有分析器。实验目录里的代码只负责导入、批量调用、限定输入、独立证明和汇总。`逐项复核.csv` 的输出检查列留空表示未参加该轮，`unknown` 表示未找到第二个输出，`error` 表示本轮结果作废。
