# VERINA 规格与参考实现

[总报告](../README.md) · [逐声明结果与搜索记录](evidence.json) · [人工核验](ReviewVerina.lean) · [公理检查](ReviewVerina-axioms.txt)

[上游说明](https://github.com/sunblaze-ucb/verina/blob/66b3ce5014edafb20cb26b87c681e7f31847249f/README.md)将 `task.lean` 作为参考程序与规格，将 `test.json` 作为测试数据。这里分别检查“错误答案能否通过规格”和“参考程序是否通过现有测试”。前者可揭示测试未覆盖的规格缺陷。

## 三项候选

| 任务 | 自动报告 | 复核结论 |
| --- | --- | --- |
| [B34 保序过滤](https://github.com/sunblaze-ucb/verina/blob/66b3ce5014edafb20cb26b87c681e7f31847249f/datasets/verina/verina_basic_34/task.lean) | 枚举第 1,985 对时已找到同一输入 `#[0,0,2]` 的两个输出 | **确认。** [题面](https://github.com/sunblaze-ucb/verina/blob/66b3ce5014edafb20cb26b87c681e7f31847249f/datasets/verina/verina_basic_34/description.txt)明确要求保序。参考实现得到原数组，规格也允许 `#[0,2,0]`。`idxOf` 只比较每个值首次出现的位置，漏掉第二个 0。`even_order` 在原后置条件上证明了两者都合格，并确认参考程序的实际返回值。这是原课程实验已复现的问题，上游也有[公开记录](https://github.com/sunblaze-ucb/verina/issues/29)。 |
| [A74 子数组求和](https://github.com/sunblaze-ucb/verina/blob/66b3ce5014edafb20cb26b87c681e7f31847249f/datasets/verina/verina_advanced_74/task.lean) | `result ≥ 0` 冗余，空列表允许 0 和 1 | **排除。** 结果类型是自然数。题目要求至少一个元素，后置条件将这个前提写在蕴含左侧。`empty_invalid` 证明空输入不合法，`valid_unique` 证明任意合法输入上的两个可接受结果都等于规定的和。 |
| [B11 末位数字](https://github.com/sunblaze-ucb/verina/blob/66b3ce5014edafb20cb26b87c681e7f31847249f/datasets/verina/verina_basic_11/task.lean) | `0 ≤ result` 冗余 | **排除。** 两个方向的自然数差都为 0，仍强制结果等于 `n % 10`。`digit_iff` 证明等价。 |

## 覆盖范围

[扫描脚本](scan_verina.py)核对固定版本 189 份任务源码，保留 `proof_aux` 标记之前的定义。每题置于独立命名空间，统一导入 `Std`。B25、B63 含额外公理，B104 自定义相等实例，因此预先排除。A10、A43、A61 在这一导入环境缺少定义，编译未通过。其余 183 题共 766 个可见定义进入静态检查，68 个支持标量摘要。静态告警 2 条，未发生分析异常。

脚本将[工具原有的输出搜索](../../../smt_route/Ambiguity.lean)按批次执行，通过同一解析器读取每条记录。183 份后置条件中 124 份通过可执行性检查，其余 59 份记录具体排除原因。每题最多检查 7,225 对输入输出，实际合计 373,430 对。找到两份双输出，另 122 份未判定。不能从未发现双输出推出唯一性。

## 独立对照

[对照脚本](check_reference.py)提取实现和前提，仅在 Lean 验证前提后运行仓库测试。它还逐项检查返回值不属于 `unexpected`。部分量词前提由脚本构造具体证明交给 Lean 检查。脚本没有执行上游证明。详见[逐题统计及源链接](review-by-task.json)。

| 范围 | 任务 | 命中预期答案 | 命中应排除答案 |
| --- | ---: | ---: | ---: |
| basic | 105 / 108 | 604 / 604 | 0 / 1,392 |
| advanced | 80 / 81 | 490 / 490 | 0 / 965 |
| 合计 | 185 / 189 | 1,094 / 1,094 | 0 / 2,357 |

A10、B25、B63、B104 共 20 个输入未计入。A43 和 A61 只有后置条件依赖缺失定义，所以参考实现可单独运行。两次实验的分母因此不同。现有测试未暴露参考实现错误，B34 仍表明规格允许额外答案。

## 复现

在项目根目录使用[固定版本归档](https://github.com/sunblaze-ucb/verina/archive/66b3ce5014edafb20cb26b87c681e7f31847249f.zip)与 Lean 4.24.0，每次使用新输出目录。上游默认使用 4.18.0，另有 4.24.0 适配说明。

```powershell
$lean = (Get-Command lean).Source
$case = 'experiments/public-review/verina'
python -X utf8 "$case/scan_verina.py" --archive verina.zip --lean $lean --out sa-output/repeat-verina
python -X utf8 "$case/check_reference.py" --archive verina.zip --lean $lean --out sa-output/repeat-reference
python -X utf8 experiments/public-review/recheck.py --verina verina.zip --lean $lean --out sa-output/verina-proofs
```
