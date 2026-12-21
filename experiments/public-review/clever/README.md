# CLEVER 的 Lean 规格核验

在 [CLEVER 固定版本](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/README.md#benchmark-focus) 的 161 题里，130 份原始 `problem_spec` 成功通过 Lean 4.24 编译并进入 SA Lean。核对所有告警后，**除之前已复现的第 12 题外，另有 13 题出现题意与规格冲突**。其中 8 题可由空真蕴含或合法输入的多解见证直接定位，1 题的缺失约束靠人工判断，4 题在人工查看告警附近的源码时发现。不能将后 5 题都算成工具直接检出。另有 3 题证据不足或符合设计，未计入。

上游将 `problem_spec` 用作待验证的参考规格。此次只核对该字段、题意、同文件测试与第 72 题的原实现和原证明，跳过待填空的 `generated_spec`、等价性证明和其余实现。没有把 `sorry`、刻意保留的空白、域外样本、重复条件本身作为错误。以下结论针对固定版本与所列输入，不判断作者主观意图，不主张首次发现。上游修订与回归对照见[总报告](../README.md)。

## 原实现和错误实现都通过证明的实例

[C72](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_72.lean#L3-L101) 要求列表为回文且总和不超过上限时返回真。规格写了真时必须满足两个条件，又分别写了逆否命题。它始终允许返回假。工具同时报告两处合取冗余和同一输入可取两个布尔值。为排除空输入的干扰，额外限制列表非空、重量上限为正，重新得到 `[0], 1` 的双输出。上游自带样例 `[3], 5` 明确要求真。

[WillFly.lean](WillFly.lean) 在相同规格上重验原文件第 62–101 行的实现和完整正确性证明，还证明了恒假函数对任意输入同样满足规格，并直接计算原实现对 `[3], 5` 的结果为真。[公理日志](fly-axioms.txt) 无 `sorryAx`。两份程序在题目给定样例上结果不同，却都能证明满足该规格。

## 逐题判定

以下题号链接指向固定版本。除第 72 题外，各证明见 [ManualReview.lean](ManualReview.lean) 和 [24 条公理输出](manual-axioms.txt)。每题的定理名、告警原文、候选与限制条件、未成功编译的题目和原因可在 [evidence.json](evidence.json) 中查阅。

| 题号 | 工具线索 | 人工复核 |
|---|---|---|
| [45](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_45.lean#L3-L29) | 1 处冗余、1 处空真 | 底非零的条件被嵌入底为零的蕴含中。完整规格等价于只在底为零时要求面积为零。恒零实现因此通过，样例 `(5,3)` 期望 `7.5`。 |
| [85](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_85.lean#L3-L31) | 2 处冗余、1 处空真 | 同个前提中同时要求列表长度为零、长度为正。已证明任意实现都能通过。样例 `[4,2,6,7]` 应返回 2，恒零也通过。 |
| [126](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_126.lean#L3-L48) | 2 处冗余、1 处空真，另有输出歧义 | 前提同时要求有与没有高频重复元素。任意实现均通过，包括对样例 `[1,3,2,4,5]` 返回真。计一次。 |
| [5](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_5.lean#L3-L75) | 多解 | 工具在 `[0],0` 上找到 `[0]` 和 `[0,0]`。第 74 行测试要求 `[1],4` 仍为 `[1]`，规格却允许 `[1,4]`，末尾多插入一个分隔符。 |
| [68](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_68.lean#L3-L43) | 限制候选后多解 | 输入 `[0]` 应返回 `[0,0]`。规格也接受三项 `[0,1,0]`。长度等于二和存在合法下标同时为假，仍满足等价式。原始搜索异常已丢弃。 |
| [69](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_69.lean#L3-L37) | 限制输入后多解 | 首次空列表不合法，丢弃。按题意限定非空、全正后，`[1]` 同时接受 1 和 -1。1 出现一次，已满足频率条件，不能返回无解标记。 |
| [72](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_72.lean#L3-L101) | 2 处冗余及多解 | 详见上节，按一题计。 |
| [159](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_159.lean#L3-L54) | 多解 | 三个输入都为 0 在明示范围内。`[0,0]` 和 `[0,1]` 都通过。自然数 `0-1=0`，错误答案凭空多出一根胡萝卜。 |
| [110](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_110.lean#L3-L51) | 1 处冗余 | 规定答案只能是 YES 或 NO 时，两个方向实际重复。人工核对发现漏写“可交换才允许 YES”。恒 YES 通过所有输入，官方反例 `[1,2,3,4]` 和 `[1,5,3,4]` 合计只有三个偶数，应返回 NO。 |
| [44](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_44.lean#L3-L37) | 1 处自然数下界冗余 | 人工发现字符码减零字符码会截断到 0。`8` 转二进制竟接受 `"1!!!"`。并且所有合法进制下任意数都允许空串，原因是逐位条件在空串上空真。 |
| [134](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_134.lean#L3-L39) | 1 处自然数下界冗余 | 人工发现减去字母 a 的编码会向零截断。`"!"` 错误地必须返回真，正确答案 false 被拒绝。`"0"` 也接受真。 |
| [109](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_109.lean#L3-L47) | 2 处自然数下界冗余 | 另查发现下标 `j-i` 先在自然数上截断再取模。样例 `[3,5,4,1,2]` 取 `i=4`，伪造的移位变为五个 3，错误接受真。明示空列表应返回真，却被拒绝。 |
| [122](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_122.lean#L3-L37) | 1 处自然数下界冗余 | 另查发现未选中任何元素时既要求结果为零又要求存在被选中的项。已证明合法输入前 k 项均至少 100 时没有任何输出满足规格，例如 `[111],1`。 |

### 另行处理的四题

| 题号 | 不计入本轮新增的理由 |
|---|---|
| [12](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_12.lean#L3-L35) | 先前已知的 1 处析取冗余。证明规格只要求返回空当且仅当输入为空，对非空结果的内容没有要求。 |
| [30](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_30.lean#L3-L30) | 输出顺序不同。原样例 `[-1,2,-4,5,6]` 指出 `[2,5,6]`，规格也接受 `[6,5,2]`。文字仅要求保留正数，未明确保序，按待确认处理。 |
| [35](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_35.lean#L3-L29) | 空列表没有最大值，原规格显式限定非空。已证明任意非空列表上的两个合法结果必然相同。 |
| [70](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_70.lean#L3-L33) | 两处 `0 ≤ i` 对自然数恒成立，仅有冗余。没有发现足以判错的行为差异。 |

## 覆盖与局限

- 输入来自 [固定提交的仓库归档](https://github.com/trishullab/clever/archive/8348039a7ff7730a126d761e71d0439735eeb3e2.zip)。脚本按 161 题及辅助文件路径和内容校验摘要。上游的 [Lean 版本](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/lean-toolchain) 为 4.27.0。本次使用本机 4.24.0、同版部分 Mathlib 模块、命名空间隔离与未修改的参考规格文本，未整库构建，也未在上游版本复验。用到的辅助定义取自原文件，补扫额外载入本地 Mathlib 的 `List.Palindrome` 源码。
- [首轮 128 题及补扫 2 题](evidence.json)共 19 条告警，涉及 11 题。其中合取冗余 15、空真蕴含 3、析取冗余 1。31 题未成功编译，不作负面结论。已扫 130 题中有 104 题不在原先按析取筛选的 37 题中。C131、C142 各出现 1、3 次抽象状态预算触顶。
- [多解检查](evidence.json) 在 56 题满足签名及结构要求的规格中保留可编译、可执行的 18 题。每题用 Lean [逐一验证等价](scan_output.py)，将 `∃ result, f xs = result ∧ spec result` 投影为 `spec (f xs)`。每题最多检查 60,000 组样本。7 题有多解、10 题未知。C68 的 `get!` 在短列表上触发异常，该轮见证被忽略。投影重现的 4 条静态告警未重复统计。
- [限制条件](GuardChecks.lean) 仅收窄输入或候选范围。对 C68 限候选长度至少为二，C69 限非空正数列表，C72 限非空列表和正上限，C35 限非空列表。[复查](evidence.json) 前三题各有多解，C35 无新见证。人工证明直接使用原规格，未依赖这些过滤条件。未找到见证不等于已证明合法性或唯一性。

## 复现

在项目根目录准备固定归档、Lean 与已构建的 Mathlib v4.24.0。输出指定一个尚不存在的新目录。

```powershell
$lean = (Get-Command lean).Source
$lib = (Resolve-Path ../mathlib4).Path
python -X utf8 experiments/public-review/clever/replay.py --lean $lean --mathlib $lib --archive clever.zip --out sa-output/repeat-clever
```

[replay.py](replay.py) 串联已逐步执行的 [原规格提取](scan.py)、[额外编译](extra_palindrome.py)、[输出检查](scan_output.py)、限制条件复查、公理检查和[证据汇总](evidence.py)。脚本只容许预期的 C68 首轮输出检查失败，并保留错误记录。要单独更新现有汇总，可执行 `python -X utf8 experiments/public-review/clever/evidence.py sa-output/repeat-clever`。
