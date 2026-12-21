# Lean 与 Mathlib 的自动告警核查

[固定模块清单](modules.json) · [统计和原始告警](library-summary.json) · [批量扫描](replay.py) · [汇总脚本](summarize.py)

在 Lean 4.24.0 和 Mathlib v4.24.0 上分五组执行仓库现有的 `#sa_audit`，使用 `parse_scan` 校验并解析输出。只关闭定理引用收集。未为这批定义指派输出参数，也未自动启用全局目标证明或外部求解器。首次命令编译分析器时同时扫描的 `PlainDate` 已在正式批次内，只计一次。

| 选取范围 | 模块 | 有可见定义的模块 | 定义 | 支持标量摘要 | 子句检查触限 | 告警 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Std.Time 的日期、时间、单位等 | 34 | 30 | 1,414 | 4 | 2 | 0 |
| Init.Data 的整数、自然数、位向量等 | 69 | 49 | 1,289 | 48 | 0 | 1 |
| Init.Data 的列表、数组、字符串等 | 137 | 95 | 1,339 | 1 | 0 | 0 |
| Std.Data 的树映射与集合 | 40 | 33 | 1,406 | 3 | 0 | 0 |
| Mathlib.Data、NumberTheory、Combinatorics 已编译子集 | 254 | 194 | 1,552 | 26 | 1 | 1 |
| **合计** | **534** | **401** | **7,000** | **82** | **3** | **2** |

7,000 个定义仅含工具选中的可见、安全定义，包含实例和自动生成的定义。没有把导入模块或预热运行重复计数。另有 5,890 个私有、内部、不安全等定义被过滤，执行异常为 0。每个定义均经过子句检查，其中 3 个触及预算。标量参数分析只支持其中 82 个。Mathlib 样本按已构建模块选取，不代表整库。未告警不能推出其余函数均无缺陷。

## 人工核查

这两条告警均反映实际存在的局部逻辑现象。源码给出了该写法的合理用途。核验得到 **0 条已确认的功能错误**。结论根据声明契约和证明内容作出，未向作者求证个人动机。

### 1. Nat.div2Induction 的不可达分支

[源码与契约](https://github.com/leanprover/lean4/blob/797c613eb9b6d4ec95db23e3e00af9ac6657f24b/src/Init/Data/Nat/Bitwise/Lemmas.lean#L39-L55) · [独立核验](Review.lean) · [运行记录](review-axioms.txt)

工具在引入 `n_pos : n > 0` 的局部路径上检查 `n = 0`，得到自然数下界 1 与等于零冲突，发出 `dead_branch`。源码第 52 行恰在此分支用 `simp [n_eq] at n_pos` 消去矛盾。原定义是非计算性的归纳原理，外层仍接收零。触发告警的是正数前提下的证明分支。独立 Lean 核验分别证明零分支不可达、归纳原理自身可用于零输入。归类为显式证明分支，不计为功能错误。

### 2. Finset.decidableNonempty 的冗余合取

[源码与契约](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Data/Finset/Empty.lean#L39-L48) · [有限域存在量词的判定实例](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Data/Finset/Defs.lean#L375-L382) · [独立核验](ReviewFinset.lean) · [运行记录](finset-axioms.txt)

工具将 `∃ a ∈ s, true` 展开成 `∃ a, a ∈ s ∧ (true = true)`，对恒真的右项发出 `redundant_and`。`Finset.Nonempty` 自身的定义就是 `∃ a, a ∈ s`。写成带平凡谓词的有界存在量词，能直接使用有限集合上的可判定实例。源码显式调用 `decidable_of_iff` 并证明等价。独立 Lean 核验检查了两式对任意有限集合等价、判定实例可合成，且原判定为真的条件恰好是集合含有元素。归类为构造判定实例时的辅助条件，不计为功能错误。

## 复现

在 SA Lean 仓库根目录执行。`$case` 指向本文件所在目录。`$lib` 指向已编译所列模块的 Mathlib v4.24.0 源码根。用新的输出目录。固定版本来自 Lean 工具链的 commit 和 Mathlib 源码 ZIP 注释。已逐文件核对这 254 个 Mathlib 模块的 SHA-256 与原始 ZIP 一致。

```powershell
$case = Split-Path -Parent (Resolve-Path 'experiments/public-review/library/README.md')
$lean = (Get-Command lean).Source
$lib = (Resolve-Path ../mathlib4).Path
$out = 'sa-output/library-repeat'
python -X utf8 "$case/replay.py" --lean $lean --mathlib $lib --out $out
python -X utf8 "$case/summarize.py" $out --out "$out/library-summary.json"
& $lean "$case/Review.lean"
$previous = $env:LEAN_PATH
try {
    $env:LEAN_PATH = (@("$lib/.lake/build/lib/lean") + @((Get-ChildItem -Directory "$lib/.lake/packages").FullName | ForEach-Object { "$_/.lake/build/lib/lean" })) -join [IO.Path]::PathSeparator
    & $lean "$case/ReviewFinset.lean"
} finally {
    $env:LEAN_PATH = $previous
}
```

先只运行标准库时可省略 `--mathlib`，汇总的 `unprocessed` 会列出未执行组。可用重复的 `--group` 选择 `time`、`math`、`collections`、`trees` 或 `library`。每组保留运行脚本、原始日志与所有声明的结构化输出，摘要中保留触限名单和全部告警证据。
