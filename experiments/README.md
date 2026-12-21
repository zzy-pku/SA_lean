# 公开案例复现

- **看实际错误**　[课程报告的六个案例](../docs/课程项目报告.md#43-公开案例与对照)并列展示题意、错误答案、工具输出和核验证据。无需下载数据即可阅读。
- **复查扫描结果**　[批量扫描与人工复核](public-review/README.md)覆盖四个仓库。[22 项清单](public-review/逐项复核.csv)逐项标注工具直接定位、人工发现、排除和待确认。
- **运行原始实验**　按[公开仓库复核步骤](public-review/README.md#复现)重验已有证明或重新扫描。若只想试用工具，先跑[三角形示例](../docs/审计命令.md#第一次运行)。

## 早期定向复现

下文保留最初用于验证分析方法的三组实验。[案例索引与早期数据](../docs/评测/公开案例.json)保留了当时的统计。CLEVER 12、VERINA 34 后来又进入批量扫描，汇总时只计一次。

实验只提取相关定义。每个案例使用单独的输入、运行方式和判据。默认演示与自动化测试不依赖这些外部归档。

| 案例 | 输入 | 对照内容 |
| --- | --- | --- |
| [CLEVER](clever/check_clever.py) | 带 `∨` 的规格 | 内容检查能否独自改变规格真假 |
| [VERINA](verina/check_verina.py) | 两份数组后置条件 | 同一输入是否能通过两份不同输出 |
| Erdos830 | [旧定义](erdos830/Old.lean) 与 [修订版](erdos830/Fixed.lean) | 计数是否随实数输入变化 |

## 环境与数据

以下 PowerShell 命令均从仓库根目录执行。按需准备相应的归档并把路径传给 `--archive`。脚本会核对归档或所用源码，避免版本不同导致结论变化。构建前请确认信任输入源码。

- [CLEVER 固定版本 ZIP](https://github.com/trishullab/clever/archive/8348039a7ff7730a126d761e71d0439735eeb3e2.zip) 对应提交 `8348039a`，示例路径为 `clever.zip`。保留[上游许可](clever/CLEVER-LICENSE)。
- [VERINA 固定版本 ZIP](https://github.com/sunblaze-ucb/verina/archive/66b3ce5014edafb20cb26b87c681e7f31847249f.zip) 对应提交 `66b3ce50`，示例路径为 `verina.zip`。
- Erdos830 的两个定义已随仓库提供，文件头保留上游来源，另附[许可](erdos830/LICENSE)。

```powershell
$lean = (Get-Command lean).Source
& $lean --version
```

若 Lean 不在 PATH，直接将 `$lean` 设为 Lean 4.24.0 可执行文件的完整路径。涉及 Mathlib 的两项实验还需要已经构建好的 Mathlib v4.24.0。每次运行应使用新的导出目录。

## VERINA 的输出见证

```powershell
python -X utf8 experiments/verina/check_verina.py --lean $lean --archive verina.zip
```

脚本提取第 34、89 题，调用 `smt_route.audit` 并核对报告。每题预算为 7,225 组。第 34 题应在第 1,985 组找到 `#[0,0,2]` 与 `#[0,2,0]` 两份合格结果。第 89 题应遍历所有样本并保持 `unknown`。加 `--extract-only` 可单独检查提取出的 `VerinaCases.lean`。

## CLEVER 的冗余析取项

使用 `--export` 时，脚本筛选 37 题，排除未能编译的题目，重新编译剩余批次，并导出 `CleverAudit.lean`。**导出本身不运行静态分析**，随后用主程序扫描导出的文件。

只使用 Lean 和题库辅助定义时可编译 17 题。下面的命令适合检查实验流程。

```powershell
python -X utf8 experiments/clever/check_clever.py $lean --archive clever.zip --export sa-output/clever-src
python -m smt_route.audit --lean $lean --file sa-output/clever-src/CleverAudit.lean
```

课程报告采用下方带 Mathlib 的运行。请将 `../mathlib4` 换成本地已构建的 Mathlib 根目录。代码块结束时会恢复原来的 `LEAN_PATH`。

```powershell
$lib = (Resolve-Path ../mathlib4).Path
$paths = @("$lib/.lake/build/lib/lean") + @((Get-ChildItem -Directory "$lib/.lake/packages").FullName | ForEach-Object { "$_/.lake/build/lib/lean" })
$previous = $env:LEAN_PATH
try {
    $env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
    python -X utf8 experiments/clever/check_clever.py $lean --archive clever.zip --mathlib $lib --export sa-output/clever-mathlib
    if ($LASTEXITCODE -ne 0) { throw "导出失败" }
    python -m smt_route.audit --lean $lean --file sa-output/clever-mathlib/CleverAudit.lean
} finally {
    $env:LEAN_PATH = $previous
}
```

预期有 23 道题和 3 个辅助定义进入分析，只有 `C12.problem_spec` 出现 `redundant_or`。另外 14 题未编译通过。两种环境使用重叠样本，不能把两组结果相加。

### 独立原型与手写证明

[ClausePilot.lean](clever/ClausePilot.lean) 只检查析取项，包含第 12 题、八个对照及三个手写定理。无需下载数据即可直接检查。

```powershell
& $lean experiments/clever/ClausePilot.lean
```

`Pilot.redundant` 证明原规格等价于返回值和列表的空性对应关系。`Pilot.bogus` 与 `Pilot.rejects` 分别给出错误字符串被接受、空结果被拒绝的样例。早期规则对照中，仅传播真值没有告警，加入形状与成员关系后产生一条。该实验不依赖主程序的复核模块。

去掉 `--export` 后，脚本直接运行原型并将逐题结果打印到终端。仅用 Lean 时分析 17 题，加入 Mathlib 后分析 23 题。两次都只在第 12 题发现 1 处冗余。主程序的结果见[公开案例记录](../docs/评测/公开案例.json)。

```powershell
python -X utf8 experiments/clever/check_clever.py $lean --archive clever.zip
python -X utf8 experiments/clever/check_clever.py $lean --archive clever.zip --mathlib $lib
```

## Erdos830 的恒值与修订对照

下面两步分别检查同名声明的两个版本，必须在独立的 Lean 进程中运行。`--decl` 让复核模块直接生成该定义的全部全局目标，适用于这里超出标量摘要范围的实数签名。

```powershell
$lib = (Resolve-Path ../mathlib4).Path
$paths = @("$lib/.lake/build/lib/lean") + @((Get-ChildItem -Directory "$lib/.lake/packages").FullName | ForEach-Object { "$_/.lake/build/lib/lean" })
$previous = $env:LEAN_PATH
try {
    $env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
    python -m smt_route.audit --lean $lean --file experiments/erdos830/Old.lean --decl Erdos830.A --verify
    & $lean experiments/erdos830/Fixed.lean
} finally {
    $env:LEAN_PATH = $previous
}
```

旧版的恒值和参数独立性目标均通过 Lean 复核，指向同一处自然数除法。修订版的手写定理 `fixedDiff` 证明 `A 0 ≠ A 284`，使用了亲和数对 220 与 284。
