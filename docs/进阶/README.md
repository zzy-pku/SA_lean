# 进阶指南 · 全局求解与定理追踪

[项目首页](../../README.md) · [日常审计](../审计命令.md) · [代码导读](../../smt_route/README.md) · [全局求解实测](全局求解实测.md)

常规扫描使用 `python -m smt_route.audit --demo`。本页说明如何主动生成全局目标、指定外部后端或沿着定理追踪依赖。各入口的退出码和结果字段分别说明。命令从仓库根目录运行，只分析可信项目，输出目录使用新目录或空目录。

| 任务 | 入口 | 先读什么 |
| --- | --- | --- |
| 手动分析一个声明 | [`analyze`](#分析单个定义) | [第一层判定标准](第一层判定标准.md)、[依赖参数比较](依赖类型比较语义.md) |
| 追踪定理用到了哪些定义 | [`proofs`](#从一份证明开始) | [依赖图及调用点](证明依赖分析.md) |
| 列出模块中的候选定义 | [`discover`](#发现模块中的定义) | [公开仓库审计](公开仓库审计.md) |
| 对已有列表求解 | [`batch`](#批量分析) | [输入示例](../../examples/batch_targets.json)、[后端失败后的回退](后端失败测试回退.md) |

## 环境准备

以下版本组合已经过验证。

- Lean `4.24.0`。根目录 `lean-toolchain` 固定该版本。
- [Lean-blaster](https://github.com/input-output-hk/Lean-blaster) 提交 `3b8ad910575c712320565a791a1b244d42859b09`，使用同一 Lean 工具链构建。
- 可执行的 Z3 `5.4.1`。
- Python `3.13`。核心编排器只依赖 Python 标准库。

示例使用 Windows PowerShell。其他平台可按对应的命令调整路径。以下命令会在仓库外创建 Lean-blaster 目录，避免将其源码和构建产物加入本仓库。

```powershell
git clone https://github.com/input-output-hk/Lean-blaster.git ../Lean-blaster
git -C ../Lean-blaster checkout 3b8ad910575c712320565a791a1b244d42859b09
Push-Location ../Lean-blaster
lake build Blaster
Pop-Location
```

需要自行安装 Lean/elan 和 Z3，确保 `lean`、`lake` 与 `z3` 可运行。目标项目、其编译产物和 Lean-blaster 必须使用兼容的 Lean 工具链。本工具不会自动修改目标项目版本。如果 `z3` 不在 PATH，可以通过 `--z3` 指定可执行文件。

## 分析单个定义

以下命令先编译示例模块。

```powershell
Push-Location examples
lean -o DependencyCase.olean DependencyCase.lean
Pop-Location
```

然后分析 `gate`，其中 `--out` 必须是新目录或空目录。

```powershell
python -m smt_route.analyze `
  --lean (Get-Command lean).Source `
  --project . `
  --lean-path examples `
  --module DependencyCase `
  --decl DependencyCase.gate `
  --blaster-path ../Lean-blaster/.lake/build/lib/lean `
  --z3 (Get-Command z3).Source `
  --out sa-output/gate `
  --timeout 60
```

### 源码与构建模式

更换目标时，把 `--module` 和 `--decl` 指向声明的定义模块和全名，`--project` 指向项目根目录，并更换输出目录。以下三种方式按项目情况选择。

| 模式 | 适用场景 | 必须注意 |
|---|---|---|
| 默认读取编译产物 | 已有可用模块，或需分析转入的定义 | 用 `--lean-path` 提供模块和依赖路径，也可使用 `lake env`。工具不检查产物是否与源码一致 |
| `--source-root examples` | 刚修改了单个定义模块 | 只编译该模块，依赖需要预先更新。模块 `Pkg.Example` 对应 `examples/Pkg/Example.lean` |
| `--lake (Get-Command lake).Source` | 需要构建模块及其 Lake 依赖 | 与 `--source-root` 互斥。项目使用自己的配置和缓存，工具不更新包依赖 |

源码模式把产物放在本次输出目录并优先加载。源码在编译期间发生变化、编译失败、产物缺失或目标实际定义在其他模块时，分析停止。`manifest.json` 的 `target_build` 记录源码和产物的 SHA-256 及构建状态。查看 `target-build.log` 排查构建，查看 `goals.json` 和 `manifest.json` 的 `defining_module` 核对实际定义模块。

Lake 模式运行 `lake build +模块名:olean`，核对 Lean 和 Lake 工具链的 Git 哈希后使用 `lake env` 的工作区路径。工具忽略继承的 `LEAN_PATH`，将额外的 `--lean-path` 放在工作区路径之后。日志见 `lake-build.log` 和 `manifest.json`。构建失败或超时会停止分析，`--lake-timeout` 默认 300 秒。分析期间应避免外部修改源码和缓存。

不传 `--blaster-path` 时，仅生成目标并将后端状态记为 `not_run`，进程返回码为 `2`。配置后端时，返回 `0` 只表示最终没有 `error` / `not_run`。其中仍可能有 `unknown`，也可能是后端错误后由具体测试找到了反例。详情以每个结果和 `backend_status` 为准。

## 从一份证明开始

如果只想查看依赖图，使用[扫描命令](证明依赖分析.md#运行)，无需安装求解器。若要一并求解，运行下列命令。工具用 Lean 解析导入，按顺序重编译本地模块，从证明文件提取命名定理，筛出它们用到的定义并调用批量分析。

```powershell
python -m smt_route.proofs --lean (Get-Command lean).Source --project examples --file examples/DependencyCaseProofs.lean --blaster-path ../Lean-blaster/.lake/build/lib/lean --z3 (Get-Command z3).Source --out sa-output/proofs
```

先看 `sa-output/proofs/report.md`。本例由[五个定理](../../examples/DependencyCaseProofs.lean)定位到两个定义，共生成十个目标。

| 定义 | 预期成立的目标 | 如何解读 |
| --- | --- | --- |
| `DependencyCase.gate` | `independent[2]` | `noise` 的系数为零。`mode` 和 `value` 仍会在某些输入上改变真假 |
| `DependencyCase.caller` | `always_true` 和三个独立性目标 | 调用者把 `gate` 的首参固定为零，因此调用者恒真。这个结论只适用于调用者 |

只生成依赖图和声明列表可用 `--scan-only`。用 `--theorem DependencyCase.caller_always_true` 可限定定理。第一层分析省略 `--contexts`。该选项会额外分析定理陈述中的特定调用，这些结果单列。适用范围、Lake 用法和结果解释见 [证明依赖分析](证明依赖分析.md)。

## 发现模块中的定义

先用项目的构建方式编译目标模块，然后从**已有编译产物**生成待审阅列表。例如在仓库根目录编译示例后运行以下命令。

```powershell
python -m smt_route.discover `
  --lean (Get-Command lean).Source `
  --project examples `
  --lean-path examples `
  --module DependencyCase `
  --namespace DependencyCase `
  --out sa-output/discover
```

`discovery.json` 列出候选、排除项和原因。`targets.json` 可在审阅后作为批量分析的 `--targets` 输入。发现范围为指定模块自身的 `def` / `abbrev`。不包括导入模块中的定义、定理或 `opaque`。工具会排除 Lean 标记的私有、内部及部分辅助名称，并记录无法以当前接口表示的名称。`--namespace` 可进一步筛选命名空间。安全性元数据会在候选中标明，unsafe 定义的具体测试回退仍会被禁止。

候选列表**并非手写定义的精确清单**。某些自动生成的定义仍可能进入，部分有效但名称特殊的定义也会被排除。请先检查 `discovery.json` 和 `targets.json`。候选为空时不要直接交给批量入口。发现过程本身不重建模块或检查新鲜度，报告标记 `freshness: not_checked`。Lake 项目应先运行对应模块的 `lake build`，并在 Lake 环境下提供其搜索路径。如果发现后源码再变化，需要重新构建和发现。

## 批量分析

按 [批量输入示例](../../examples/batch_targets.json) 列出要分析的模块和完整声明名，再运行以下命令。

```powershell
python -m smt_route.batch `
  --lean (Get-Command lean).Source `
  --project examples `
  --source-root examples `
  --targets examples/batch_targets.json `
  --blaster-path ../Lean-blaster/.lake/build/lib/lean `
  --z3 (Get-Command z3).Source `
  --out sa-output/batch `
  --jobs 2 `
  --timeout 60
```

也可用 `--lake` 代替 `--source-root`。Lake 模式限定 `--jobs 1`，避免并发构建同一工作区。每个目标有独立目录和运行日志。`batch.json` 按输入顺序列出参数名、结果、来源和未解决原因，并分别统计声明和目标状态。工具检查目标和结果是否一一匹配。缺失结果、进程失败或声明不存在记为 `failed`，不会当作性质为假。声明状态 `complete` 只表示其目标均有 `valid` 或 `falsified` 结果，并不表示所有性质成立。退出码 `0` 表示全部声明已判定，`1` 表示存在执行失败，`2` 表示没有执行失败但存在未解决目标。

`--case-timeout` 设置单声明进程的超时，默认 900 秒。在部分操作系统上，超时终止该进程并不保证其启动的所有子进程同时退出。可以先按上述方式发现单个模块的候选。尚不能自动遍历整个项目，也不能保证候选全部为手写定义。

## 输出和可信边界

本文说明工具产生的语义结论。[人工审计步骤](公开仓库审计.md)另行检查参数是否实际可变、定义用途及相关证明的状态。

输出目录中的 `goals.json`、`results.json` 分别记录生成目标和结果。`query-*.lean`、`query-*.log` 保留后端输入输出，`backend-build.log` 记录结构化适配器的构建结果。若 Lean-blaster 提供 SMT 转储，还会生成以 `(check-sat)` 结尾的 `query-*.smt2` 用于重跑。该文件是基于转储的复现文件。重跑 Lean 查询时需要使用 `manifest.json` 中记录的 `LEAN_PATH`（包括输出目录下的 `build`）及兼容的 Lean-blaster。

`valid` 表示后端报告目标成立。`falsified` 表示后端报告目标不成立，或具体测试发现反例，来源由 `result_source` 区分。两者均没有经过独立 Lean 复核。`unknown`、`error`、`not_run` 分别表示未判定、执行错误和未运行，均不能视作性质为假。如果后端输出格式发生变化，解析可能失败，应检查完整日志。历史输出中的 `confirmed`、`refuted`、`candidate` 使用旧版协议，不与新状态混用。

目标提取也使用每次运行独立的标识和完成标记，检查声明、参数数量、目标种类和重复项。模块初始化日志不会作为目标解析。提取缺项或元数据冲突时停止，不输出分析结论。Lean 导出别名会记录请求名和实际解析的规范声明名，批量汇总也保留二者。

后端适配器直接读取 Lean-blaster 返回的结果，并输出带随机标识的结构化状态。不从路径、错误文字或 SMT 公式中的 `Valid` / `Falsified` 字符串推断结论。状态、进程退出码和 Lean 错误诊断不一致时按 `error` 处理。适配器构建失败也保留为后端错误，并可继续尝试具体测试回退。该适配器依赖前述固定 Lean-blaster 接口，升级时需重新验证。

### 求解和回退顺序

Lean-blaster 的确定结论直接采用，来源为 `backend`。原始状态保存在 `backend_status` 和 `backend_reason`。遇到 `unknown` 或 `error` 时，工具尝试以下步骤。

1. 对含整数闭区间子类型、输入组合最多 1024 个的合格定义，Lean 归约完整输入表，Z3 检查性质的否定。来源为 `finite_smt`，支持 `valid` 和 `falsified`。详见 [日期裁剪案例和支持边界](全局求解实测.md#日期裁剪与有限域求解)。`--no-preprocess` 关闭该步骤。
2. 仍未判定时，默认运行有界具体测试。仅发现反例时更新为 `falsified`，来源为 `concrete_testing`。`--no-test-fallback` 只关闭此步骤。

具体输入生成覆盖基础数值、布尔值、部分函数模板、有限嵌套的容器、部分自定义归纳类型、固定上界或依赖前面自然数参数的 `Fin`。改变上界时可为两侧构造同值且分别合法的索引。详细范围见[后端失败测试回退](后端失败测试回退.md)。有限测试无反例不能证明性质成立。

### 预处理

当目标参数不影响后续参数类型和返回类型时，生成器依次尝试下表中的规则。

| `preprocessing` | 触发条件 |
|---|---|
| `unused_in_elaborated_body` | Lean 展开后的函数体不含该参数 |
| `definitionally_equal_applications` | 固定其他参数，替换该参数所得的两次应用定义相等 |
| `simp_nat_sub_self_unused` | 仅用 `Nat.sub_self` 简化完整函数体后参数消失，且通过下述检查 |

依赖输入和输出另有专门的[观察值比较规则](依赖类型比较语义.md#输出和证据)。

简化规则只接受 Lean 返回了等式证明、且该证明对应原函数体与简化结果的等式并通过 Lean 内核检查的情况。同时检查声明类型与函数体两套参数上下文的对应关系，以及元变量、自由变量、结果类型和其他参数类型中的依赖。定义相等检查和简化均在隔离的 Meta 状态中分别设置 100000 个 Lean 内部 heartbeat。单次检查资源耗尽或发生其他非中断异常时保留原始目标，中断继续传播。整个提取进程若超时仍会停止分析。`goals.json` 保留原始 `goal` 和候选 `solver_goal`，`results.json` 记录 `submitted_goal` 和 `preprocessing_applied`。`--no-preprocess` 将原目标提交后端，但目标生成时仍会计算候选。简化为 `True` 的结果可能由 Lean-blaster 优化阶段直接判定，Z3 不一定被调用。工具不输出 Lean 证明证书，内核对简化等式的检查不是对后端结果的复核。本规则不涵盖其他代数恒等式或任意递归。

当前分析目标限于 `def`/`abbrev`。不支持转义的复杂 Lean 标识符。Lean 目标生成不等同于 SMT 翻译成功，特别是泛型、高阶函数和依赖类型的后端支持尚未保证。尚未提供完整的输入语言支持检查、递归检测、路径解释、跨版本适配或大规模性能保证。

### 生成目标的约定

参数索引按声明中的所有参数从零开始计算，包括隐式参数和实例参数。普通独立性目标固定其他参数，只改变待分析参数。返回 `Prop` 时用 `↔` 比较，其他同类型返回值用命题等式 `=`。一般函数的 `constant` 目标比较任意两组输入的输出。所有输入一起变化，包括类型参数。空输入域会使全称常值性目标空真，因此这不表示一定存在可取到的返回值。

生成器沿函数类型展开参数。对于柯里化形式的函数值返回，后续函数参数也会被纳入参数列表，当前不提供将整个函数值作为最终输出进行比较的选项。

默认 `--comparison-mode semantic` 让两侧各自满足证明前提，并在可识别的 `Fin` 和 `Subtype` 类型变化时按底层值比较。无法安全对齐时保留严格 `HEq` 目标。单声明、批量和证明扫描均可使用 `--comparison-mode strict` 指定旧版约定。类型参数、实例、证明和数据在结果中分别标注。两种模式可能产生不同结论，详见[依赖类型比较语义](依赖类型比较语义.md)。

工具不生成 Lean 证明证书或复核后端模型。后端原始模型可在日志中查看。测试回退会执行独立生成的具体输入，并非对后端模型的复核。

## 测试

[完整回归与静态评测](../审计命令.md#测试与评测)另有说明。下面的 `tests.benchmark` 评测后端最终判定，与 `tests.audit_benchmark` 的静态命中口径分开。

设置 Lean 路径后运行目标生成和测试回退测试。

```powershell
$env:SA_LEAN = (Get-Command lean).Source
python -m unittest tests.test_goals tests.test_fallback -v
```

以下命令同时运行 Lean-blaster/Z3 端到端测试。

```powershell
$env:SA_BLASTER = (Resolve-Path ../Lean-blaster/.lake/build/lib/lean).Path
$env:SA_Z3 = (Get-Command z3).Source
python -m unittest tests.test_goals tests.test_fallback -v
```

没有设置对应环境变量的集成测试会标记为跳过。手写 Z3 对照 `examples/z3_gate_probe.py` 另需安装 `z3-solver` Python 包。

以下命令运行完整人工标注案例。

```powershell
python -m tests.benchmark --lean $env:SA_LEAN --blaster-path $env:SA_BLASTER --z3 $env:SA_Z3 --out sa-output/benchmark --jobs 2
```

`benchmark.json` 将工具的最终结果与人工标注逐目标比较，保留原后端状态和反例来源。`match` / `mismatch` 分别表示一致和冲突，`unresolved` 表示未知、错误或未运行。遗漏目标、重复目标或比较约定改变会作为案例错误，不参与评分。退出码 `0` 表示全部一致，`1` 表示存在冲突或案例错误，`2` 表示无冲突但有未解决目标。

只运行函数结构案例时可附加 `--module StructureCases`。重复该参数可以选择多个模块。结构案例覆盖相同与不同分支、嵌套条件、`let` 算术抵消、`Option` 模式匹配、嵌套调用、结构递归、尾递归和相互递归。所有结论仅以当前测试定义为范围，不代表相应结构的任意程序都可求解。


Lake 集成测试还需将 `SA_LAKE` 指向 Lake 可执行文件，并设置上述 Lean、Lean-blaster 和 Z3 路径。然后运行 `python -m unittest tests.test_lake -v`。
