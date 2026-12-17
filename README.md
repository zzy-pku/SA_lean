# SA Lean

面向 Lean 4 函数的语义依赖与退化分析原型。工具生成逐参数独立性目标；谓词生成恒真和恒假目标，一般函数生成常值性目标，并可通过 Lean-blaster 调用 SMT 求解器。

> 当前为研究原型。结论来自后端判断或有界具体执行找到的反例。工具不输出 Lean 证明证书，也不复核后端模型。独立的符号执行和调用路径解释尚未实现。

先看 [当前支持范围与实测结果](docs/当前支持范围与实测结果.md)，了解每种分析能回答什么、如何解读反例，以及哪些目标仍未解决。安装和运行步骤见下文。

## 功能

- 从指定的已编译 Lean 定义生成分析目标。
- 从一份 Lean 证明的命名定理出发，追踪参数类型、前提、结论和证明体中的项目依赖，批量分析并按定理汇总。可选分析陈述中带实际参数和既有前提的谓词调用。
- 可以单独重编译目标模块，或通过 Lake 构建目标及依赖。支持发现单个模块中的候选定义，审阅后批量分析。
- 参数和返回值不限制为基础类型：支持生成多态、隐式参数、高阶参数和依赖类型的 Lean 目标；目标能否被后端翻译和求解另行报告。
- 调用 Lean-blaster 和 Z3，记录工具输出和可复现的 SMT-LIB 查询（如果工具输出查询）。
- 对普通独立性目标尝试识别未使用参数、定义相等的函数应用及可由 `Nat.sub_self` 消去的参数，保留原目标与实际提交目标。
- 报告后端的 `valid`、`falsified`、`unknown` 和错误；保留完整查询及日志。
- 后端返回 `unknown` / `error` 时，尝试有界具体测试寻找反例；后端有结论时直接采用，不运行测试回退。
- 以人工标注的答案为测试基准，统计符合、不符合和未解决的目标。

对于 `examples/DependencyCase.lean` 中的示例，人工标注为 `gate.noise` 无影响、`gate.mode` 和 `gate.value` 有影响；`caller` 恒真且三个参数均无影响。

## 项目结构

```text
smt_route/
  Goals.lean          Lean 元编程：提取参数并生成目标
  Backend.lean        从固定版本 Lean-blaster 获取结构化结果
  backend.py          验证后端状态标记和 Lean 退出状态
  analyze.py          命令行编排和后端调用
  batch.py            多声明分析、独立日志及结果汇总
  Discover.lean       从 Lean 环境中读取模块定义
  discover.py         生成待审阅的批量声明列表
  ProofImports.lean   解析本地源码导入顺序
  Proofs.lean         从 Lean 声明构建依赖图和谓词调用点定义
  proofs.py           证明扫描、构建与批量分析入口
  proof_report.py     按定理汇总依赖路径和证据
  testing.py          后端失败后的有界具体输入生成与执行
examples/
  DependencyCase.lean       主示例
  DependencyCaseProofs.lean 手写 Lean 对照证明
  ProofCases.lean           实参抵消、前提约束和空真案例
  ExtraCase.lean            Nat 和 Bool 对照示例
  FunctionCases.lean        普通函数、泛型和依赖类型示例
  StructureCases.lean       分支、绑定、匹配、调用及递归示例
  RecursiveCases.lean       递归参数依赖与反例
  DefeqCases.lean           定义相等及不透明调用对照
  FallbackCases.lean        测试回退及高阶参数示例
  batch_targets.json        批量分析输入示例
  z3_gate_probe.py          手写 Z3 查询对照，不代表自动翻译
tests/
  test_goals.py       目标生成、标注比较及可选后端集成测试
  test_extraction.py  目标提取协议与别名解析
  test_backend.py     结构化后端结果校验
  test_defeq.py       定义相等预处理及负对照
  test_simp_preprocess.py  自减简化及负对照
  test_fallback.py    输入生成、回退执行及后端状态分离测试
  test_lake.py        Lake 环境、依赖构建与真实后端集成测试
  test_batch.py       批量输出一致性与端到端测试
  test_discover.py    模块定义发现与批量接口测试
  test_proofs.py      证明扫描、依赖图、调用点与报告
  expected_results.json  人工标注的预期结论和理由
  benchmark.py        全部标注案例的端到端运行与比较
docs/                 设计和实验记录
```

## 环境准备

已验证组合：

- Lean `4.24.0`；根目录 `lean-toolchain` 固定该版本。
- [Lean-blaster](https://github.com/input-output-hk/Lean-blaster) 提交 `3b8ad910575c712320565a791a1b244d42859b09`，使用同一 Lean 工具链构建。
- 可执行的 Z3 `5.4.1`。
- Python `3.13`；核心编排器只依赖 Python 标准库。

示例使用 Windows PowerShell；其他平台可按对应的命令调整路径。以下命令会在仓库外创建 Lean-blaster 目录，避免将其源码和构建产物加入本仓库：

```powershell
git clone https://github.com/input-output-hk/Lean-blaster.git ../Lean-blaster
git -C ../Lean-blaster checkout 3b8ad910575c712320565a791a1b244d42859b09
Push-Location ../Lean-blaster
lake build Blaster
Pop-Location
```

需要自行安装 Lean/elan 和 Z3，确保 `lean`、`lake` 与 `z3` 可运行。目标项目、其编译产物和 Lean-blaster 必须使用兼容的 Lean 工具链；本工具不会自动修改目标项目版本。如果 `z3` 不在 PATH，可以通过 `--z3` 指定可执行文件。

## 运行示例

在仓库根目录先编译示例模块：

```powershell
Push-Location examples
lean -o DependencyCase.olean DependencyCase.lean
Pop-Location
```

然后分析 `gate`，其中 `--out` 必须是新目录或空目录：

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

可增加 `--source-root examples`：工具先从该目录下与 `--module` 对应的 `.lean` 文件编译目标模块，编译产物放在输出目录并优先用于分析，不覆盖项目已有产物。例如模块 `Pkg.Example` 对应 `examples/Pkg/Example.lean`。`manifest.json` 的 `target_build` 记录源码和产物的 SHA-256 及构建状态，`target-build.log` 保存构建日志。源码在编译期间发生变化、编译失败或产物缺失时停止分析。工具会核查声明实际所属的模块；若它由其他模块转入，会停止并要求改用定义所在模块，避免把重编译转入模块误认为重编译了定义。`goals.json` 和 `manifest.json` 的 `defining_module` 记录实际定义模块；默认的已有产物模式仍可分析转入的定义。此选项只重新编译目标模块，不重建或验证它的依赖；请先用项目构建系统更新依赖。没有指定该选项时分析已有编译产物，工具不检查它是否与源码一致。

将 `--decl` 改为 `DependencyCase.caller`，并使用另一个输出目录，可分析调用方。分析其他项目时，`--project` 指向其项目根，`--module` 和 `--decl` 指向目标，`--lean-path` 应包含已构建模块和所需依赖；也可在适当的 `lake env` 中提供项目环境。

对于 Lake 项目，也可在分析命令中提供 `--lake (Get-Command lake).Source`。工具先调用 `lake build +模块名:olean` 构建目标模块及 Lake 管理的依赖，再采用 `lake env` 的工作区搜索路径；它会检查传入的 Lean 与 Lake 的工具链 Git 哈希一致。Lake 模式忽略继承的 `LEAN_PATH`，避免旧产物抢先被加载；必要的额外搜索目录仍可通过 `--lean-path` 指定，并排在 Lake 工作区路径之后。构建过程和结果分别记录在 `lake-build.log` 和 `manifest.json`，构建失败或超时会停止分析。`--lake-timeout` 控制构建超时（默认 300 秒），`--lake` 与 `--source-root` 二选一。Lake 使用项目自己的配置和缓存；它不会在此步骤更新包依赖，也不保证分析期间外部构建或源码不会再变化。

不传 `--blaster-path` 时，仅生成目标并将后端状态记为 `not_run`，进程返回码为 `2`。配置后端时，返回 `0` 只表示最终没有 `error` / `not_run`；其中仍可能有 `unknown`，也可能是后端错误后由具体测试找到了反例。详情以每个结果和 `backend_status` 为准。

## 从一份证明开始

在仓库根目录运行下列命令。工具用 Lean 解析导入，按顺序重编译本地模块，从证明文件提取命名定理，筛出它们用到的定义并调用批量分析。

```powershell
python -m smt_route.proofs --lean (Get-Command lean).Source --project examples --file examples/DependencyCaseProofs.lean --blaster-path ../Lean-blaster/.lake/build/lib/lean --z3 (Get-Command z3).Source --out sa-output/proofs
```

先看 `sa-output/proofs/report.md`。只生成依赖图和声明列表可用 `--scan-only`。用 `--theorem DependencyCase.caller_always_true` 可限定定理。增加 `--contexts` 会把陈述中的谓词调用连同实际参数和此前的假设单独分析。适用范围、Lake 用法和结果解释见 [证明依赖分析](docs/证明依赖分析.md)。

## 发现模块中的定义

先用项目的构建方式编译目标模块，然后从**已有编译产物**生成待审阅列表。例如在仓库根目录编译示例后：

```powershell
python -m smt_route.discover `
  --lean (Get-Command lean).Source `
  --project examples `
  --lean-path examples `
  --module DependencyCase `
  --namespace DependencyCase `
  --out sa-output/discover
```

`discovery.json` 列出候选、排除项和原因；`targets.json` 可在审阅后作为批量分析的 `--targets` 输入。发现范围为指定模块自身的 `def` / `abbrev`；不包括导入模块中的定义、定理或 `opaque`。工具会排除 Lean 标记的私有、内部及部分辅助名称，并记录无法以当前接口表示的名称；`--namespace` 可进一步筛选命名空间。安全性元数据会在候选中标明，unsafe 定义的具体测试回退仍会被禁止。

候选列表**并非手写定义的精确清单**：某些自动生成的定义仍可能进入，部分有效但名称特殊的定义也会被排除。请先检查 `discovery.json` 和 `targets.json`；候选为空时不要直接交给批量入口。发现过程本身不重建模块或检查新鲜度，报告标记 `freshness: not_checked`。Lake 项目应先运行对应模块的 `lake build`，并在 Lake 环境下提供其搜索路径；如果发现后源码再变化，需要重新构建和发现。

## 批量分析

按 [批量输入示例](examples/batch_targets.json) 列出要分析的模块和完整声明名，再运行：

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

也可用 `--lake` 代替 `--source-root`；Lake 模式限定 `--jobs 1`，避免并发构建同一工作区。每个目标有独立目录和运行日志；`batch.json` 按输入顺序列出参数名、结果、来源和未解决原因，并分别统计声明和目标状态。工具检查目标和结果是否一一匹配；缺失结果、进程失败或声明不存在记为 `failed`，不会当作性质为假。声明状态 `complete` 只表示其目标均有 `valid` 或 `falsified` 结果，并不表示所有性质成立。退出码 `0` 表示全部声明已判定，`1` 表示存在执行失败，`2` 表示没有执行失败但存在未解决目标。

`--case-timeout` 设置单声明进程的超时，默认 900 秒；在部分操作系统上，超时终止该进程并不保证其启动的所有子进程同时退出。可以先按上述方式发现单个模块的候选；尚不能自动遍历整个项目，也不能保证候选全部为手写定义。

## 输出和可信边界

输出目录中的 `goals.json`、`results.json` 分别记录生成目标和结果；`query-*.lean`、`query-*.log` 保留后端输入输出，`backend-build.log` 记录结构化适配器的构建结果。若 Lean-blaster 提供 SMT 转储，还会生成以 `(check-sat)` 结尾的 `query-*.smt2` 用于重跑；该文件是基于转储的复现文件。重跑 Lean 查询时需要使用 `manifest.json` 中记录的 `LEAN_PATH`（包括输出目录下的 `build`）及兼容的 Lean-blaster。

`valid` 表示后端报告目标成立；`falsified` 表示后端报告目标不成立，或具体测试发现反例，来源由 `result_source` 区分。两者均没有经过独立 Lean 复核。`unknown`、`error`、`not_run` 分别表示未判定、执行错误和未运行，均不能视作性质为假。如果后端输出格式发生变化，解析可能失败，应检查完整日志。历史输出中的 `confirmed`、`refuted`、`candidate` 使用旧版协议，不与新状态混用。

目标提取也使用每次运行独立的标识和完成标记，检查声明、参数数量、目标种类和重复项；模块初始化日志不会作为目标解析。提取缺项或元数据冲突时停止，不输出分析结论。Lean 导出别名会记录请求名和实际解析的规范声明名，批量汇总也保留二者。

后端适配器直接读取 Lean-blaster 返回的结果，并输出带随机标识的结构化状态；不从路径、错误文字或 SMT 公式中的 `Valid` / `Falsified` 字符串推断结论。状态、进程退出码和 Lean 错误诊断不一致时按 `error` 处理。适配器构建失败也保留为后端错误，并可继续尝试具体测试回退；该适配器依赖前述固定 Lean-blaster 接口，升级时需重新验证。

后端结果 `unknown` / `error` 时，默认运行有界具体测试寻找反例；如果找到，顶层状态为 `falsified`，并标记 `result_source: "concrete_testing"`，原后端状态保存在 `backend_status` / `backend_reason`。未找到反例或测试失败时保留原状态；后端 `valid` / `falsified` 则直接采用并标记 `result_source: "backend"`。

具体输入生成覆盖基础数值、布尔值、部分函数模板，有限嵌套的列表、可选值、二元积、可归约类型别名，以及部分枚举、带普通字段的非递归类型和有限深度的直接自递归类型。也可生成固定上界的 `Fin` 值和部分依赖先前 `Nat` 参数的索引。例如 `FunctionCases.dependent (n : Nat) (x : Fin (n + 1))` 可以固定 `n` 改变 `x` 来寻找反例。对 `n` 的独立性需要 `HEq`，回退仍跳过。详细范围见 [后端失败测试回退](docs/后端失败测试回退.md)。目前没有任意类型生成或完整 EGT 能力，有限测试无反例也不能证明性质成立。

普通独立性目标生成时，工具依次尝试三条保守预处理规则：待分析参数未出现在 Lean elaboration 后的函数体中时，标记 `unused_in_elaborated_body`；否则，若固定其他参数时两次函数应用经 Lean 定义相等检查得到相同结果，标记 `definitionally_equal_applications`；再否则，可对完整的内核函数体运行仅含 `Nat.sub_self` 等式规则的 Lean 简化，并在参数消失及安全检查通过时标记 `simp_nat_sub_self_unused`。这三种情况都要求待分析参数不影响后续参数类型和返回类型，不用于依赖类型的异构比较。

简化规则只接受 Lean 返回了等式证明、且该证明对应原函数体与简化结果的等式并通过 Lean 内核检查的情况；同时检查声明类型与函数体两套参数上下文的对应关系，以及元变量、自由变量、结果类型和其他参数类型中的依赖。定义相等检查和简化均在隔离的 Meta 状态中分别设置 100000 个 Lean 内部 heartbeat；单次检查资源耗尽或发生其他非中断异常时保留原始目标，中断继续传播；整个提取进程若超时仍会停止分析。`goals.json` 保留原始 `goal` 和候选 `solver_goal`，`results.json` 记录 `submitted_goal` 和 `preprocessing_applied`；`--no-preprocess` 将原目标提交后端，但目标生成时仍会计算候选。简化为 `True` 的结果可能由 Lean-blaster 优化阶段直接判定，Z3 不一定被调用。工具不输出 Lean 证明证书，内核对简化等式的检查不是对后端结果的复核；本规则不涵盖其他代数恒等式或任意递归。

主要限制：目标必须是 `def`/`abbrev`；不支持转义的复杂 Lean 标识符。Lean 目标生成不等同于 SMT 翻译成功，特别是泛型、高阶函数和依赖类型的后端支持尚未保证。尚未提供完整的输入语言支持检查、递归检测、路径解释、跨版本适配或大规模性能保证。

### 生成目标的约定

参数索引按声明中的所有参数从零开始计算，包括隐式参数和实例参数。普通独立性目标固定其他参数，只改变待分析参数；返回 `Prop` 时用 `↔` 比较，其他同类型返回值用命题等式 `=`。一般函数的 `constant` 目标比较任意两组输入的输出；所有输入一起变化，包括类型参数。空输入域会使全称常值性目标空真，因此这不表示一定存在可取到的返回值。

生成器沿函数类型展开参数；对于柯里化形式的函数值返回，后续函数参数也会被纳入参数列表，当前不提供将整个函数值作为最终输出进行比较的选项。

当变化一个参数会改变后续参数类型或返回类型时，使用两组完整输入，并要求其余参数两两满足异构等式 `HEq`，结论也使用 `HEq`；JSON 的 `comparison` 记为 `heterogeneous_fiberwise`。这是一种固定其他输入的依赖类型约定，可能因其他参数的类型依赖而限制能比较的输入对，不能解释为无条件改变任意参数。`constant` 在两组返回类型不定义相等时也使用 `HEq`，标为 `heterogeneous`。多态目标的 `universe_parameters` 列出需要声明的 universe；调用器自动加入 `universe` 声明。

工具不生成 Lean 证明证书或复核后端模型；后端原始模型可在日志中查看。测试回退会执行独立生成的具体输入，并非对后端模型的复核。

## 测试

设置 Lean 路径后运行目标生成和测试回退测试：

```powershell
$env:SA_LEAN = (Get-Command lean).Source
python -m unittest tests.test_goals tests.test_fallback -v
```

若还要运行实际 Lean-blaster/Z3 的端到端测试：

```powershell
$env:SA_BLASTER = (Resolve-Path ../Lean-blaster/.lake/build/lib/lean).Path
$env:SA_Z3 = (Get-Command z3).Source
python -m unittest tests.test_goals tests.test_fallback -v
```

没有设置对应环境变量的集成测试会标记为跳过。手写 Z3 对照 `examples/z3_gate_probe.py` 另需安装 `z3-solver` Python 包。

运行完整人工标注案例（输出目录必须为新目录或空目录）：

```powershell
python -m tests.benchmark --lean $env:SA_LEAN --blaster-path $env:SA_BLASTER --z3 $env:SA_Z3 --out sa-output/benchmark --jobs 2
```

`benchmark.json` 将工具的最终结果与人工标注逐目标比较，保留原后端状态和反例来源。`match` / `mismatch` 分别表示一致和冲突，`unresolved` 表示未知、错误或未运行。遗漏目标、重复目标或比较约定改变会作为案例错误，不参与评分。退出码 `0` 表示全部一致，`1` 表示存在冲突或案例错误，`2` 表示无冲突但有未解决目标。

只运行函数结构案例时可附加 `--module StructureCases`；重复该参数可以选择多个模块。结构案例覆盖相同与不同分支、嵌套条件、`let` 算术抵消、`Option` 模式匹配、嵌套调用、结构递归、尾递归和相互递归。所有结论仅以当前测试定义为范围，不代表相应结构的任意程序都可求解。

当前可复现的实用性缺口与案例见 [SMT 实用性缺口与案例](docs/SMT实用性缺口与案例.md)。设计背景见 [项目设计文档](docs/项目设计文档.md) 和 [实验设计与暂行约定](docs/实验设计与暂行约定.md)；旧文档中的复核与结果状态约定已被本 README 取代。

Lake 集成测试还需将 `SA_LAKE` 指向 Lake 可执行文件，并设置上述 Lean、Lean-blaster 和 Z3 路径；然后运行 `python -m unittest tests.test_lake -v`。
