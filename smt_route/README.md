# 分析器代码导读

[项目首页](../README.md) · [运行指南](../docs/审计命令.md) · [课程报告](../docs/课程项目报告.md) · [进阶命令](../docs/进阶/README.md)

从仓库根目录运行 `python -m smt_route.audit --demo`。包名沿用项目早期的 `smt_route`。默认分析使用 Lean 表达式和 Python 标准库，外部 SMT 求解器是可选依赖。

## 读一次分析

以[演示文件](../examples/AuditDemo.lean)为例，从 `audit.py` 的 `main` 顺序阅读即可。相同名称的 `.lean` 文件负责访问 Lean 环境或执行分析，`.py` 文件负责运行命令、校验返回数据和生成报告。

| 阶段 | 入口与职责 | 可以检查的结果 |
| --- | --- | --- |
| 1 · 选择输入 | [audit.py](audit.py) 的 `cli` 校验模块、声明、输出参数和预算，`prepare` 配置工作目录 | `manifest.json` 记录模块、工具链、构建方式 |
| 2 · 构建模块 | [lean_env.py](lean_env.py) 运行 Lean、检查 Lake 环境。[ProofImports.lean](ProofImports.lean) 解析本地导入并给出构建顺序 | `build/` 及各阶段日志 |
| 3 · 提取定义 | [Audit.lean](Audit.lean) 的 `#sa_audit` 筛选定义、收集形参、行号、公理和本模块定理引用，并分别调用两个静态分析器 | `scan.log` 保存原始响应，`parse_scan` 校验协议 |
| 4 · 选择复核 | `audit.py` 的 `check_definitions` 按声明调度输出搜索和全局复核，记录局部错误 | 按需创建 `output-*/`、`verify-*/` |
| 5 · 输出报告 | [audit_report.py](audit_report.py) 将同一份结果渲染成 Markdown 和 [HTML](report.html) | `audit.json`、`report.md`、`report.html` |

端到端行为和输入协议见 [test_audit.py](../tests/test_audit.py)。修改报告布局时编辑 [HTML 模板](report.html)，随包的 [示例报告](../docs/示例报告/report.html) 是一次运行的静态快照。

## 修改某类分析

| 关注点 | 从哪里读 | 对照与回归 |
| --- | --- | --- |
| 子句冗余、不可达分支 | [Clauses.lean](Clauses.lean) 的 `visit` 遍历表达式，`refine` 收紧事实，`checkPair` 分别尝试删除左右项 | `longest`、`shipping` · [test_clauses.py](../tests/test_clauses.py) |
| 参数依赖、恒值 | [Influence.lean](Influence.lean) 的 `summarize` 缓存形参摘要，`visit` 计算返回值的可能依赖。[Audit.lean](Audit.lean) 的 `influenceWithReduction` 补做受限化简 | `payable`、`bypass` · [test_influence.py](../tests/test_influence.py) |
| 同一输入的多个输出 | [ambiguity.py](ambiguity.py) 生成并校验查询，[Ambiguity.lean](Ambiguity.lean) 生成样本、检查证明前提并执行后置条件 | [AmbiguityCases.lean](../examples/AmbiguityCases.lean) · [test_ambiguity.py](../tests/test_ambiguity.py) |
| 全局性质与复核 | [Goals.lean](Goals.lean) 构造比较目标，[goal_protocol.py](goal_protocol.py) 校验目标流，[recheck.py](recheck.py) 检查证明、公理、反例或外部后端结果 | [test_extraction.py](../tests/test_extraction.py) · [test_goals.py](../tests/test_goals.py) · [test_comparisons.py](../tests/test_comparisons.py) |
| 预处理和构建 | 受限定义相等与自减规则在 [Goals.lean](Goals.lean)，进程和 Lake 路径管理在 [lean_env.py](lean_env.py) | [test_defeq.py](../tests/test_defeq.py) · [test_simp_preprocess.py](../tests/test_simp_preprocess.py) · [test_lake.py](../tests/test_lake.py) |

`audit.json` 的 `definitions` 每行代表一个定义。`clauses` 和 `influence` 分别记录子句与全局性质，`ambiguity` 只在指定输出时出现。`verification` 保存逐目标复核结果。`status` 表示当前证据，`engine_status` 保留最初的判断来源。计数时要先选定是按定义、目标还是告警统计。

## 进阶入口如何协作

这些命令可以独立使用。默认 `audit` 无需先运行它们。

| 命令 | 输入、输出与对应模块 | 回归 |
| --- | --- | --- |
| `discover` | [discover.py](discover.py) 与 [Discover.lean](Discover.lean) 从已有模块筛选候选定义，导出 `targets.json` | [test_discover.py](../tests/test_discover.py) |
| `proofs` | [proofs.py](proofs.py) 与 [Proofs.lean](Proofs.lean) 从命名定理追踪依赖，可把目标交给批量入口。[proof_report.py](proof_report.py) 按定理汇总 | [test_proofs.py](../tests/test_proofs.py) |
| `batch` | [batch.py](batch.py) 读取目标列表，逐声明运行 `analyze`，按输入顺序汇总 | [test_batch.py](../tests/test_batch.py) |
| `analyze` | [analyze.py](analyze.py) 为一个声明生成全局目标，按配置调度后端。`audit --blaster-path` 也调用此入口 | [test_goals.py](../tests/test_goals.py) |

后端按以下顺序处理未决目标。

1. [Backend.lean](Backend.lean) 调用 Lean-blaster，[backend.py](backend.py) 校验求解状态和日志。见 [test_backend.py](../tests/test_backend.py)。
2. 对支持的完整有限域，[Finite.lean](Finite.lean) 构造取值表，[finite.py](finite.py) 用 Z3 和逐行计算交叉核对。见 [test_finite.py](../tests/test_finite.py)。
3. [testing.py](testing.py) 在有界样本中寻找反例，也供内核复核失败时使用。未找到反例不产生全称结论。见 [test_fallback.py](../tests/test_fallback.py)。

## 选择评测入口

两个程序共用 [expected_results.json](../tests/expected_results.json)，但回答的问题不同。

- [tests.audit_benchmark](../tests/audit_benchmark.py) 只统计 `audit` 的声明级静态告警。输出 `scores.json` 和 `全局性质.csv`。课程报告的 147 项对照来自这里。
- [tests.benchmark](../tests/benchmark.py) 比较外部后端和回退后的最终判定，输出 `benchmark.json`。详见[后端测试](../docs/进阶/README.md#测试)。
- [公开实验](../experiments/README.md) 分别复现特定规格或历史问题，未混入上述标注集。
