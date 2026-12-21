# SA Lean

Lean 4 定义与规格分析工具 · [课程项目报告](docs/课程项目报告.md) · [运行指南](docs/审计命令.md) · [代码导读](smt_route/README.md) · [示例报告](docs/示例报告/report.md)

**SA Lean 检查 Lean 4 的 `def` 和 `abbrev`，定位失效参数、冗余条件、矛盾前提和不可达分支。** 对预期只有一个正确答案的程序，还可以执行后置条件，寻找同一输入下两份不同的合格输出。

## 运行演示

需要 Python 3.10+ 和 [Lean 4.24.0](lean-toolchain)。默认演示只用 Python 标准库和 Lean 自带的库。请在仓库根目录运行，只分析可信源码。Lean 的编译与求值可以执行项目代码。

```sh
python -m smt_route.audit --demo
```

Lean 不在 PATH 时，使用 `--lean` 指定可执行文件的完整路径。运行结束后，打开终端打印的 `report.html` 即可离线筛选。也可以直接阅读随包的 [Markdown 报告](docs/示例报告/report.md)，或在本地打开 [HTML 快照](docs/示例报告/report.html)。

**预期结果为 13 个定义，8 个有告警，共 11 条，执行异常为 0。** 在页面选择“全部定义”，搜索下面任意一组名称即可比较原版和对照版。

| 搜索词 | 工具发现了什么 | 改动后的对照 |
| --- | --- | --- |
| `longest` | 输入 `["a","bbb"]` 时，规格接受不在列表里的 `some "xx"`。要求结果来自列表的条件没有起作用 | `longestChecked` 要求非空列表必须检查内容，拒绝该结果 |
| `payable` | `fee` 由一个函数加上，又被另一个函数减掉，最后只剩 `price` | `payableChecked` 保留一次收费 |
| `change` | 付款金额为 1 时，0 和 1 都满足原后置条件 | `changeChecked` 在 36 组样本中没有找到第二种结果 |

[演示源码](examples/AuditDemo.lean)还包含矛盾前提、不可达分支和恒真谓词。以上三组分别展示路径分析、跨函数依赖分析和有界输出搜索。告警是否属于缺陷取决于需求。例如，允许多解的规格可能完全合理。

## 检查自己的定义

```sh
python -m smt_route.audit --file examples/DependencyCase.lean
```

将文件路径换成自己的 Lean 文件。默认扫描本模块中可见且安全的定义。`--decl DependencyCase.gate` 可将范围限定到一个声明。多模块工程和 Lake 构建见[选择分析范围](docs/审计命令.md#选择分析范围)。

| 想做的事 | 使用方法 |
| --- | --- |
| 复核全局性质 | 在演示或扫描命令后加 `--verify`。随包报告使用了此选项，6 个全局目标通过 Lean 核验 |
| 检查输出是否唯一 | 对可执行后置条件追加 `--output-param 声明全名:输出参数名`，查看同一输入下两份合格输出 |
| 从定理追踪定义 | 用 [`smt_route.proofs`](docs/进阶/证明依赖分析.md) 导出依赖图，`--scan-only` 无需求解器 |
| 批量求解或接入 Z3 | 按[进阶指南](docs/进阶/README.md)配置 Lean-blaster 和 Z3 |

每次运行保留 `report.html`、`report.md`、`audit.json` 和 `manifest.json`。**静态告警、执行见证与内核证明的证据强度不同。** 子句诊断来自静态推断，有限枚举没有找到第二个输出时保留未判定。详见[结果解读](docs/审计命令.md#如何读结果)。

## 仓库导航

| 位置 | 用途 |
| --- | --- |
| [smt_route/](smt_route/README.md) | 分析器实现、模块依赖和对应测试 |
| [examples/](examples/) | 演示源码、正反对照及批量输入 |
| [tests/](tests/) | 回归测试、[人工标注](tests/expected_results.json)及两套评测入口 |
| [experiments/](experiments/README.md) | CLEVER、VERINA 和 Erdos830 的独立复现方法，以及[四个公开仓库的扫描与人工复核](experiments/public-review/README.md) |
| [docs/](docs/课程项目报告.md) | 课程报告、[逐项评测](docs/评测/全局性质.csv)、[公开案例证据](docs/评测/公开案例.json)、[进阶说明](docs/进阶/README.md)及[历史记录](docs/历史/README.md) |

运行日志和编译产物写入本地 `sa-output/`，不随源码分发。
