# SA Lean

SA Lean 是一个 Lean 4 静态分析工具，用于检查程序规格（specification）和函数定义中的逻辑错误。

## 能检查什么

- **规格恒真或恒假**　所有输出都能通过检查，或所有输出都会被拒绝。
- **冗余条件与不可达分支**　删掉某项检查不影响结果，或前提互相矛盾导致分支永远无法执行。
- **参数失效**　函数使用了某个参数，但改变它始终不影响结果。
- **输出约束不足**　对预期答案唯一的任务，搜索同一输入下两个都满足规格的不同输出。

## 快速使用

安装 Python 3.10+ 和 Lean 4.24.0，在仓库根目录运行以下命令。请只分析可信源码。

```sh
python -m smt_route.audit --demo                          # 运行演示
python -m smt_route.audit --file examples/AuditDemo.lean  # 可换成自己的文件路径
```

打开终端提示的 `report.html` 查看结果。用 `--output-param` 指定输出参数可搜索多个合格答案，加 `--verify` 可尝试用 Lean 证明全局性质。

[运行指南](docs/审计命令.md) · [示例报告](docs/示例报告/report.md) · [课程报告](docs/课程项目报告.md) · [代码导读](smt_route/README.md)

## 公开案例 · CLEVER 126

[CLEVER 第 126 题](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_126.lean#L3-L48)要求判断列表是否有序。对于乱序列表 `[1,3,2,4,5]`，返回 `true` 却能通过检查。

SA Lean 发现排序检查的前提互相矛盾，导致检查永远不会生效。工具[自动生成的 Lean 证明](experiments/public-review/clever/Automatic126.lean#L3-L9)确认，**任意实现对任意列表都满足这份规格**。
