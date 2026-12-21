# SA Lean · 检查 Lean 4 规格能否排除错误答案

**三角形的底是 5，高是 3。明明面积是 7.5，为什么一个永远返回 0 的程序也能通过正确性证明？**

在 [CLEVER 第 45 题](https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_45.lean#L3-L29)的 Lean 规格中，少了一对括号，导致底不为零时根本不会检查面积公式。Lean 可以证明程序满足写下的条件，即使这些条件漏掉了题目的关键要求。

**SA Lean 是一个面向 Lean 4 的静态分析工具。** 它读取 `.lean` 文件，检查规格（specification，即判断程序输出是否合格的条件）和普通函数定义。它能指出哪些条件永远不起作用、哪些参数改变了也不影响结果，还能尝试找出同一输入下两个都能通过检查的答案。

[课程报告](docs/课程项目报告.md) · [六个公开案例](docs/课程项目报告.md#43-公开案例与对照) · [运行指南](docs/审计命令.md) · [代码导读](smt_route/README.md) · [示例报告](docs/示例报告/report.md)

## 跑一遍三角形示例

在仓库根目录使用 Python 3.10+ 和 [Lean 4.24.0](lean-toolchain)。这个例子只用标准库，无需 Mathlib 或 Z3。请只分析可信源码，Lean 在编译和求值时可以执行代码。

```sh
python -m smt_route.audit --file examples/Triangle.lean
```

[示例源码](examples/Triangle.lean)把原题简化为两个条件。`a` 是底，`h` 是高，`r` 是程序返回的面积。`→` 表示“如果……那么……”，`∧` 表示“并且”。

```lean
-- 原规格
a = 0 → r = 0 ∧ (a ≠ 0 → (2 * r) / a = h)

-- 加上括号后，两种情况各自约束面积
(a = 0 → r = 0) ∧ (a ≠ 0 → (2 * r) / a = h)
```

打开终端给出的 `report.html`。两个定义共触发 **2 条告警**，都在 `Triangle.original` 上。

- **蕴含前提矛盾**　进入第二条公式前已经假定 `a = 0`，此时 `a ≠ 0` 不可能成立。
- **冗余合取项**　删掉包含高度 `h` 的整条公式，规格的真假也不会改变。底为 5 时，原条件对任意面积都成立。

切到“全部定义”查看 `Triangle.corrected`，本轮没有告警。示例还附有手写的 Lean 证明，确认恒零程序对所有输入都满足原规格。对底 5、高 3 的例子，修改后的规格拒绝 `0`，接受 `7.5`。

## 六个公开案例

| 参考规格 | 题意和实际检查之间的差距 | 如何确认 |
| --- | --- | --- |
| [CLEVER 72](experiments/public-review/clever/WillFly.lean#L25-L60) | 原实现有完整的正确性证明，恒返回 `false` 的错误实现也满足同一规格 | 自动找到相反答案，复核两个实现的证明 |
| [CLEVER 85](experiments/public-review/clever/ManualReview.lean#L35-L43) | 求和条件嵌套出错，任意实现都能通过 | 静态告警，人工写出全称证明 |
| [CLEVER 126](experiments/public-review/clever/Automatic126.lean#L3-L9) | 判断列表是否有序的规格恒真 | 工具自动生成证明，Lean 内核核验 |
| [CLEVER 45](experiments/public-review/clever/ManualReview.lean#L20-L33) | 三角形面积恒为零也满足全部要求 | 静态告警，人工证明原规格只检查底为零的情况 |
| [CLEVER 122](experiments/public-review/clever/ManualReview.lean#L115-L123) | 对 `[111]` 的前 1 项中至多两位的数求和，应得 `0`，却没有任何输出能通过 | 工具只报下界冗余，人工发现并证明无解 |
| [VERINA 34](experiments/public-review/verina/ReviewVerina.lean#L20-L25) | 要保序过滤偶数，`#[0,0,2]` 却允许被打乱成 `#[0,2,0]` | 自动找到两份输出，逐一用 Lean 核验 |

四个仓库共扫描 7,896 个定义。对 [22 个候选](experiments/public-review/逐项复核.csv)逐项核对题意，确认 15 份参考规格与题意冲突，其中工具直接定位 10 份，人工另发现 5 份。上表中只有 **CLEVER 122** 属于后者。[完整复核记录](experiments/public-review/README.md)说明了如何排除有意设计、非法输入等情况。

## 检查自己的 Lean 文件

```sh
python -m smt_route.audit --file examples/AuditDemo.lean
python -m smt_route.audit --file examples/AuditDemo.lean --decl AuditDemo.change --output-param AuditDemo.change:result
```

第一条命令扫描文件中的可见、安全的 `def` 和 `abbrev`，把路径换成自己的文件即可。第二条命令只检查 `AuditDemo.change`，并指定 `result` 为输出。

这个例子只要求找零不超过付款额，付款 `1` 时 `0` 和 `1` 都能通过。**是否违反需求，取决于题目是否要求唯一答案。** 有限搜索没有找到第二个答案，也不能证明唯一。

- 运行 `python -m smt_route.audit --demo` 可对照[三组修改前后的定义](docs/审计命令.md#运行完整演示)，包括跨函数抵消的手续费。加 `--verify` 可尝试用 Lean 证明全局性质。
- 从[分析算法](docs/课程项目报告.md#3-分析器如何工作)了解工具如何推断，从[源码分工](smt_route/README.md)定位模块和[回归测试](tests/)。多模块项目、求解器与定理追踪见[运行指南](docs/审计命令.md)。
- 每次运行在 `sa-output/` 下单独保存 `report.html`、`report.md`、`audit.json` 和 `manifest.json`。证据类型与使用限制见[如何读结果](docs/审计命令.md#如何读结果)。
