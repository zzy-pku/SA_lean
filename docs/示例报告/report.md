# SA Lean · AuditDemo

分析 13 个定义，得到 11 条提示，0 项执行异常。

告警需要结合需求审阅。静态推断不等于内核证明。冗余项按单独移除分析，多个输出只在要求唯一答案时暴露问题。未告警不能保证正确。

[交互报告](report.html) · [结构化结果](audit.json) · [环境记录](manifest.json)

## ` AuditDemo.longest ` · L9

### 冗余析取项 · 静态推断

该项不可能独自使析取成立，单独移除它不改变真假。

` ∃ x, r = some x ∧ x ∈ xs ∧ ∀ (y : String), y ∈ xs → y.length ≤ x.length `

位置 ` body.lambda.lambda.or.right `

- ` 要求成立 ∃ x, r = some x ∧ x ∈ xs ∧ ∀ (y : String), y ∈ xs → y.length ≤ x.length `
- ` 剩余抽象状态数 1 `
- ` xs 为非空列表 `
- ` r 为 some `
- ` 再要求不成立 r = none ↔ xs.length = 0 `
- ` 剩余抽象状态数 0 `

- ` 子式 33 · 条件细化 29 · 路径分裂 3 `
- ` 该签名未做标量参数摘要 `
- ` 定理陈述引用 AuditDemo.acceptsOutsider · 传递公理 propext `

## ` AuditDemo.longestChecked ` · L13

本轮无告警。

- ` 子式 33 · 条件细化 30 · 路径分裂 2 `
- ` 该签名未做标量参数摘要 `
- ` 定理陈述引用 AuditDemo.rejectsOutsider · 传递公理 propext, Quot.sound `

## ` AuditDemo.lowerBound ` · L24

### 冗余合取项 · 静态推断

另一项成立时该项必成立，单独移除它不改变合取的真假。

` 3 ≤ n `

位置 ` body.lambda.and.right `

- ` 要求成立 8 ≤ n `
- ` 剩余抽象状态数 1 `
- ` n ≥ 8 `
- ` 再要求不成立 3 ≤ n `
- ` 剩余抽象状态数 0 `

- ` 子式 10 · 条件细化 4 · 路径分裂 0 `
- ` 函数摘要 1 · 调用代入 0 · 未知节点 2 `

## ` AuditDemo.emptyGuard ` · L25

### 蕴含前提矛盾 · 静态推断

蕴含前提不可满足，后件无法影响该蕴含的真假。

` n < 3 ∧ 5 ≤ n `

位置 ` body.lambda.premise `

- ` 要求前提成立 n < 3 ∧ 5 ≤ n `
- ` 剩余抽象状态数 0 `

- ` 子式 11 · 条件细化 7 · 路径分裂 0 `
- ` 函数摘要 1 · 调用代入 0 · 未知节点 1 `

## ` AuditDemo.shipping ` · L27

### 不可达分支 · 静态推断

在所列路径前提下，条件不可能成立，该分支不可达。

` 100 `

位置 ` body.lambda.then.then `

- ` 路径前提 weight ≥ 5 `
- ` weight ≥ 5 `
- ` 要求条件成立 weight < 3 `
- ` 剩余抽象状态数 0 `

- ` 子式 17 · 条件细化 4 · 路径分裂 0 `
- ` 函数摘要 1 · 调用代入 0 · 未知节点 2 `

## ` AuditDemo.credit ` · L30

本轮无告警。

- ` 子式 5 · 条件细化 0 · 路径分裂 0 `
- ` 函数摘要 1 · 调用代入 0 · 未知节点 0 `

## ` AuditDemo.debit ` · L31

本轮无告警。

- ` 子式 5 · 条件细化 0 · 路径分裂 0 `
- ` 函数摘要 1 · 调用代入 0 · 未知节点 0 `

## ` AuditDemo.payable ` · L33

### 参数无影响 · Lean 已核验

参数 fee 出现在定义体中，但化简后的返回值不再依赖它。

` AuditDemo.debit (AuditDemo.credit price fee) fee `

位置 ` body `

- ` 代入 AuditDemo.credit 的摘要 price + fee `
- ` 代入 AuditDemo.debit 的摘要 total - fee `
- ` 按形参位置替换实参，将 AuditDemo.debit (AuditDemo.credit price fee) fee 化简为 price `
- ` AuditDemo.payable 的返回摘要为 price `
- ` 复核目标 ∀ (price fee sa_alternative : Int), AuditDemo.payable price fee = AuditDemo.payable price sa_alternative `
- ` 证明文件 verify-0007/proof-002.lean `
- ` 可变输入（按声明顺序）  (0, 0)  /  (0, 1) `

- ` 子式 7 · 条件细化 0 · 路径分裂 0 `
- ` 函数摘要 3 · 调用代入 2 · 未知节点 0 `
- ` independent[1] · valid · lean_kernel · ordinary · verify-0007 `
- ` 核验公理 propext `

## ` AuditDemo.payableChecked ` · L34

本轮无告警。

- ` 子式 10 · 条件细化 0 · 路径分裂 0 `
- ` 函数摘要 3 · 调用代入 2 · 未知节点 0 `

## ` AuditDemo.check ` · L36

### 参数无影响 · Lean 已核验

参数 noise 出现在定义体中，但化简后的返回值不再依赖它。

` mode = 0 ∨ amount + 2 * noise - noise - noise = 7 `

位置 ` body `

- ` 合并同类项，将 amount + 2 * noise - noise - noise 化简为 amount `
- ` AuditDemo.check 的返回摘要为 ((mode = 0) ∨ (amount = 7)) `
- ` 复核目标 ∀ (mode amount noise sa_alternative : Int),   AuditDemo.check mode amount noise ↔ AuditDemo.check mode amount sa_alternative `
- ` 证明文件 verify-0009/proof-004.lean `
- ` 可变输入（按声明顺序）  (0, 0, 0)  /  (0, 0, 1) `

- ` 子式 21 · 条件细化 4 · 路径分裂 0 `
- ` 函数摘要 1 · 调用代入 0 · 未知节点 0 `
- ` independent[2] · valid · lean_kernel · ordinary · verify-0009 `
- ` 核验公理 Classical.choice, propext, Quot.sound `

## ` AuditDemo.bypass ` · L39

### 参数无影响 · Lean 已核验

参数 a 出现在定义体中，但化简后的返回值不再依赖它。

` AuditDemo.check (a + b + (a - b) - 2 * a) (a + b) c `

位置 ` body `

- ` 合并同类项，将 amount + 2 * noise - noise - noise 化简为 amount `
- ` 合并同类项，将 a + b + (a - b) 化简为 2 * a `
- ` 合并同类项，将 a + b + (a - b) - 2 * a 化简为 0 `
- ` 代入 AuditDemo.check 的摘要 ((mode = 0) ∨ (amount = 7)) `
- ` 按形参位置替换实参，将 AuditDemo.check (a + b + (a - b) - 2 * a) (a + b) c 化简为 True `
- ` AuditDemo.bypass 的返回摘要为 True `
- ` 复核目标 ∀ (a b c sa_alternative : Int), AuditDemo.bypass a b c ↔ AuditDemo.bypass sa_alternative b c `
- ` 证明文件 verify-0010/proof-002.lean `
- ` 可变输入（按声明顺序）  (0, 0, 0)  /  (1, 0, 0) `

### 参数无影响 · Lean 已核验

参数 b 出现在定义体中，但化简后的返回值不再依赖它。

` AuditDemo.check (a + b + (a - b) - 2 * a) (a + b) c `

位置 ` body `

- ` 合并同类项，将 amount + 2 * noise - noise - noise 化简为 amount `
- ` 合并同类项，将 a + b + (a - b) 化简为 2 * a `
- ` 合并同类项，将 a + b + (a - b) - 2 * a 化简为 0 `
- ` 代入 AuditDemo.check 的摘要 ((mode = 0) ∨ (amount = 7)) `
- ` 按形参位置替换实参，将 AuditDemo.check (a + b + (a - b) - 2 * a) (a + b) c 化简为 True `
- ` AuditDemo.bypass 的返回摘要为 True `
- ` 复核目标 ∀ (a b c sa_alternative : Int), AuditDemo.bypass a b c ↔ AuditDemo.bypass a sa_alternative c `
- ` 证明文件 verify-0010/proof-003.lean `
- ` 可变输入（按声明顺序）  (0, 0, 0)  /  (0, 1, 0) `

### 参数无影响 · Lean 已核验

参数 c 出现在定义体中，但化简后的返回值不再依赖它。

` AuditDemo.check (a + b + (a - b) - 2 * a) (a + b) c `

位置 ` body `

- ` 合并同类项，将 amount + 2 * noise - noise - noise 化简为 amount `
- ` 合并同类项，将 a + b + (a - b) 化简为 2 * a `
- ` 合并同类项，将 a + b + (a - b) - 2 * a 化简为 0 `
- ` 代入 AuditDemo.check 的摘要 ((mode = 0) ∨ (amount = 7)) `
- ` 按形参位置替换实参，将 AuditDemo.check (a + b + (a - b) - 2 * a) (a + b) c 化简为 True `
- ` AuditDemo.bypass 的返回摘要为 True `
- ` 复核目标 ∀ (a b c sa_alternative : Int), AuditDemo.bypass a b c ↔ AuditDemo.bypass a b sa_alternative `
- ` 证明文件 verify-0010/proof-004.lean `
- ` 可变输入（按声明顺序）  (0, 0, 0)  /  (0, 0, 1) `

### 谓词恒真 · Lean 已核验

对任意输入，谓词化简为 True。

` AuditDemo.check (a + b + (a - b) - 2 * a) (a + b) c `

位置 ` body `

- ` 合并同类项，将 amount + 2 * noise - noise - noise 化简为 amount `
- ` 合并同类项，将 a + b + (a - b) 化简为 2 * a `
- ` 合并同类项，将 a + b + (a - b) - 2 * a 化简为 0 `
- ` 代入 AuditDemo.check 的摘要 ((mode = 0) ∨ (amount = 7)) `
- ` 按形参位置替换实参，将 AuditDemo.check (a + b + (a - b) - 2 * a) (a + b) c 化简为 True `
- ` AuditDemo.bypass 的返回摘要为 True `
- ` 复核目标 ∀ (a b c : Int), AuditDemo.bypass a b c `
- ` 证明文件 verify-0010/proof-000.lean `

- ` 子式 20 · 条件细化 0 · 路径分裂 0 `
- ` 函数摘要 2 · 调用代入 1 · 未知节点 0 `
- ` always_true · valid · lean_kernel · ordinary · verify-0010 `
- ` 核验公理 propext, Quot.sound `
- ` independent[0] · valid · lean_kernel · ordinary · verify-0010 `
- ` 核验公理 Classical.choice, propext, Quot.sound `
- ` independent[1] · valid · lean_kernel · ordinary · verify-0010 `
- ` 核验公理 Classical.choice, propext, Quot.sound `
- ` independent[2] · valid · lean_kernel · ordinary · verify-0010 `
- ` 核验公理 Classical.choice, propext, Quot.sound `

## ` AuditDemo.change ` · L43

### 同一输入有多个输出 · 执行见证

同一组输入存在两个满足原规格的不同输出。若题意允许多解，该行为可符合预期。

` AuditDemo.change `

位置 ` output.result `

- ` 固定输入 paid = 1 `
- ` Lean 执行接受 result = 0 `
- ` Lean 执行接受 result = 1 `

- ` 子式 5 · 条件细化 0 · 路径分裂 0 `
- ` 函数摘要 1 · 调用代入 0 · 未知节点 1 `
- ` 输出搜索 found · 检查 8 组 · output-0011 `

## ` AuditDemo.changeChecked ` · L44

本轮无告警。

- ` 子式 8 · 条件细化 0 · 路径分裂 0 `
- ` 函数摘要 1 · 调用代入 0 · 未知节点 1 `
- ` 输出搜索 unknown · 检查 36 组 · 已检查的样本中未发现多个输出，不能据此推断唯一性。 `
