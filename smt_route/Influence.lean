import Lean

/-!
An interprocedural may-depend analysis over elaborated expressions.
Summaries use *formal parameter indices*, never display names or local Exprs.
The unknown element carries a conservative support set and is not a symbolic
variable: two unknowns with identical support need not denote equal values.
-/
open Lean Meta

namespace SAInfluence

private inductive Op where
  | eq | and | or | neg
  deriving Inhabited, BEq

private inductive Value where
  | affine (offset : Int) (coeffs : Array Int)
  | truth (b : Bool)
  | formal (i : Nat)
  | pred (op : Op) (a b : Value)
  | branch (c t f : Value)
  | unknown (deps : List Nat)
  deriving Inhabited, BEq

private def union (xs ys : List Nat) := (xs ++ ys).eraseDups

private def Value.deps : Value → List Nat
  | .affine _ cs => (List.range cs.size).filter fun i => cs[i]! != 0
  | .truth _ => []
  | .formal i => [i]
  | .pred _ a b => union a.deps b.deps
  | .branch c a b => union c.deps (union a.deps b.deps)
  | .unknown ds => ds

private def Value.exact : Value → Bool
  | .unknown _ => false
  | .pred _ a b => a.exact && b.exact
  | .branch c a b => c.exact && a.exact && b.exact
  | _ => true

private def Value.size : Value → Nat
  | .pred _ a b => 1 + a.size + b.size
  | .branch c a b => 1 + c.size + a.size + b.size
  | _ => 1

private def number (arity : Nat) (n : Int) : Value :=
  .affine n (Array.replicate arity 0)

private def scale (arity : Nat) (k : Int) (a : Value) : Value :=
  if k == 0 then number arity 0 else
  match a with
  | .affine n cs => .affine (k * n) (cs.map (k * ·))
  | _ => .unknown a.deps

private def plus (a b : Value) : Value :=
  match a, b with
  | .affine n cs, .affine m ds => .affine (n + m) (cs.zipWith (· + ·) ds)
  | _, _ => .unknown (union a.deps b.deps)

private def times (arity : Nat) (a b : Value) : Value := Id.run do
  if let .affine n cs := a then
    if cs.all (· == 0) then return scale arity n b
  if let .affine m ds := b then
    if ds.all (· == 0) then return scale arity m a
  return .unknown (union a.deps b.deps)

private def predicate (op : Op) (a b : Value) : Value := Id.run do
  match op, a, b with
  | .eq, .affine n cs, .affine m ds =>
    if cs == ds then return .truth (n == m)
    -- Cancel equal coefficients on both sides. Keep natural-number terms
    -- nonnegative so displayed equality never suggests truncated subtraction.
    let common := cs.zipWith min ds
    let lhs := Value.affine (n - min n m) (cs.zipWith (· - ·) common)
    let rhs := Value.affine (m - min n m) (ds.zipWith (· - ·) common)
    return .pred .eq lhs rhs
  | .eq, .truth x, .truth y => return .truth (x == y)
  | .eq, _, _ => if a.exact && a == b then return .truth true
  | .and, .truth x, v | .and, v, .truth x => return if x then v else .truth false
  | .or, .truth x, v | .or, v, .truth x => return if x then .truth true else v
  | .neg, .truth x, _ => return .truth (!x)
  | _, _, _ => pure ()
  return .pred op a b

private def branch (c a b : Value) : Value :=
  match c with
  | .truth true => a
  | .truth false => b
  | _ => if a.exact && a == b then a else .branch c a b

-- Substitute abstract actuals into a callee's normalized summary. A boolean
-- condition may become constant only in this caller. It stays in the callee.
private def specialize (arity : Nat) (args : Array Value) : Value → Value
  | .formal i => args[i]!
  | .truth b => .truth b
  | .affine n cs => Id.run do
    let mut result := number arity n
    for i in [:cs.size] do
      if cs[i]! != 0 then result := plus result (scale arity cs[i]! args[i]!)
    return result
  | .pred op a b => predicate op (specialize arity args a) (specialize arity args b)
  | .branch c a b => branch (specialize arity args c) (specialize arity args a) (specialize arity args b)
  | .unknown ds => .unknown (ds.flatMap (fun i => args[i]!.deps)).eraseDups

private def describe (names : Array String) : Value → String
  | .truth b => if b then "True" else "False"
  | .formal i => names[i]!
  | .affine k cs => Id.run do
    let mut terms := #[]
    for i in [:cs.size] do
      let c := cs[i]!
      if c != 0 then terms := terms.push (if c == 1 then names[i]! else if c == -1 then
        s!"-{names[i]!}" else s!"{c} * {names[i]!}")
    if k != 0 || terms.isEmpty then terms := terms.push (toString k)
    return (String.intercalate " + " terms.toList).replace " + -" " - "
  | .pred .neg a _ => s!"¬({describe names a})"
  | .pred op a b =>
    let sym := match op with | .eq => "=" | .and => "∧" | .or => "∨" | .neg => "¬"
    s!"({describe names a} {sym} {describe names b})"
  | .branch c a b => s!"if {describe names c} then {describe names a} else {describe names b}"
  | .unknown ds => "未知[" ++ String.intercalate ", " (ds.map fun i => names[i]!) ++ "]"

private structure Summary where
  names : Array String
  used : List Nat
  value : Value
  expression : String
  isProp : Bool

private structure State where
  cache : NameMap Summary := {}
  nodes : Nat := 0
  calls : Nat := 0
  hits : Nat := 0
  opaqueNodes : Nat := 0
  traces : Array String := #[]

private def traceStep (ref : IO.Ref State) (step : String) : MetaM Unit := do
  if (← ref.get).traces.size < 16 then
    ref.modify fun s => { s with traces := s.traces.push step }

-- Record the operation at which support shrank, not every ancestor of it.
-- Local simplifications explain a finding only if the root also loses the
-- parameter. E.g. (x - x) + x still depends on x.
private def transfer (ref : IO.Ref State) (xs : Array Expr) (e : Expr)
    (args : List Value) (result : Value) (rule : String) : MetaM Value := do
  if (← ref.get).traces.size < 16 then
    let before := (args.flatMap Value.deps).eraseDups
    let after := result.deps
    if before.any (!after.contains ·) then
      let names ← xs.mapM fun x => do return (← x.fvarId!.getDecl).userName.toString
      traceStep ref s!"{rule}，将 {(← ppExpr e).pretty} 化简为 {describe names result}"
  return result

private def scalar (ty : Expr) : Bool :=
  ty.isConstOf ``Int || ty.isConstOf ``Bool || ty.isConstOf ``Nat || ty == mkSort levelZero

private def occurrences (xs : Array Expr) (e : Expr) : List Nat :=
  (List.range xs.size).filter fun i => e.containsFVar xs[i]!.fvarId!

private def fallback (ref : IO.Ref State) (xs : Array Expr) (e : Expr) : MetaM Value := do
  ref.modify fun s => { s with opaqueNodes := s.opaqueNodes + 1 }
  return .unknown (occurrences xs e)

-- Checking the partially applied operator rules out overloaded arithmetic,
-- including a custom HAdd Int Int Int or OfNat Int instance.
private def builtinOperator (e : Expr) (builtin : Name) (arity : Nat) : MetaM Bool := do
  if e.getAppNumArgs < arity then return false
  let head := e.getBoundedAppFn arity
  return ← isDefEq head (mkConst builtin)

mutual
private partial def summarize (ref : IO.Ref State) (stack : List Name) (decl : Name) :
    MetaM (Option Summary) := do
  if stack.contains decl || stack.length ≥ 8 then return none
  if let some summary := (← ref.get).cache.find? decl then
    ref.modify fun s => { s with hits := s.hits + 1 }
    return some summary
  let some (.defnInfo d) := (← getEnv).find? decl | return none
  unless d.safety == .safe && d.levelParams.isEmpty && !d.value.hasMVar do return none
  lambdaTelescope d.value fun xs body => do
    if xs.isEmpty || xs.size > 32 then return none
    let resultTy ← inferType body
    unless scalar resultTy do return none
    let mut names := #[]
    for x in xs do
      let localDecl ← x.fvarId!.getDecl
      if !scalar localDecl.type || localDecl.binderInfo == .instImplicit then return none
      names := names.push localDecl.userName.toString
    let val ← visit ref (decl :: stack) xs body 0
    let summary : Summary := {
      names, used := occurrences xs body, value := val
      expression := (← ppExpr body).pretty, isProp := resultTy == mkSort levelZero }
    ref.modify fun s => { s with cache := s.cache.insert decl summary }
    return some summary

private partial def visit (ref : IO.Ref State) (stack : List Name)
    (xs : Array Expr) (expr : Expr) (depth : Nat) : MetaM Value := do
  let e := expr.consumeMData
  if depth > 64 || (← ref.get).nodes ≥ 2048 then return ← fallback ref xs e
  ref.modify fun s => { s with nodes := s.nodes + 1 }
  let n := xs.size
  let recur := fun sub => visit ref stack xs sub (depth + 1)
  if let some i := xs.idxOf? e then
    let ty ← inferType e
    if ty.isConstOf ``Int || ty.isConstOf ``Nat then
      return .affine 0 ((Array.replicate n 0).set! i 1)
    return .formal i
  if let .letE _ _ v body _ := e then return ← recur (body.instantiate1 v)
  -- Let expansion can put a local lambda (or another let) in function
  -- position. Substitute the actual arguments without unfolding constants.
  -- Re-enter visit so nested redexes consume the same depth and node budget.
  if e.isApp then
    let fn := e.getAppFn.consumeMData
    if fn.isLambda || fn.isLet then
      traceStep ref "在当前调用点将实参代入局部函数"
      return ← recur (fn.betaRev e.getAppRevArgs (useZeta := true))
  let (name, args) := e.getAppFnArgs
  if e.isConstOf ``True || e.isConstOf ``Bool.true then return .truth true
  if e.isConstOf ``False || e.isConstOf ``Bool.false then return .truth false
  if let some k := getRawNatValue? e then return number n k
  if name == ``OfNat.ofNat then
    if let some k ← getIntValue? e then
      if ← isDefEq e (mkApp (mkConst ``Int.ofNat) (mkRawNatLit k.toNat)) then return number n k
    if let some k ← getNatValue? e then
      if ← isDefEq e (mkRawNatLit k) then return number n k
    return ← fallback ref xs e
  if name == ``ite && args.size == 5 then
    let c ← recur args[1]!
    let a ← recur args[3]!
    let b ← recur args[4]!
    let rule := match c with | .truth _ => "条件已确定" | _ => "两条分支结果相同"
    return ← transfer ref xs e [c, a, b] (branch c a b) rule
  if name == ``Eq && args.size == 3 && scalar args[0]! then
    let a ← recur args[1]!
    let b ← recur args[2]!
    return ← transfer ref xs e [a, b] (predicate .eq a b) "比较等式两侧"
  if args.size == 2 then
    let isOr := name == ``Or || name == ``Bool.or
    if isOr || name == ``And || name == ``Bool.and then
      let a ← recur args[0]!
      let b ← recur args[1]!
      let result := predicate (if isOr then .or else .and) a b
      return ← transfer ref xs e [a, b] result "传播逻辑常量"
  if (name == ``Not || name == ``Bool.not) && args.size == 1 then
    return predicate .neg (← recur args[0]!) (.truth false)
  if name == ``Neg.neg || name == ``Int.neg then
    if ← builtinOperator e ``Int.neg 1 then return scale n (-1) (← recur args.back!)
    return ← fallback ref xs e
  let op := if [``HAdd.hAdd, ``Int.add, ``Nat.add].contains name then some (``Int.add, ``Nat.add)
    else if [``HSub.hSub, ``Int.sub, ``Nat.sub].contains name then some (``Int.sub, ``Nat.sub)
    else if [``HMul.hMul, ``Int.mul, ``Nat.mul].contains name then some (``Int.mul, ``Nat.mul)
    else none
  if let some (intOp, natOp) := op then
    let natural ← builtinOperator e natOp 2
    unless natural || (← builtinOperator e intOp 2) do return ← fallback ref xs e
    let a ← recur args[args.size - 2]!
    let b ← recur args.back!
    if natural && natOp == ``Nat.sub then
      if a.exact && a == b then
        return ← transfer ref xs e [a, b] (number n 0) "自然数自减"
      -- In particular, (x - y) + y = x need not hold on Nat.
      return ← fallback ref xs e
    let result := if intOp == ``Int.add then plus a b
      else if intOp == ``Int.sub then plus a (scale n (-1) b)
      else times n a b
    return ← transfer ref xs e [a, b] result "合并同类项"
  if e.getAppFn.isConst && !args.isEmpty && args.size ≤ 32 then
    if let some summary ← summarize ref stack name then
      if summary.names.size == args.size then
        let actuals ← args.mapM recur
        ref.modify fun s => { s with calls := s.calls + 1 }
        -- Guard against exponential growth when a summary duplicates a
        -- symbolic boolean argument and callers compose it repeatedly.
        let maxSize := actuals.foldl (fun m v => max m v.size) 1
        if summary.value.size * maxSize > 512 then return ← fallback ref xs e
        traceStep ref s!"代入 {name} 的摘要 {describe summary.names summary.value}"
        let result := specialize n actuals summary.value
        return ← transfer ref xs e actuals.toList result "按形参位置替换实参"
  return ← fallback ref xs e
end

/-- Report sufficient independence conditions for syntactically used arguments.
The analysis does not infer intent or claim that a parameter outside this set
must influence the result. Unsupported signatures produce no findings. -/
def analyze (decl : Name) : MetaM Json := withoutModifyingState do
  let ref ← IO.mkRef ({} : State)
  let summary? ← summarize ref [] decl
  let s ← ref.get
  let mut findings := #[]
  if let some summary := summary? then
    let v := summary.value
    let deps := v.deps
    let observed := describe summary.names v
    let evidence := s.traces.push s!"{decl} 的返回摘要为 {observed}"
    let finding := fun (kind reason : String) (extra : List (String × Json)) =>
      Json.mkObj ([("kind", toJson kind), ("status", toJson "proved"),
        ("expression", toJson summary.expression), ("reason", toJson reason),
        ("path", toJson "body"), ("evidence", toJson evidence)] ++ extra)
    for i in summary.used do
      if !deps.contains i then
        let param := summary.names[i]!
        findings := findings.push (finding "independent"
          s!"参数 {param} 出现在定义体中，但化简后的返回值不再依赖它。"
          [("parameter", toJson param), ("parameter_index", toJson i)])
    if deps.isEmpty && v.exact && !summary.used.isEmpty then
      if summary.isProp then
        if let .truth b := v then
          findings := findings.push (finding (if b then "always_true" else "always_false")
            s!"对任意输入，谓词化简为 {observed}。" [])
      else
        findings := findings.push (finding "constant" s!"对任意输入，返回值化简为 {observed}。" [])
  return Json.mkObj [("findings", toJson findings), ("stats", Json.mkObj [
    ("supported", toJson summary?.isSome), ("nodes", toJson s.nodes),
    ("summaries", toJson s.cache.size), ("summary_hits", toJson s.hits),
    ("calls", toJson s.calls), ("opaque_nodes", toJson s.opaqueNodes)])]

end SAInfluence
