import Lean

/-!
Intra-definition analysis of Lean logical clauses. A state over-approximates
the inputs still possible on one path. Only an empty union of states excludes
a path. Findings are static diagnostics, not kernel proof certificates.
-/

open Lean Meta

namespace SAClauses

private structure Bounds where
  lo : Option Int := none
  hi : Option Int := none
  excluded : List Int := []
  deriving Inhabited

private structure Facts where
  truth : List (Expr × Bool) := []
  -- For Option, true means none. For List, true means nil.
  empty : List (Expr × Bool) := []
  ranges : List (Expr × Bounds) := []
  deriving Inhabited

private abbrev States := List Facts

private structure Analysis where
  findings : Array Json := #[]
  -- Scoped while descending into a local definition or one beta reduction.
  bindings : List (Name × Expr) := []
  uses : List String := []
  visited : Nat := 0
  refinements : Nat := 0
  splits : Nat := 0
  budgetHits : Nat := 0
  maxStates : Nat := 1
  deriving Inhabited

private abbrev ScanM := StateT Analysis MetaM

private def budgetHit : ScanM Unit :=
  modify fun s => { s with budgetHits := s.budgetHits + 1 }

/-- Widen to the incoming states if splitting would exceed our budget. -/
private def alternatives (incoming : States) (left right : ScanM States) : ScanM States := do
  modify fun s => { s with splits := s.splits + 1 }
  let ss := (← left) ++ (← right)
  if ss.length > 32 then
    budgetHit
    return incoming
  modify fun s => { s with maxStates := max s.maxStates ss.length }
  return ss

private def remember (ss : States) (e : Expr) (value : Bool) : States :=
  ss.filterMap fun s => match s.truth.lookup e with
    | none => some { s with truth := (e, value) :: s.truth }
    | some v => if v == value then some s else none

private def shape (ss : States) (e : Expr) (empty : Bool) : States := Id.run do
  let e := e.consumeMData
  if e.isAppOfArity ``Option.none 1 || e.isAppOfArity ``List.nil 1 then
    return if empty then ss else []
  if e.isAppOfArity ``Option.some 2 || e.isAppOfArity ``List.cons 3 then
    return if empty then [] else ss
  return ss.filterMap fun s => match s.empty.lookup e with
    | none => some { s with empty := (e, empty) :: s.empty }
    | some v => if v == empty then some s else none

private def Bounds.intersect (a b : Bounds) : Bounds :=
  { lo := match a.lo, b.lo with
          | some x, some y => some (max x y)
          | x, y => x <|> y
    hi := match a.hi, b.hi with
          | some x, some y => some (min x y)
          | x, y => x <|> y
    excluded := a.excluded ++ b.excluded }

private def Bounds.inconsistent (r : Bounds) : Bool :=
  match r.lo, r.hi with
  | some a, some b =>
    -- Compare cardinalities instead of enumerating a potentially huge interval.
    let width := (b - a + 1).toNat
    width == 0 || (width ≤ r.excluded.length &&
      (r.excluded.filter fun v => a ≤ v && v ≤ b).eraseDups.length == width)
  | _, _ => false

-- A custom OfNat or Neg instance can change the meaning of a numeral.
-- Trust a proposed constant only after checking it against the builtin literal.
private def number? (e : Expr) (nat : Bool) : MetaM (Option Int) := do
  if e.hasFVar || e.hasMVar then return none
  let some n ← (if nat then do return (← getNatValue? e).map Int.ofNat else getIntValue? e)
    | return none
  let lit := if nat then mkNatLit n.toNat else mkIntLit n
  match Lean.Kernel.isDefEq (← getEnv) {} e lit with
  | .ok true => return some n
  | _ => return none

private def restrict (ss : States) (e : Expr) (nat : Bool) (b : Bounds) : MetaM States := do
  let e := e.consumeMData
  let mut b := if nat then b.intersect { lo := some 0 } else b
  if let some n ← number? e nat then
    b := b.intersect { lo := some n, hi := some n }
  let out := ss.filterMap fun s =>
    let r := ((s.ranges.lookup e).getD {}).intersect b
    if r.inconsistent then none else
      some { s with ranges := (e, r) :: s.ranges.filter (·.1 != e) }
  if !e.isAppOfArity ``List.length 2 then return out
  -- Relate bounds on a length to shape facts, including membership.
  return out.flatMap fun s =>
    let r := (s.ranges.lookup e).getD {}
    if r.hi == some 0 then shape [s] e.appArg! true
    else if r.lo.any (· > 0) || r.excluded.contains 0 then shape [s] e.appArg! false
    else [s]

private def equalTo (ss : States) (a b ty : Expr) (want : Bool) : MetaM States := do
  if b.isConstOf ``Bool.true || b.isConstOf ``Bool.false then
    let flag := b.isConstOf ``Bool.true == want
    let (a, flag) := if a.isAppOfArity ``Bool.not 1 then (a.appArg!, !flag) else (a, flag)
    if a.isConstOf ``Bool.true || a.isConstOf ``Bool.false then
      return if a.isConstOf ``Bool.true == flag then ss else []
    if a.isAppOfArity ``List.isEmpty 2 || a.isAppOfArity ``Option.isNone 2 then
      return shape ss a.appArg! flag
    if a.isAppOfArity ``Option.isSome 2 then return shape ss a.appArg! (!flag)
  if b.isAppOfArity ``Option.none 1 || b.isAppOfArity ``List.nil 1 then
    return shape ss a want
  -- x ≠ some y does not imply x = none, and a list unequal to one cons
  -- may still be nonempty.
  if want && (b.isAppOfArity ``Option.some 2 || b.isAppOfArity ``List.cons 3) then
    return shape ss a false
  if ty.isConstOf ``Nat || ty.isConstOf ``Int then
    let nat := ty.isConstOf ``Nat
    if let some n ← number? b nat then
      return ← restrict ss a nat (if want then { lo := some n, hi := some n }
                                  else { excluded := [n] })
  return ss

private def compareTo (ss : States) (e : Expr) (want : Bool) : MetaM States := do
  let args := e.getAppArgs
  let strict := e.isAppOf ``LT.lt || e.isAppOf ``GT.gt
  let rev := e.isAppOf ``GE.ge || e.isAppOf ``GT.gt
  let nat := args[0]!.isConstOf ``Nat
  if !nat && !args[0]!.isConstOf ``Int then return ss
  let inst := if nat then (if strict then ``instLTNat else ``instLENat)
              else (if strict then ``Int.instLTInt else ``Int.instLEInt)
  unless args[1]!.isConstOf inst do return ss
  -- Normalize the requested truth value to a ≤ b or a < b.
  let (a, b) := if rev == want then (args[3]!, args[2]!) else (args[2]!, args[3]!)
  let step : Int := if strict == want then 1 else 0
  if a == b then return if step == 1 then [] else ss
  if let some n ← number? b nat then
    return ← restrict ss a nat { hi := some (n - step) }
  if let some n ← number? a nat then
    return ← restrict ss b nat { lo := some (n + step) }
  return ss

private def forget (s : Facts) (x : Expr) : Facts :=
  { truth := s.truth.filter fun (k, _) => !k.containsFVar x.fvarId!
    empty := s.empty.filter fun (k, _) => !k.containsFVar x.fvarId!
    ranges := s.ranges.filter fun (k, _) => !k.containsFVar x.fvarId! }

/-- Propagate the necessary conditions for a requested truth value. Unknown
    operations only correlate repeated occurrences of the same proposition. -/
private def refine (e : Expr) (want : Bool) (ss : States) (fuel : Nat := 24) : ScanM States := do
  if ss.isEmpty then return []
  match fuel with
  | 0 => budgetHit; return ss
  | k+1 =>
    if (← get).refinements >= 12000 then
      budgetHit
      return ss
    modify fun s => { s with refinements := s.refinements + 1 }
    let e := e.consumeMData.headBeta.consumeMData
    if e.isLet then return ← refine (e.letBody!.instantiate1 e.letValue!) want ss k
    if e.isConstOf ``False then return if want then [] else ss
    if e.isConstOf ``True then return if want then ss else []
    if e.isAppOfArity ``Not 1 then return ← refine e.appArg! (!want) ss k
    if e.isAppOfArity ``Ne 3 then
      return ← refine (mkAppN (mkConst ``Eq e.getAppFn.constLevels!) e.getAppArgs) (!want) ss k
    let ss := remember ss e want
    if ss.isEmpty then return []
    if e.isAppOfArity ``Eq 3 then
      let a := e.appFn!.appArg!.consumeMData
      let b := e.appArg!.consumeMData
      let ty := e.getAppArgs[0]!
      if a == b then return if want then ss else []
      return ← equalTo (← equalTo ss a b ty want) b a ty want
    if e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``GE.ge 4 ||
       e.isAppOfArity ``LT.lt 4 || e.isAppOfArity ``GT.gt 4 then
      return ← compareTo ss e want
    if e.isAppOfArity ``Membership.mem 5 && want then
      let args := e.getAppArgs
      if args[2]!.isAppOfArity ``List.instMembership 1 then
        return shape ss args[3]! false
    if e.isAppOfArity ``Exists 2 && want && e.appArg!.isLambda then
      let p := e.appArg!
      return ← withLocalDeclD p.bindingName! p.bindingDomain! fun x => do
        let out ← refine (p.bindingBody!.instantiate1 x) true ss k
        return out.map (forget · x)
    if e.isForall && e.isArrow then
      let a := e.bindingDomain!
      let b := e.bindingBody!
      unless ← isProp a do return ss
      if want then return ← alternatives ss (refine a false ss k) (refine b true ss k)
      return ← refine b false (← refine a true ss k) k
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
      let (a,b) := (e.appFn!.appArg!, e.appArg!)
      if e.isAppOf ``Iff then
        return ← alternatives ss
          (do refine b want (← refine a true ss k) k)
          (do refine b (!want) (← refine a false ss k) k)
      if want == e.isAppOf ``And then
        return ← refine b want (← refine a want ss k) k
      return ← alternatives ss (refine a want ss k) (refine b want ss k)
    if e.isAppOfArity ``ite 5 then
      let args := e.getAppArgs
      return ← alternatives ss
        (do refine args[3]! want (← refine args[1]! true ss k) k)
        (do refine args[4]! want (← refine args[1]! false ss k) k)
    return ss

-- Bound the expanded tree, not just its depth. Nested let bindings can
-- duplicate a shared term exponentially when rendered as text.
private def remaining (e : Expr) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | k+1 =>
    match e with
    | .app a b | .lam _ a b _ | .forallE _ a b _ =>
      remaining b (remaining a k)
    | .letE _ a v b _ => remaining b (remaining v (remaining a k))
    | .mdata _ a | .proj _ _ a => remaining a k
    | _ => k
termination_by e

private def pretty (e : Expr) (limit := 1024) : MetaM String := do
  if remaining e limit == 0 then return "⟨较长子式，已省略⟩"
  return (← ppExpr e).pretty 100

private def useSite (e : Expr) (bindings : List (Name × Expr)) : MetaM String := do
  let fn := e.getAppFn.consumeMData
  let names := (bindings.filter (fun (_, rhs) => rhs == fn)).map (fun p => p.1.toString)
  let label := if names.isEmpty then "λ" else String.intercalate "/" names
  let mut params := fn
  let mut pairs := #[]
  for arg in e.getAppArgs.take 6 do
    if !params.isLambda then break
    pairs := pairs.push s!"{params.bindingName!} := {← pretty arg 64}"
    params := params.bindingBody!.consumeMData
  if pairs.size < e.getAppNumArgs then pairs := pairs.push "…"
  return label ++ "(" ++ String.intercalate ", " pairs.toList ++ ")"

private def describeFacts (ss : States) : MetaM (Array String) := do
  let [s] := ss | return #[]
  let mut text := #[]
  for (x, flag) in s.empty.take 6 do
    let ty ← whnf (← inferType x)
    let shapeText := if ty.isAppOf ``List then (if flag then "为空列表" else "为非空列表")
                     else if flag then "为 none" else "为 some"
    text := text.push s!"{← pretty x} {shapeText}"
  for (x, r) in s.ranges.take 4 do
    let name ← pretty x
    if let some n := r.lo then text := text.push s!"{name} ≥ {n}"
    if let some n := r.hi then text := text.push s!"{name} ≤ {n}"
    for n in r.excluded.take 2 do text := text.push s!"{name} ≠ {n}"
  return text

private abbrev Context := List (Expr × Bool)

private def emit (kind path : String) (expr : Expr) (ctx : Context)
    (reason : String) (evidence : Array String) : ScanM Unit := do
  let state ← get
  if state.findings.size >= 128 then return ← budgetHit
  let mut assumptions : Array String := #[]
  for (p, want) in ctx.reverse do
    let txt ← pretty p
    assumptions := assumptions.push (if want then txt else "¬ (" ++ txt ++ ")")
  let reason := if assumptions.isEmpty then reason else "在所列路径前提下，" ++ reason
  let uses := (state.uses.take 6).reverse.toArray
  let localUse := !uses.isEmpty
  let reason := if localUse then reason ++ " 仅针对展开后的这一次使用，不能据此修改共享定义。" else reason
  let evidence := (uses.map fun u => "局部展开 " ++ u) ++
    (assumptions.map fun a => "路径前提 " ++ a) ++ evidence
  let entry := Json.mkObj [
    ("kind", toJson kind), ("path", toJson path), ("expression", toJson (← pretty expr)),
    ("status", toJson "candidate"), ("reason", toJson reason),
    ("assumptions", toJson assumptions), ("evidence", toJson evidence),
    ("instantiations", toJson uses),
    ("scope", toJson (if localUse then "expanded_use" else if ctx.isEmpty then "expression" else "path"))]
  modify fun s => { s with findings := s.findings.push entry }

/-- Each test considers only one deletion. Do not remove both sides together
    when they are equivalent. A sibling is never assumed when visiting the
    interior of the other clause. -/
private def checkPair (a b : Expr) (disj : Bool) (ss : States) (ctx : Context)
    (path : String) : ScanM Unit := do
  for (side, drop, keep) in [("left", a, b), ("right", b, a)] do
    -- OR: drop ∧ ¬keep. AND: keep ∧ ¬drop.
    let yes := if disj then drop else keep
    let no := if disj then keep else drop
    let before ← refine yes true ss
    let after ← refine no false before
    if after.isEmpty then
      let kind := if disj then "redundant_or" else "redundant_and"
      let reason := if disj then "该项不可能独自使析取成立，单独移除它不改变真假。"
                    else "另一项成立时该项必成立，单独移除它不改变合取的真假。"
      let evidence := #[s!"要求成立 {← pretty yes}", s!"剩余抽象状态数 {before.length}"] ++
                      (← describeFacts before) ++ #[s!"再要求不成立 {← pretty no}", "剩余抽象状态数 0"]
      emit kind (path ++ "." ++ side) drop ctx reason evidence

private partial def visit (e : Expr) (ss : States) (ctx : Context)
    (path : String) (fuel : Nat) : ScanM Unit := do
  if ss.isEmpty then return
  let state ← get
  if fuel == 0 || state.visited >= 2500 || state.findings.size >= 128 then
    budgetHit
    return
  modify fun s => { s with visited := s.visited + 1 }
  let k := fuel - 1
  let e := e.consumeMData
  if e.isHeadBetaTarget false then
    let site ← useSite e state.bindings
    modify fun s => {s with uses := site :: state.uses}
    visit e.headBeta ss ctx path k
    modify fun s => {s with uses := state.uses}
    return
  if e.isLet then
    -- Instantiate local definitions at their actual uses, including let-bound
    -- predicate functions. Unused definitions produce no diagnostic.
    let rhs := e.letValue!.consumeMData
    modify fun s => {s with
      bindings := (e.letName!, rhs) :: state.bindings
      uses := s!"let {e.letName!}" :: state.uses}
    visit (e.letBody!.instantiate1 rhs) ss ctx (path ++ ".let") k
    modify fun s => {s with bindings := state.bindings, uses := state.uses}
    return
  if e.isLambda || e.isForall then
    let domain := e.bindingDomain!
    let proofBinder ← isProp domain
    let implication ← if e.isForall && proofBinder then isProp e else pure false
    if implication then
      visit domain ss ctx (path ++ ".premise") k
    let next ← if proofBinder then refine domain true ss else pure ss
    if next.isEmpty then
      if implication then
        emit "vacuous_implication" (path ++ ".premise") domain ctx
          "蕴含前提不可满足，后件无法影响该蕴含的真假。"
          ((← describeFacts ss) ++ #[s!"要求前提成立 {← pretty domain}", "剩余抽象状态数 0"])
      return
    -- The next binder in a dependent if carries the branch proof again.
    let repeated := match ctx with
      | (p, true) :: _ => domain == p
      | (p, false) :: _ => domain.isAppOfArity ``Not 1 && domain.appArg! == p
      | [] => false
    let ctx' := if proofBinder && !repeated then (domain, true) :: ctx else ctx
    let part := if implication then ".conclusion" else if e.isLambda then ".lambda" else ".forall"
    return ← withLocalDeclD e.bindingName! domain fun x => do
      visit (e.bindingBody!.instantiate1 x) next ctx' (path ++ part) k
  unless e.isApp do return
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
    let (a, b) := (e.appFn!.appArg!, e.appArg!)
    let isOr := e.isAppOf ``Or
    let suffix := if isOr then ".or" else if e.isAppOf ``And then ".and" else ".iff"
    if !e.isAppOf ``Iff then checkPair a b isOr ss ctx (path ++ suffix)
    visit a ss ctx (path ++ suffix ++ ".left") k
    return ← visit b ss ctx (path ++ suffix ++ ".right") k
  if e.isAppOfArity ``Not 1 then return ← visit e.appArg! ss ctx (path ++ ".not") k
  if e.isAppOfArity ``Exists 2 then return ← visit e.appArg! ss ctx (path ++ ".exists") k
  let args := e.getAppArgs
  if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then
    let p := args[1]!
    visit p ss ctx (path ++ ".condition") k
    for (want, side, branch) in [(true, ".then", args[3]!), (false, ".else", args[4]!)] do
      let next ← refine p want ss
      if next.isEmpty then
        let desc := if want then "成立" else "不成立"
        emit "dead_branch" (path ++ side) branch ctx
          s!"条件不可能{desc}，该分支不可达。"
          ((← describeFacts ss) ++ #[s!"要求条件{desc} {← pretty p}", "剩余抽象状态数 0"])
      else
        visit branch next ((p, want) :: ctx) (path ++ side) k
    return
  -- Skip implicit arguments and instance dictionaries. For example, a
  -- Decidable instance often repeats the same syntactic test as an argument.
  let info ← getFunInfoNArgs e.getAppFn args.size
  for i in [:args.size] do
    if let some param := info.paramInfo[i]? then
      unless param.binderInfo.isExplicit do continue
    visit args[i]! ss ctx (path ++ s!".arg[{i}]") k

/-- Inspect one definition body, preserving the original binder scope.
    A nonempty state set does not establish feasibility. -/
def analyze (decl : Name) : MetaM Json := do
  let info ← getConstInfo decl
  let .defnInfo d := info | throwError "expected a definition or abbreviation: {decl}"
  let (_, s) ← (visit d.value [{}] [] "body" 128).run {}
  let stats := Json.mkObj [
    ("visited", toJson s.visited), ("refinements", toJson s.refinements),
    ("splits", toJson s.splits), ("max_states", toJson s.maxStates),
    ("budget_hits", toJson s.budgetHits), ("findings", toJson s.findings.size)]
  return Json.mkObj [("declaration", toJson decl.toString), ("findings", .arr s.findings), ("stats", stats)]

end SAClauses
