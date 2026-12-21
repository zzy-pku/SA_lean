import Lean

open Lean Meta Elab Command

namespace SemanticAnalysis.Finite

-- Closed integer intervals only. The syntactic match proposes endpoints;
-- the kernel checks the entire type, including the relation and both bounds.
private def interval (lo hi : Int) := {v : Int // lo ≤ v ∧ v ≤ hi}

private def checkEq (a b : Expr) : MetaM Unit := do
  if a.hasMVar || b.hasMVar || a.hasFVar || b.hasFVar || a.hasLooseBVars || b.hasLooseBVars then
    throwError "expected closed expressions"
  match Lean.Kernel.isDefEq (← getEnv) {} a b with
  | .ok true => pure ()
  | _ => throwError "kernel reduction mismatch: {a} vs {b}"

private def intValue (e : Expr) : MetaM Int := do
  if let some n ← getIntValue? e then return n
  let v ← whnf e
  if v.isAppOfArity ``Int.ofNat 1 || v.isAppOfArity ``Int.negSucc 1 then
    if let some n ← getNatValue? (← whnf v.appArg!) then
      return if v.isAppOf ``Int.ofNat then .ofNat n else .negSucc n
  throwError "cannot reduce integer {e}"

private def bounds (ty : Expr) : MetaM (Int × Int) := do
  let t ← whnf ty
  unless t.isAppOfArity ``Subtype 2 do throwError "not a subtype: {ty}"
  checkEq t.appFn!.appArg! (mkConst ``Int)
  let p := t.appArg!
  let test ← whnf (mkApp p (mkIntLit 0))
  unless test.isAppOfArity ``And 2 do throwError "expected a conjunction of bounds"
  let left := test.appFn!.appArg!
  let right := test.appArg!
  unless left.getAppNumArgs ≥ 2 && right.isApp do throwError "unsupported bounds"
  let lo ← intValue left.appFn!.appArg!
  let hi ← intValue right.appArg!
  checkEq ty (mkApp2 (mkConst ``interval) (mkIntLit lo) (mkIntLit hi))
  return (lo, hi)

private def domain (ty : Expr) (limit : Nat) : MetaM (Array Expr × Json) := do
  if (← whnf ty).isConstOf ``Bool then
    checkEq ty (mkConst ``Bool)
    if limit < 2 then throwError "finite input product exceeds limit"
    return (#[mkConst ``Bool.false, mkConst ``Bool.true], Json.mkObj [("kind", toJson "bool")])
  let (lo, hi) ← bounds ty
  let count := (hi - lo + 1).toNat
  if count == 0 || count > limit then throwError "empty interval or finite input product exceeds limit"
  let pred := (← whnf ty).appArg!
  let mut xs := #[]
  for i in [:count] do
    let v := mkIntLit (lo + i)
    let proof ← mkDecideProof (mkApp pred v)
    let x ← instantiateMVars (← mkAppOptM ``Subtype.mk #[mkConst ``Int, pred, v, proof])
    match Lean.Kernel.check (← getEnv) {} x with
    | .ok t => checkEq t ty
    | _ => throwError "invalid subtype input"
    xs := xs.push x
  return (xs, Json.mkObj [("kind", toJson "int_interval"), ("lo", toJson lo), ("hi", toJson hi)])

private def decision (prop : Expr) : MetaM Expr := do
  let mut p := prop
  for _ in [:8] do
    if let some dec ← observing? (mkDecide p) then
      let d ← instantiateMVars dec
      if !d.hasMVar then
        -- Check the connection to the original application before observing it.
        checkEq p prop
        return d
    let some next ← unfoldDefinition? p (ignoreTransparency := true)
      | throwError "no computable Decidable instance for {prop}"
    p := next.headBeta
  throwError "predicate unfolding limit"

private def observe (app : Expr) (kind : String) : MetaM Int := do
  let e ← match kind with
    | "prop" => decision app
    | "interval" => mkAppM ``Subtype.val #[app]
    | _ => pure app
  let e ← instantiateMVars e
  if e.hasMVar then throwError "unresolved observation"
  match Lean.Kernel.check (← getEnv) {} e with
  | .error _ => throwError "ill-typed observation"
  | .ok _ => pure ()
  if kind == "prop" || kind == "bool" then
    let b ← whnf e
    unless b.isConstOf ``Bool.true || b.isConstOf ``Bool.false do throwError "undecided predicate"
    checkEq e b
    return if b.isConstOf ``Bool.true then 1 else 0
  if kind == "nat" then
    let some n ← getNatValue? (← whnf e) | throwError "cannot reduce natural"
    checkEq e (mkNatLit n)
    return Int.ofNat n
  let n ← intValue e
  checkEq e (mkIntLit n)
  return n

private def table (n : Name) : MetaM Json := do
  let .defnInfo d ← getConstInfo n | throwError "expected a definition"
  unless d.safety == .safe && d.levelParams.isEmpty do throwError "unsafe or polymorphic definition"
  forallTelescope d.type fun args result => do
    if args.size > 10 || result.hasFVar then throwError "unsupported telescope"
    let mut rows := #[mkConst n]
    let mut ds := #[]
    for arg in args do
      let decl ← arg.fvarId!.getDecl
      if decl.type.hasFVar || decl.binderInfo == .instImplicit then throwError "dependent or instance parameter"
      let (values, shape) ← domain decl.type (1024 / rows.size)
      ds := ds.push shape
      rows := rows.flatMap fun r => values.map (mkApp r)
    let t ← whnf result
    let kind ← if t == mkSort levelZero then pure "prop"
      else if t.isConstOf ``Bool then pure "bool"
      else if t.isConstOf ``Nat then pure "nat"
      else if t.isConstOf ``Int then pure "int"
      else do
        discard <| bounds result
        pure "interval"
    if kind != "interval" then checkEq result t
    let outputs ← rows.mapM fun app => observe app kind
    return Json.mkObj [("declaration", toJson n.toString), ("domains", toJson ds),
                       ("output_kind", toJson kind), ("outputs", toJson outputs)]

elab "#sa_table " nonce:str decl:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  let data ← liftTermElabM <| withTransparency .all <| table name
  liftIO <| IO.println s!"SA_TABLE_{nonce.getString}:{data.compress}"

end SemanticAnalysis.Finite
