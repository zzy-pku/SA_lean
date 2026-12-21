import smt_route.Influence
import smt_route.Clauses
import smt_route.Goals

open Lean Meta Elab Command

namespace SAAudit

-- Only report a legal variation when the entire telescope can be populated
-- with closed values of known builtin types, without discharging hypotheses.
private def samples (ty : Expr) : Option (String × String) :=
  if ty.isConstOf ``Nat || ty.isConstOf ``Int then some ("0", "1")
  else if ty.isConstOf ``Bool then some ("false", "true")
  else if ty.isConstOf ``String then some ("\"\"", "\"a\"")
  else none

private def parameters (info : ConstantInfo) : MetaM Json := do
  let uses ← lambdaTelescope info.value! fun xs body =>
    xs.mapM fun x => pure (body.containsFVar x.fvarId!)
  forallTelescope info.type fun xs _ => do
    let mut binders : Array Json := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let examplePair := if d.binderInfo == .default then samples d.type else none
      binders := binders.push <| Json.mkObj [
        ("name", toJson d.userName.toString), ("type", toJson (← ppExpr d.type).pretty),
        ("used", toJson (uses[binders.size]?.getD false)), ("samples", toJson examplePair)]
    return toJson binders

private def safeRun (f : Name → MetaM Json) (name : Name) : MetaM Json := do
  try
    withoutModifyingState <| withCurrHeartbeats <| f name
  catch ex =>
    return Json.mkObj [("error", toJson (← ex.toMessageData.toString)),
      ("findings", toJson (#[] : Array Json)), ("stats", Json.mkObj [])]

private def visible (env : Environment) (n : Name) : Bool :=
  !isPrivateName n && !n.isInternalDetail && Lean.Meta.allowCompletion env n

-- A recursion may be compiled to a recursor with no scalar summary. Reuse
-- the existing bounded reduction rules only on unresolved scalar arguments.
-- The call site checks the same nondependent telescope as Influence.
private def influenceWithReduction (name : Name) : MetaM Json := do
  let data ← SAInfluence.analyze name
  let .ok stats := data.getObjVal? "stats" | return data
  unless (stats.getObjValAs? Bool "supported").toOption == some true do return data
  if (stats.getObjValAs? Nat "opaque_nodes").toOption == some 0 then return data
  let .ok fs := data.getObjValAs? (Array Json) "findings" | return data
  let info ← getConstInfo name
  lambdaTelescope info.value! fun xs body => do
    let mut extra := #[]
    let simplified ← SemanticAnalysis.boundedSimpUnused body xs
    for i in [:xs.size] do
      let x := xs[i]!
      unless body.containsFVar x.fvarId! do continue
      if fs.any (fun f => (f.getObjValAs? Nat "parameter_index").toOption == some i) then continue
      let d ← x.fvarId!.getDecl
      let eq ← withLocalDeclD `sa_alternative d.type fun y =>
        SemanticAnalysis.boundedDefEq body (body.replaceFVar x y)
      unless eq || simplified[i]! do continue
      let rule := if eq then "替换该参数后，函数体与原表达式定义相等"
                  else "用 Nat.sub_self 化简后，该参数消失，等价重写已由内核检查"
      let expr := toJson (← ppExpr (mkAppN (mkConst name) xs)).pretty
      let fields := [("status", toJson "reduction"), ("expression", expr),
        ("path", toJson "body"), ("evidence", toJson #[rule])]
      extra := extra.push <| Json.mkObj <| fields ++ [
        ("kind", toJson "independent"), ("parameter", toJson d.userName.toString),
        ("parameter_index", toJson i), ("reason", toJson s!"参数 {d.userName} 的变化不影响返回结果。")]
      if xs.size == 1 && (← inferType body) != mkSort levelZero &&
          !fs.any (fun f => (f.getObjValAs? String "kind").toOption == some "constant") then
        extra := extra.push <| Json.mkObj <| fields ++ [
          ("kind", toJson "constant"), ("reason", toJson "唯一的数据参数不影响结果，故返回值恒定。")]
    return Json.mkObj [("findings", toJson (fs ++ extra)), ("stats", stats)]

-- Collect direct, in-module uses in theorem statements. These references
-- prioritize review. They never restrict the inputs to an analyzed definition.
private def uses (defs : NameSet) (cs : Array ConstantInfo) : MetaM (NameMap (Array Json)) := do
  let env ← getEnv
  let mut table : NameMap (Array Json) := {}
  for c in cs do
    let .thmInfo th := c | continue
    unless visible env th.name do continue
    let targets := th.type.getUsedConstants.filter (fun n => defs.contains n)
    if targets.isEmpty then continue
    let ax ← collectAxioms th.name
    let recd := Json.mkObj [("name", toJson th.name.toString), ("axioms", toJson (ax.map Name.toString))]
    for n in targets do
      table := table.insert n ((table.find? n).getD #[] |>.push recd)
  return table

private def audit (m : Name) (selection : Array Name) (refs : Bool) : MetaM Json := do
  let env ← getEnv
  let some idx := env.getModuleIdx? m | throwError "module not imported: {m}"
  let some data := env.header.moduleData[idx.toNat]? | throwError "module data unavailable: {m}"
  let mut selected : NameSet := {}
  let mut defs : Array ConstantInfo := #[]
  let mut skipped := 0
  for c in data.constants do
    let .defnInfo d := c | continue
    unless d.safety == .safe && visible env d.name do
      skipped := skipped + 1
      continue
    if selection.isEmpty || selection.contains d.name then
      selected := selected.insert d.name
      defs := defs.push c
  for n in selection do
    unless selected.contains n do throwError "not a visible safe definition in {m}: {n}"
  let references ← if refs then uses selected data.constants else pure {}
  let mut results : Array Json := #[]
  for info in defs do
    let n := info.name
    let r ← findDeclarationRanges? n
    let params ← parameters info
    let ax ← collectAxioms n
    let influence ← safeRun influenceWithReduction n
    let clauses ← safeRun SAClauses.analyze n
    results := results.push <| Json.mkObj [
      ("declaration", toJson n.toString), ("parameters", params), ("axioms", toJson (ax.map Name.toString)),
      ("line", toJson (r.map (·.selectionRange.pos.line))),
      ("last_line", toJson (r.map (·.range.endPos.line))),
      ("references", toJson ((references.find? n).getD #[])),
      ("influence", influence), ("clauses", clauses)]
  return Json.mkObj [("module", toJson m.toString), ("definitions", toJson results),
    ("excluded", toJson skipped)]

elab "#sa_audit " nonce:str mod:ident selected:str refs:num : command => do
  let ns := (selected.getString.splitOn ",").toArray.filterMap fun s =>
    if s.isEmpty then none else some s.toName
  let result ← liftTermElabM <| audit mod.getId ns (refs.getNat == 1)
  liftIO <| IO.println s!"SA_AUDIT_{nonce.getString}:{result.compress}"

end SAAudit
