import Lean

open Lean Meta Elab Command

namespace SemanticAnalysis.Proofs

private def owner (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).bind fun i => env.allImportedModuleNames[i.toNat]?).getD .anonymous

private def exclusion (env : Environment) (n : Name) : Option String :=
  if isPrivateName n then some "private"
  else if n.isInternalDetail then some "internal"
  else if !Lean.Meta.allowCompletion env n then some "compiler_auxiliary"
  else none

private def kind : ConstantInfo → String
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

private def render (e : Expr) : MetaM String :=
  withOptions (fun o => o.setBool `pp.fullNames true) do
    return (← ppExpr e).pretty

structure Config where
  scope : NameSet
  depth : Nat
  contexts : Bool
  roots : NameSet
  prefixName : Name

structure Graph where
  seen : NameSet := {}
  queue : Array (Name × Nat) := #[]
  nodes : Array Json := #[]
  edges : Array Json := #[]
  calls : Array Json := #[]
  excluded : NameSet := {}
  truncated : NameSet := {}
  wrappers : Array Declaration := #[]

-- Keep edges even for repeated references and cycles. Only expansion is deduplicated.
private def references (cfg : Config) (ref : IO.Ref Graph) (src : Name) (depth : Nat)
    (e : Expr) (role : String) (idx : Option Nat := none) : MetaM Unit := do
  let env ← getEnv
  for dst in e.getUsedConstants do
    let mod := owner env dst
    if !cfg.scope.contains mod then
      ref.modify fun g => {g with excluded := g.excluded.insert dst}
      continue
    let edge := Json.mkObj [("from", toJson src.toString), ("to", toJson dst.toString),
      ("kind", toJson role), ("binder_index", toJson idx)]
    ref.modify fun g =>
      let g := {g with edges := g.edges.push edge}
      if g.seen.contains dst then g
      else if depth >= cfg.depth then {g with truncated := g.truncated.insert dst}
      else {g with seen := g.seen.insert dst, queue := g.queue.push (dst, depth+1)}

-- A wrapper closes the original Expr over the preceding telescope, including
-- proof binders. Both positive and negative universal goals use that same domain.
private def calls (cfg : Config) (ref : IO.Ref Graph) (src : Name) (args : Array Expr)
    (e : Expr) (role : String) (idx : Option Nat) (levels : List Name) : MetaM Unit := do
  let env ← getEnv
  e.forEach fun sub => do
    let .const n _ := sub.getAppFn | return
    if !cfg.scope.contains (owner env n) then return
    let some (.defnInfo _) := env.find? n | return
    -- Skip intermediate partial applications, but keep references in the graph.
    if sub.getAppNumArgs != (← getConstInfo n).type.getForallArity then return
    let mut wrapper : Option String := none
    let mut reason : Option String := none
    let mut text := ""
    let mut operands : Array String := #[]
    if sub.hasLooseBVars then
      reason := some "nested_binder"
    else
      text ← render sub
      operands ← sub.getAppArgs.mapM render
      if !(← isProp sub) then reason := some "non_predicate"
      else if (exclusion env n).isSome then reason := some "excluded_declaration"
      else if !cfg.contexts then reason := some "contexts_disabled"
      else
        let name := cfg.prefixName ++ Name.mkSimple s!"call{(← ref.get).calls.size}"
        let value ← mkLambdaFVars args sub
        let type ← mkForallFVars args (mkSort levelZero)
        let decl := Declaration.defnDecl {
          name, type, value, levelParams := levels, hints := .abbrev, safety := .safe }
        ref.modify fun g => {g with wrappers := g.wrappers.push decl}
        wrapper := some name.toString
    let mut assumptions : Array Nat := #[]
    for i in [:args.size] do
      if ← isProp (← inferType args[i]!) then assumptions := assumptions.push i
    let record := Json.mkObj [("theorem", toJson src.toString), ("callee", toJson n.toString),
      ("assumptions", toJson assumptions),
      ("whole_clause", toJson (sub == e.consumeMData)),
      ("kind", toJson role), ("binder_index", toJson idx), ("expression", toJson text),
      ("arguments", toJson operands), ("wrapper", toJson wrapper), ("skipped", toJson reason)]
    ref.modify fun g => {g with calls := g.calls.push record}

private def scan (cfg : Config) (roots : Array Name) : MetaM Graph := do
  let ref ← IO.mkRef ({seen := cfg.roots, queue := roots.map (·, 0)} : Graph)
  let mut i := 0
  while i < (← ref.get).queue.size do
    let (n, depth) := (← ref.get).queue[i]!
    i := i+1
    let info ← getConstInfo n
    let env ← getEnv
    let line := (← findDeclarationRanges? n).map (·.selectionRange.pos.line)
    let statement ← if cfg.roots.contains n then some <$> render info.type else pure none
    let node := Json.mkObj [("name", toJson n.toString), ("module", toJson (owner env n).toString),
      ("statement", toJson statement),
      ("kind", toJson (kind info)), ("depth", toJson depth), ("line", toJson line),
      ("excluded_reason", toJson (exclusion env n))]
    ref.modify fun g => {g with nodes := g.nodes.push node}
    match info with
    | .thmInfo thm =>
      forallTelescope thm.type fun xs conclusion => do
        for j in [:xs.size] do
          let ty ← inferType xs[j]!
          let role := if ← isProp ty then "premise" else "parameter_type"
          references cfg ref n depth ty role (some j)
          if cfg.roots.contains n && role == "premise" then
            calls cfg ref n (xs.extract 0 j) ty role (some j) thm.levelParams
        references cfg ref n depth conclusion "conclusion"
        if cfg.roots.contains n then calls cfg ref n xs conclusion "conclusion" none thm.levelParams
      references cfg ref n depth thm.value "proof"
    | .defnInfo d =>
      references cfg ref n depth d.type "type"
      references cfg ref n depth d.value "definition"
    | _ => references cfg ref n depth info.type "type"
  return ← ref.get

private def names (s : String) : NameSet :=
  (s.splitOn ",").foldl (fun acc x => if x.isEmpty then acc else acc.insert x.toName) {}

elab "#sa_proofs " nonce:str mod:ident limit:num contexts:num modules:str selected:str : command => do
  let env ← getEnv
  let m := mod.getId
  let some idx := env.getModuleIdx? m | throwError "module not imported: {m}"
  let some data := env.header.moduleData[idx.toNat]? | throwError "missing module data"
  let requested := names selected.getString
  let mut roots := #[]
  let mut rootSet : NameSet := {}
  for c in data.constants do
    if let .thmInfo t := c then
      if (exclusion env t.name).isNone && (requested.isEmpty || requested.contains t.name) then
        roots := roots.push t.name
        rootSet := rootSet.insert t.name
  for n in requested do
    if !rootSet.contains n then throwError "requested named theorem not found in {m}: {n}"
  let cfg : Config := {roots := rootSet, depth := limit.getNat, contexts := contexts.getNat == 1,
                       scope := (names modules.getString).insert m, prefixName := env.mainModule}
  let g ← liftTermElabM <| scan cfg roots
  for d in g.wrappers do liftCoreM <| addDecl d
  let msg := Json.mkObj [("module", toJson m.toString), ("roots", toJson (roots.map Name.toString)),
    ("nodes", toJson g.nodes), ("edges", toJson g.edges), ("calls", toJson g.calls),
    ("outside_scope", toJson (g.excluded.toList.map Name.toString)),
    ("truncated", toJson (g.truncated.toList.map Name.toString))]
  liftIO <| IO.println s!"SA_PROOFS_{nonce.getString}:{msg.compress}"

end SemanticAnalysis.Proofs
