import Lean

open Lean Meta Elab Command

namespace SemanticAnalysis

-- Inspect only a bounded successor chain. Binder identity matters even when
-- shadowing or pretty-printing gives distinct variables the same name.
private def finShape (bound : Expr) (binders : Array Expr) : MetaM Json := do
  let unknown := Json.mkObj [("kind", toJson "unknown")]
  tryCatchRuntimeEx
    (withoutModifyingState do
      withCurrHeartbeats do
        withTheReader Core.Context (fun ctx => {ctx with maxHeartbeats := 20000}) do
          let mut current := bound
          for offset in [:9] do
            let value ← whnf current
            if let some n := getRawNatValue? value then
              if n + offset > 2^64 then return unknown
              return Json.mkObj [("kind", toJson "fin"), ("bound", toJson (n + offset))]
            if let some i := binders.idxOf? value then
              return Json.mkObj [("kind", toJson "fin_from_nat"), ("parameter_index", toJson i),
                                 ("offset", toJson offset)]
            if !value.isAppOfArity ``Nat.succ 1 then return unknown
            current := value.appArg!
          return unknown)
    (fun _ => pure unknown)

private partial def shape (e : Expr) (depth : Nat := 0) (binders : Array Expr := #[]) : MetaM Json := do
  if depth > 8 then return Json.mkObj [("kind", toJson "depth_limit")]
  let e ← whnf e
  match e with
  | .sort u =>
      if u == Level.zero then return Json.mkObj [("kind", toJson "base"), ("name", toJson "Prop")]
      return Json.mkObj [("kind", toJson "unknown")]
  | .forallE _ a b _ =>
      if b.hasLooseBVars then return Json.mkObj [("kind", toJson "dependent")]
      return Json.mkObj [("kind", toJson "arrow"), ("domain", ← shape a (depth+1)), ("codomain", ← shape b (depth+1))]
  | _ =>
      let (f, args) := e.getAppFnArgs
      if f == ``Nat then return Json.mkObj [("kind", toJson "base"), ("name", toJson "Nat")]
      if f == ``Int then return Json.mkObj [("kind", toJson "base"), ("name", toJson "Int")]
      if f == ``Bool then return Json.mkObj [("kind", toJson "base"), ("name", toJson "Bool")]
      if f == ``Fin && args.size == 1 then return ← finShape args[0]! binders
      if f == ``Subtype && args.size == 2 then return Json.mkObj [("kind", toJson "subtype")]
      if f == ``List && args.size == 1 then return Json.mkObj [("kind", toJson "list"), ("element", ← shape args[0]! (depth+1))]
      if f == ``Option && args.size == 1 then return Json.mkObj [("kind", toJson "option"), ("element", ← shape args[0]! (depth+1))]
      if f == ``Prod && args.size == 2 then return Json.mkObj [("kind", toJson "product"), ("first", ← shape args[0]! (depth+1)), ("second", ← shape args[1]! (depth+1))]
      let env ← getEnv
      if args.isEmpty then
        if let some (.inductInfo ind) := env.find? f then
          let sort ← whnf (← inferType e)
          let nullary := ind.ctors.all fun ctor => match env.find? ctor with
            | some (.ctorInfo c) => c.numParams == 0 && c.numFields == 0 && !c.isUnsafe
            | _ => false
          if ind.numParams == 0 && ind.numIndices == 0 && ind.levelParams.isEmpty && !ind.isUnsafe && sort != mkSort levelZero then
            if nullary then
              return Json.mkObj [("kind", toJson "enum"), ("name", toJson f.toString),
                                 ("constructors", toJson (ind.ctors.map Name.toString))]
            if !ind.isRec || (ind.all.length == 1 && ind.numNested == 0) then
              let mut constructors : Array Json := #[]
              for ctorName in ind.ctors do
                if let some (.ctorInfo ctor) := env.find? ctorName then
                  let entry ← forallTelescope ctor.type fun fields _ => do
                    let mut usable := !ctor.isUnsafe && fields.size == ctor.numFields && fields.size ≤ 4
                    for i in [:fields.size] do
                      let decl ← fields[i]!.fvarId!.getDecl
                      if decl.binderInfo != .default then usable := false
                      for j in [:i] do
                        if decl.type.containsFVar fields[j]!.fvarId! then usable := false
                      if ind.isRec then
                        let fieldType ← whnf decl.type
                        if fieldType != e && (fieldType.getUsedConstants.contains f) then usable := false
                    let mut fieldShapes : Array Json := #[]
                    if usable then
                      for field in fields do
                        let decl ← field.fvarId!.getDecl
                        let fieldType ← whnf decl.type
                        if ind.isRec && fieldType == e then
                          fieldShapes := fieldShapes.push (Json.mkObj [("kind", toJson "recursive_ref"), ("name", toJson f.toString)])
                        else
                          fieldShapes := fieldShapes.push (← shape decl.type (depth+1))
                    pure <| Json.mkObj [("name", toJson ctorName.toString), ("usable", toJson usable),
                                        ("fields", toJson fieldShapes)]
                  constructors := constructors.push entry
              return Json.mkObj [("kind", toJson "inductive"), ("name", toJson f.toString),
                                 ("recursive", toJson ind.isRec), ("constructors", toJson constructors)]
      return Json.mkObj [("kind", toJson "unknown")]


-- Definitional equality is used only as a bounded, state-isolated sufficient
-- condition. Failure or resource exhaustion leaves the original goal intact.
def boundedDefEq (a b : Expr) (budget : Nat := 100000) : MetaM Bool := do
  if budget == 0 || a.hasMVar || b.hasMVar then return false
  tryCatchRuntimeEx
    (withoutModifyingState do
      withCurrHeartbeats do
        withTheReader Core.Context (fun ctx => {ctx with maxHeartbeats := budget}) do
          withTransparency .default <| isDefEq a b)
    (fun _ => pure false)

-- The explicit simp rule is checked by the kernel before any argument is discarded.
def boundedSimpUnused (body : Expr) (args : Array Expr) (budget : Nat := 100000) : MetaM (Array Bool) := do
  let failed := args.map fun _ => false
  if budget == 0 then return failed
  tryCatchRuntimeEx
    (withoutModifyingState do
      withCurrHeartbeats do
        withTheReader Core.Context (fun ctx => {ctx with maxHeartbeats := budget}) do
          if body.hasMVar || body.hasLooseBVars || args.any (!·.isFVar) then return failed
          let ids := args.map Expr.fvarId!
          if ids.toList.eraseDups.length != ids.size then return failed
          let validFVars (e : Expr) : Bool := (collectFVars {} e).fvarIds.all ids.contains
          if !validFVars body then return failed
          for arg in args do
            let decl ← arg.fvarId!.getDecl
            if decl.type.hasMVar || decl.type.hasLooseBVars || !validFVars decl.type then return failed
          let mut thms : SimpTheorems := {}
          thms ← thms.addConst ``Nat.sub_self
          let ctx ← Simp.mkContext (simpTheorems := #[thms])
          let (result, _) ← Meta.simp body ctx
          let some proof := result.proof? | return failed
          if result.expr.hasMVar || result.expr.hasLooseBVars || !validFVars result.expr || proof.hasMVar || proof.hasLooseBVars || !validFVars proof then return failed
          let expected ← mkEq body result.expr
          let proofTerm ← withLocalDeclD `checked expected fun h => do
            let identity ← mkLambdaFVars #[h] h
            pure (mkApp identity proof)
          if proofTerm.hasMVar || proofTerm.hasLooseBVars then return failed
          match Lean.Kernel.check (← getEnv) (← getLCtx) proofTerm with
          | .error _ => return failed
          | .ok _ =>
              let resultType ← inferType result.expr
              if resultType.hasMVar || resultType.hasLooseBVars || !validFVars resultType then return failed
              let mut unused : Array Bool := #[]
              for arg in args do
                let id := arg.fvarId!
                let mut independent := !result.expr.containsFVar id && !resultType.containsFVar id
                for other in args do
                  if other.fvarId! != id then
                    let otherDecl ← other.fvarId!.getDecl
                    if otherDecl.type.containsFVar id then independent := false
                unused := unused.push independent
              return unused)
    (fun _ => pure failed)


private def emit (name : Name) (kind : String) (index : Option Nat) (dependencies : Array String) (binders : Array Expr) (goal : Expr) (levels : List Name) (semantics : String := "ordinary") (solverGoal : Option Expr := none) (isPredicate : Bool := false) (isSafe : Bool := false) (nonce : Option String := none) (preprocessingKind : Option String := none) : MetaM Unit := do
  discard <| inferType goal
  -- The printed goal is re-elaborated in a fresh Lean process. In particular,
  -- a Prop result cannot recover the hidden actuals of an all-implicit call.
  let explicit ← binders.anyM fun arg => do
    return (← arg.fvarId!.getDecl).binderInfo != .default
  let showValues := semantics == "shared_value" || semantics == "projected" || semantics == "shared_value_projected"
  let goalOptions := fun (o : Options) => (o.setBool `pp.fullNames true).setBool `pp.explicit (explicit || showValues)
  let rendered ← withOptions goalOptions do
    return (← ppExpr goal).pretty
  let binderData ← binders.mapM fun arg => do
    let decl ← arg.fvarId!.getDecl
    let ty ← ppExpr decl.type
    let bi := match decl.binderInfo with
      | .default => "explicit"
      | .implicit => "implicit"
      | .strictImplicit => "strict_implicit"
      | .instImplicit => "instance"
    let role ← if ← isProp decl.type then pure "proof"
      else if decl.binderInfo == .instImplicit || (← isClass? decl.type).isSome then pure "instance"
      else if (← whnf decl.type).isSort then pure "type"
      else pure "data"
    pure <| Json.mkObj [("name", toJson decl.userName.toString), ("type", toJson ty.pretty), ("role", toJson role), ("binder_info", toJson bi), ("type_shape", ← shape decl.type 0 binders)]
  let solverRendered ← match solverGoal with
    | some e => withOptions goalOptions do
        discard <| inferType e
        pure (← ppExpr e).pretty
    | none => pure rendered
  let preprocessing := if solverGoal.isSome then some (preprocessingKind.getD "unused_in_elaborated_body") else none
  let env ← getEnv
  let definingModule := (env.getModuleIdxFor? name).bind fun i => env.allImportedModuleNames[i.toNat]?
  let msg := Json.mkObj [
    ("declaration", toJson name.toString), ("defining_module", toJson (definingModule.map Name.toString)), ("kind", toJson kind),
    ("parameter_index", toJson index), ("unfold_dependencies", toJson dependencies),
    ("binders", toJson binderData), ("goal", toJson rendered),
    ("universe_parameters", toJson (levels.map Name.toString)), ("comparison", toJson semantics),
    ("solver_goal", toJson solverRendered), ("preprocessing", toJson preprocessing),
    ("is_predicate", toJson isPredicate), ("definition_safe", toJson isSafe)]
  let marker := match nonce with
    | some n => s!"SA_GOAL_{n}:"
    | none => "SA_GOAL:"
  (liftM (IO.println s!"{marker}{msg.compress}") : MetaM Unit)

-- Only project when the two indexed types differ and have the same
-- observable carrier. No coercion between unrelated types or arbitrary records.
private def commonValues? (a b : Expr) : MetaM (Option (Expr × Expr)) := do
  let ta ← whnf (← inferType a)
  let tb ← whnf (← inferType b)
  if ta.isAppOfArity ``Fin 1 && tb.isAppOfArity ``Fin 1 then
    return some (← mkAppM ``Fin.val #[a], ← mkAppM ``Fin.val #[b])
  if ta.isAppOfArity ``Subtype 2 && tb.isAppOfArity ``Subtype 2 then
    if ← boundedDefEq ta.appFn!.appArg! tb.appFn!.appArg! then
      return some (← mkAppM ``Subtype.val #[a], ← mkAppM ``Subtype.val #[b])
  return none

-- Build the right telescope in order. Reuse unchanged inputs literally.
-- A changed proof is a fresh assumption, never an equality constraint.
-- A changed Fin/Subtype input must carry the same value on both sides.
-- If any alignment is unsupported, abandon the entire plan before emitting.
private partial def alignInputs (args : Array Expr) (i : Nat)
    (finish : Array Expr → Array Expr → Array Expr → MetaM Bool)
    (right extra guards : Array Expr := #[]) : MetaM Bool := do
  let j := right.size
  if j == args.size then return ← finish right extra guards
  let a := args[j]!
  let decl ← a.fvarId!.getDecl
  let ty := decl.type.replaceFVars (args.extract 0 j) right
  if j != i && (ty == decl.type || (← boundedDefEq ty decl.type)) then
    return ← alignInputs args i finish (right.push a) extra guards
  withLocalDeclD (if j == i then `sa_alternative else `sa_related) ty fun b => do
    let mut next := guards
    if j != i && !((← isProp decl.type) && (← isProp ty)) then
      if decl.binderInfo == .instImplicit || (← isClass? decl.type).isSome then return false
      let some (x, y) ← commonValues? a b | return false
      next := next.push (← mkEq x y)
    alignInputs args i finish (right.push b) (extra.push b) next

-- A goal can be discharged by reflexivity or by one of its own value
-- constraints. Never infer independence merely from omission of a proof.
private def comparisonRule (safe : Bool) (a b conclusion : Expr) (guards : Array Expr) :
    MetaM (Option String) := do
  unless safe do return none
  if ← boundedDefEq a b then return some "equal_observations"
  for guard in guards do
    if ← boundedDefEq guard conclusion then return some "observation_is_premise"
  return none

def generateGoals (name : Name) (nonce : Option String := none) (requested : Option Name := none)
    (strict : Bool := false) : MetaM Unit := do
  let info ← getConstInfo name
  let isSafe ← match info with
  | .defnInfo val => pure (val.safety == .safe)
  | _ => throwError "unsupported: target must be a definition"
  let mut dependencies : Array String := #[]
  if let some value := info.value? then
    let namespacePrefix := name.getPrefix.toString ++ "."
    let env ← getEnv
    for dep in value.getUsedConstants do
      if dep.toString.startsWith namespacePrefix then
        if let some (.defnInfo _) := env.find? dep then
          dependencies := dependencies.push dep.toString
  let levels := info.levelParams.map Level.param
  let target := mkConst name levels
  -- Inspect the actual elaborated definition, never source-text occurrence or
  -- recursive-call syntax. Missing lambdas are conservatively not optimized.
  let unusedArgs ← match info.value? with
    | some value => lambdaTelescope value fun valueArgs body => do
        valueArgs.mapM fun arg => pure (!body.containsFVar arg.fvarId!)
    | none => pure #[]
  forallTelescope info.type fun args resultType => do
    let isPredicate ← isDefEq resultType (mkSort levelZero)
    let application := mkAppN target args
    if isPredicate then
      emit name "always_true" none dependencies args (← mkForallFVars args application) info.levelParams "ordinary" none true isSafe nonce
      let neg ← mkAppM ``Not #[application]
      emit name "always_false" none dependencies args (← mkForallFVars args neg) info.levelParams "ordinary" none true isSafe nonce
    else
      forallTelescope info.type fun others _ => do
        let other := mkAppN target others
        let otherType ← inferType other
        let sameType ← isDefEq resultType otherType
        let binders := args ++ others
        if !strict && !sameType then
          if let some (a, b) ← commonValues? application other then
            let eq ← mkEq a b
            let rule ← comparisonRule isSafe a b eq #[]
            let optimized := rule.map fun _ => mkConst ``True
            return ← emit name "constant" none dependencies binders (← mkForallFVars binders eq) info.levelParams "projected" optimized false isSafe nonce rule
        let comparison ← if sameType then mkEq application other else mkAppM ``HEq #[application, other]
        emit name "constant" none dependencies binders (← mkForallFVars binders comparison) info.levelParams (if sameType then "ordinary" else "heterogeneous") none false isSafe nonce
    let simpCache ← IO.mkRef (none : Option (Array Bool))
    for i in [:args.size] do
      let decl ← args[i]!.fvarId!.getDecl
      let mut dependent := resultType.containsFVar args[i]!.fvarId!
      for j in [i+1:args.size] do
        let next ← args[j]!.fvarId!.getDecl
        dependent := dependent || next.type.containsFVar args[i]!.fvarId!
      if !dependent then
        withLocalDeclD `sa_alternative decl.type fun alternative => do
          let other := mkAppN target (args.set! i alternative)
          let comparison ← if isPredicate then mkAppM ``Iff #[application, other] else mkEq application other
          let unused := unusedArgs[i]?.getD false
          let mut noMVars := !info.type.hasMVar && (info.value?.map (fun value => !value.hasMVar)).getD false
          for arg in args do
            let argDecl ← arg.fvarId!.getDecl
            noMVars := noMVars && !argDecl.type.hasMVar
          noMVars := noMVars && !decl.type.hasMVar && !application.hasMVar && !other.hasMVar
          let defEq ← if !unused && isSafe && noMVars then boundedDefEq application other else pure false
          let simp ← if !unused && !defEq && isSafe && noMVars then do
            let flags ← match (← simpCache.get) with
              | some flags => pure flags
              | none => do
                  let flags ← match info.value? with
                    | some value => lambdaTelescope value fun valueArgs body => do
                        if valueArgs.size != args.size then pure (args.map fun _ => false)
                        else
                          -- Compare corresponding binders after substituting the
                          -- previously opened declaration parameters. Index-based
                          -- transfer is safe only when these telescopes align.
                          let mut aligned := true
                          for j in [:args.size] do
                            let valueDecl ← valueArgs[j]!.fvarId!.getDecl
                            let typeDecl ← args[j]!.fvarId!.getDecl
                            let mappedType := valueDecl.type.replaceFVars valueArgs args
                            if valueDecl.binderInfo != typeDecl.binderInfo ||
                                !(← boundedDefEq mappedType typeDecl.type) then
                              aligned := false
                          if aligned then boundedSimpUnused body valueArgs
                          else pure (args.map fun _ => false)
                    | none => pure (args.map fun _ => false)
                  simpCache.set (some flags)
                  pure flags
            pure (flags[i]?.getD false)
          else pure false
          let optimized := if unused || defEq || simp then some (mkConst ``True) else none
          let rule := if defEq then some "definitionally_equal_applications" else if simp then some "simp_nat_sub_self_unused" else none
          emit name "independent" (some i) dependencies (args.push alternative) (← mkForallFVars (args.push alternative) comparison) info.levelParams "ordinary" optimized isPredicate isSafe nonce rule
      else
        unless strict do
          let aligned ← alignInputs args i fun right extra guards => do
            let other := mkAppN target right
            let same ← boundedDefEq resultType (← inferType other)
            let some (a, b) ← (if same then pure (some (application, other)) else commonValues? application other)
              | return false
            let conclusion ← if isPredicate then mkAppM ``Iff #[a, b] else mkEq a b
            let rule ← comparisonRule isSafe a b conclusion guards
            let optimized := rule.map fun _ => mkConst ``True
            let mut body := conclusion
            for g in guards.reverse do body ← mkArrow g body
            let binders := args ++ extra
            let semantics := if !guards.isEmpty then
                (if same then "shared_value" else "shared_value_projected")
              else if !same then "projected"
              else if extra.size > 1 then "proof_guarded"
              else "ordinary"
            emit name "independent" (some i) dependencies binders (← mkForallFVars binders body)
              info.levelParams semantics optimized isPredicate isSafe nonce rule
            return true
          if aligned then continue
        forallTelescope info.type fun others _ => do
          let other := mkAppN target others
          let mut comparison ← mkAppM ``HEq #[application, other]
          for j in [:args.size] do
            if j != i then
              let constraint ← mkAppM ``HEq #[args[j]!, others[j]!]
              comparison ← mkArrow constraint comparison
          let binders := args ++ others
          emit name "independent" (some i) dependencies binders (← mkForallFVars binders comparison) info.levelParams "heterogeneous_fiberwise" none isPredicate isSafe nonce
    if let some n := nonce then
      let ending := Json.mkObj [("declaration", toJson name.toString),
                                ("requested_declaration", toJson (requested.getD name).toString),
                                ("parameter_count", toJson args.size),
                                ("is_predicate", toJson isPredicate),
                                ("goal_count", toJson (args.size + (if isPredicate then 2 else 1)))]
      (liftM (IO.println s!"SA_GOAL_END_{n}:{ending.compress}") : MetaM Unit)

syntax (name := semanticGoals) "#semantic_goals " ident : command

@[command_elab semanticGoals]
def elabSemanticGoals : CommandElab := fun stx => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  liftTermElabM <| generateGoals name

syntax (name := semanticGoalsV2) "#semantic_goals_v2 " str ident : command

@[command_elab semanticGoalsV2]
def elabSemanticGoalsV2 : CommandElab := fun stx => do
  let some nonce := stx[1].isStrLit? | throwUnsupportedSyntax
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[2]
  liftTermElabM <| generateGoals name (some nonce) (some stx[2].getId)

elab "#semantic_goals_strict " nonce:str decl:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  liftTermElabM <| generateGoals name (some nonce.getString) (some decl.getId) true

end SemanticAnalysis
