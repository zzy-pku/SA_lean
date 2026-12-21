import Lean

/- Construct an executable postcondition search in the target environment. The
   command elaborates a *typed* evaluator, without parsing printed Lean types.
   This is finite testing. A missing witness never implies uniqueness. -/
namespace SAAmbiguity

open Lean Meta Elab

private def naturals : Array Nat := #[0, 1, 2, 3, 4, 5]
private def integers : Array Int := #[0, 1, -1, 2, -2, 3, 4]
private def bits : Array Bool := #[false, true]

-- Prefer tiny words, including repetitions. In particular tests of order
-- constraints should see both [0,0,2] and [0,2,0], not only permutations
-- of lists containing distinct entries.
private def words (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun a => (words alphabet n).map (a :: ·)

private def smallLists (alphabet : List α) : Array (List α) :=
  ((List.range 4).flatMap (words alphabet)).toArray

private def natLists := smallLists [0, 1, 2]
private def intLists := smallLists ([0, 1, 2, -1] : List Int)
private def boolLists := smallLists [false, true]
private def asArrays (xs : Array (List α)) := xs.map List.toArray

private structure Field where
  name : String
  ty : String
  -- In all supported domains, JSON encoding is injective on generated values.
  samples : Array Json
  deriving Inhabited

-- The target module may supply its own ToJson instances, including for
-- builtin types. Encode exactly the sampled values, independent of them.
private def encodeNat (n : Nat) : Json := .num (JsonNumber.fromNat n)
private def encodeInt (n : Int) : Json := .num (JsonNumber.fromInt n)
private def encodeList (encode : α → Json) (xs : List α) : Json :=
  .arr (xs.toArray.map encode)
private def encodeArray (encode : α → Json) (xs : Array α) : Json :=
  .arr (xs.map encode)

private def field (name ty : String) (xs : Array α) (encode : α → Json) : Field :=
  ⟨name, ty, xs.map encode⟩

private def pick [Inhabited α] (xs : Array α) (i : Nat) (row : Array Nat) : α :=
  xs[row[i]!]!

private def guardProof (p : Prop) [Decidable p] (test : p → Bool) : Bool :=
  if h : p then test h else false

private def report (fields : Array Field) (index : Nat) (row : Array Nat)
    (first second : Nat) : Json := Id.run do
  let mut inputs := #[]
  for j in [:fields.size] do
    if j == index then continue
    let f := fields[j]!
    inputs := inputs.push (Json.mkObj [("name", Json.str f.name), ("type", Json.str f.ty),
                                      ("value", f.samples[row[j]!]!)])
  let out := fields[index]!
  return Json.mkObj [("inputs", Json.arr inputs), ("output_name", Json.str out.name),
                     ("output_type", Json.str out.ty),
                     ("outputs", Json.arr #[out.samples[first]!, out.samples[second]!])]

-- Enumerate a mixed-radix input product lazily. The output loop resets the
-- first accepted value for each input. Neither the cross-product nor a table
-- of all satisfying assignments needs to be materialized.
private def runSearch (fields : Array Field) (index : Nat) (accept : Array Nat → Bool)
    (budget : Nat) (tag : String) : IO Unit := do
  let mut total := 1
  for i in [:fields.size] do
    if i != index then total := total * fields[i]!.samples.size
  let outputs := fields[index]!.samples
  let mut tested := 0
  let mut accepted := 0
  let mut visited := 0
  let emit := fun n a v w => IO.println <| tag ++ (Json.mkObj [
    ("tested", encodeNat n), ("accepted", encodeNat a),
    ("visited", encodeNat v), ("possible", encodeNat (total * outputs.size)),
    ("witness", w)]).compress
  for i in [:total] do
    if tested >= budget then break
    let mut row := Array.replicate fields.size 0
    let mut remaining := i
    for j in [:fields.size] do
      if j == index then continue
      let radix := fields[j]!.samples.size
      row := row.set! j (remaining % radix)
      remaining := remaining / radix
    visited := visited + 1
    let mut first : Option Nat := none
    for j in [:outputs.size] do
      if tested >= budget then break
      tested := tested + 1
      if accept (row.set! index j) then
        accepted := accepted + 1
        if let some k := first then
          if outputs[k]! != outputs[j]! then
            return ← emit tested accepted visited (report fields index row k j)
        else first := some j
  emit tested accepted visited Json.null

private def domain (ty : Expr) : MetaM (Expr × Expr) := do
  let t ← whnf ty
  if t.isConstOf ``Nat then return (mkConst ``naturals, mkConst ``encodeNat)
  if t.isConstOf ``Int then return (mkConst ``integers, mkConst ``encodeInt)
  if t.isConstOf ``Bool then return (mkConst ``bits, mkConst ``Json.bool)
  if t.isAppOfArity ``List 1 || t.isAppOfArity ``Array 1 then
    let elem ← whnf t.appArg!
    let (xs, encode) ←
      if elem.isConstOf ``Nat then pure (mkConst ``natLists, mkConst ``encodeNat)
      else if elem.isConstOf ``Int then pure (mkConst ``intLists, mkConst ``encodeInt)
      else if elem.isConstOf ``Bool then pure (mkConst ``boolLists, mkConst ``Json.bool)
      else throwError "unsupported element type {elem}"
    if t.isAppOf ``Array then
      return (← mkAppM ``asArrays #[xs], ← mkAppM ``encodeArray #[encode])
    return (xs, ← mkAppM ``encodeList #[encode])
  throwError "unsupported data type {ty}"

private def decision (p : Expr) : MetaM Expr := do
  let mut q := p
  for _ in [:8] do
    if let some d ← observing? (mkDecide q) then
      let d ← instantiateMVars d
      if !d.hasMVar then return d
    let some next ← unfoldDefinition? q (ignoreTransparency := true) | break
    q := next.headBeta
  throwError "no executable Decidable instance for {p}"

-- Build f a ... with exact, input-specific proof arguments. A false
-- precondition rejects the row before the postcondition is even evaluated.
private partial def buildCheck (app ty : Expr) (values : List Expr) : MetaM Expr := do
  if !ty.isForall then
    if !values.isEmpty then throwError "inconsistent parameter count"
    if ← isDefEq ty (mkSort .zero) then return ← decision app
    if ← isDefEq ty (mkConst ``Bool) then return app
    throwError "expected a Prop or Bool postcondition"
  let t := ty.bindingDomain!
  if ← isProp t then
    let d ← decision t
    let fn ← withLocalDeclD `h t fun h => do
      let next ← buildCheck (mkApp app h) (ty.bindingBody!.instantiate1 h) values
      mkLambdaFVars #[h] next
    return mkApp3 (mkConst ``guardProof) t d.appArg! fn
  let val :: rest := values | throwError "missing data parameter"
  buildCheck (mkApp app val) (ty.bindingBody!.instantiate1 val) rest

private def prepare (n : Name) (output : String) (budget : Nat) (tag : String) : MetaM Expr := do
  let .defnInfo d ← getConstInfo n | throwError "expected a definition"
  unless d.safety == .safe && d.levelParams.isEmpty do throwError "unsafe or polymorphic declaration"
  let arr ← mkAppM ``Array #[mkConst ``Nat]
  withLocalDeclD `row arr fun row => do
    forallTelescope d.type fun args _ => do
      if args.size > 16 then throwError "more than 16 parameters"
      let mut index := none
      let mut fields := #[]
      let mut values := #[]
      for arg in args do
        let decl ← arg.fvarId!.getDecl
        if ← isProp decl.type then continue
        if decl.type.hasFVar || decl.binderInfo == .instImplicit then
          throwError "dependent data or instance parameter"
        let name := decl.userName.toString
        if name == output then
          if index.isSome then throwError "duplicate output name"
          index := some fields.size
        let (xs, encode) ← domain decl.type
        let ty := (← ppExpr decl.type).pretty
        fields := fields.push (← mkAppM ``field #[mkStrLit name, mkStrLit ty, xs, encode])
        values := values.push (← mkAppM ``pick #[xs, mkNatLit values.size, row])
      let some idx := index | throwError "output is not a data binder"
      let accept ← mkLambdaFVars #[row] (← buildCheck (mkConst n) d.type values.toList)
      let fs ← mkArrayLit (mkConst ``Field) fields.toList
      mkAppM ``runSearch #[fs, mkNatLit idx, accept, mkNatLit budget, mkStrLit tag]

elab "sa_ambiguity% " decl:ident output:str budget:num tag:str : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo decl
  try
    prepare n output.getString budget.getNat tag.getString
  catch ex =>
    throwError "SA_AMBIGUITY_UNSUPPORTED {ex.toMessageData}"

end SAAmbiguity
