import Lean

/- Standalone course project pilot for Lean 4.24.0.
   Run this file with lean. The analysis does not use the proofs below.
   For an imported declaration, use: run_meta do discard <| RedundantOr.scan ``My.spec
   Each alternative is evaluated independently. Do not remove both together. -/

/- Conservative flow analysis for redundant alternatives in Lean propositions.
   A state records List.isEmpty or Option.isNone on data expressions,
   or the truth value of an opaque proposition. A list of states denotes
   their disjunction. Unknown predicates have no assumed truth value. -/
open Lean Meta

namespace RedundantOr

abbrev State := List (Expr × Bool)
abbrev States := List State

def constrain (ss : States) (key : Expr) (value : Bool) : States :=
  ss.filterMap fun s =>
    match s.lookup key with
    | some old => if old == value then some s else none
    | none => some ((key, value) :: s)

-- An equality to some v implies "some", but its negation does not imply none.
private def testEq (ss : States) (lhs rhs : Expr) (want : Bool) : MetaM States := do
  if rhs.isAppOfArity ``Option.none 1 then
    return constrain ss lhs want
  if rhs.isAppOfArity ``Option.some 2 && want then
    return constrain ss lhs false
  if rhs.isAppOfArity ``List.nil 1 then
    return constrain ss lhs want
  if lhs.isAppOfArity ``List.length 2 then
    if ← withReducible (isDefEq rhs (mkNatLit 0)) then
      return constrain ss lhs.appArg! want
  return ss

-- Compute a superset of states in which e can have the requested truth value.
-- Reaching a budget limit loses precision. It never rules out a real path.
private def refineStates (e : Expr) (want : Bool) (ss : States) (fuel : Nat) : MetaM States := do
  match fuel with
  | 0 => return ss
  | k+1 =>
    if ss.isEmpty || ss.length > 64 then return ss
    let e := e.headBeta.consumeMData
    if e.isLet then return ← refineStates (e.letBody!.instantiate1 e.letValue!) want ss k
    if e.isConstOf ``False then return if want then [] else ss
    if e.isConstOf ``True then return if want then ss else []
    if e.isAppOfArity ``Not 1 then return ← refineStates e.appArg! (!want) ss k
    -- Keep identical opaque propositions correlated even when no other rule applies.
    let ss := constrain ss e want
    if e.isAppOfArity ``Eq 3 then
      let (a,b) := (e.appFn!.appArg!, e.appArg!)
      return ← testEq (← testEq ss a b want) b a want
    if e.isAppOfArity ``Membership.mem 5 && want then
      let args := e.getAppArgs
      if args[2]!.isAppOfArity ``List.instMembership 1 then
        return constrain ss args[3]! false
    if e.isAppOfArity ``Exists 2 && want && e.appArg!.isLambda then
      let body := e.appArg!
      return ← withLocalDeclD body.bindingName! body.bindingDomain! fun x => do
        let ext ← refineStates (body.bindingBody!.instantiate1 x) true ss k
        return ext.map fun s => s.filter fun (key, _) => !key.containsFVar x.fvarId!
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
      let (a,b) := (e.appFn!.appArg!, e.appArg!)
      if e.isAppOf ``Iff then
        let t ← refineStates b want (← refineStates a true ss k) k
        let f ← refineStates b (!want) (← refineStates a false ss k) k
        return t ++ f
      if want == e.isAppOf ``And then
        return ← refineStates b want (← refineStates a want ss k) k
      return (← refineStates a want ss k) ++ (← refineStates b want ss k)
    return ss

-- To remove a disjunct, rule out states where only that disjunct holds.
private partial def visit (e : Expr) (fuel : Nat) : MetaM Nat := do
  if fuel == 0 then throwError "traversal depth limit"
  let k := fuel - 1
  let e := e.headBeta.consumeMData
  if e.isLet then return ← visit (e.letBody!.instantiate1 e.letValue!) k
  if e.isLambda || e.isForall then
    return ← withLocalDeclD e.bindingName! e.bindingDomain! fun x =>
      visit (e.bindingBody!.instantiate1 x) k
  unless e.isApp do return 0
  let mut hits := 0
  if e.isAppOfArity ``Or 2 then
    let (a,b) := (e.appFn!.appArg!, e.appArg!)
    for (side, dropExpr, keepExpr) in [("right", b, a), ("left", a, b)] do
      let before ← refineStates dropExpr true [[]] 24
      let after ← refineStates keepExpr false before 24
      if after.isEmpty then
        logInfo m!"Redundant {side} alternative. Remaining condition: {keepExpr}\nRemoved: {dropExpr}"
        logInfo m!"Abstract states: alternative true = {before.length}, also requiring the other false = 0"
        if let [s] := before then
          for (key, flag) in s do
            let ty ← inferType key
            if ty.isAppOf ``List || ty.isAppOf ``Option then
              let label := if ty.isAppOf ``List then (if flag then "empty" else "nonempty")
                           else (if flag then "none" else "some")
              logInfo m!"Fact: {key} is {label}"
        hits := hits + 1
  for arg in e.getAppArgs do
    hits := hits + (← visit arg k)
  return hits

def scan (decl : Name) : MetaM Nat := do
  let some body := (← getConstInfo decl).value? | throwError "no body for {decl}"
  let n ← visit body 160
  logInfo m!"{decl}: {n} redundant alternative(s)"
  return n

end RedundantOr

-- Local test fixture. Original problem_spec with an enclosing namespace.
-- Source: https://github.com/trishullab/clever/blob/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4/human_eval/problem_12.lean#L19-L35
namespace C12
def problem_spec
-- function signature
(implementation: List String → Option String)
-- inputs
(strings: List String) :=
-- spec
let spec (result: Option String) :=
  (result = none ↔ strings.length = 0) ∨
  (∃ longest, result = some longest ∧
  longest ∈ strings ∧
  ∀ s, s ∈ strings → s.length ≤ longest.length →
  (∃ i, i < strings.length ∧
  strings[i]! = longest ∧ ∀ j < i, strings[j]!.length < longest.length));
-- program termination
∃ result, implementation strings = result ∧
spec result
end C12

namespace Pilot
def distinct (xs : List String) (r : Option String) : Prop :=
  (r = none ∧ xs.length = 0) ∨ (∃ x, r = some x ∧ x ∈ xs)
def missingMem (xs : List String) (r : Option String) : Prop :=
  (r = none ↔ xs.length = 0) ∨ (∃ x, r = some x)
def unknownPred (P Q : Nat → Prop) (n : Nat) : Prop := P n ∨ Q n
def reversed (r : Option Nat) : Prop := (r = some 9) ∨ ¬ (r = none)
def unrelated (xs ys : List String) (r : Option String) : Prop :=
  (r = none ↔ xs.length = 0) ∨ (∃ x, r = some x ∧ x ∈ ys)
def logic (p q : Prop) : Prop := p ∨ (q ∧ p)
def negSome (r : Option Nat) : Prop := (r = none) ∨ ¬ (r = some 1)
def negSomeControl (r : Option Nat) : Prop := (r = some 1) ∨ ¬ (r = some 1)
run_meta do
  for (name, expected) in [(``C12.problem_spec, 1), (``distinct, 0), (``missingMem, 0),
                           (``unknownPred, 0), (``reversed, 1), (``unrelated, 0),
                           (``logic, 1), (``negSome, 1), (``negSomeControl, 0)] do
    let actual ← RedundantOr.scan name
    unless actual == expected do throwError "regression for {name}: expected {expected}, got {actual}"
end Pilot

-- Independent, manually written checks of the finding, not proof generation.
namespace Pilot

theorem redundant (impl : List String → Option String) (xs : List String) :
    C12.problem_spec impl xs ↔ (impl xs = none ↔ xs.length = 0) := by
  constructor
  · rintro ⟨_, rfl, ha | ⟨x, hx, hmem, _⟩⟩
    · exact ha
    · rw [hx]
      cases xs <;> simp_all
  · exact fun h => ⟨_, rfl, Or.inl h⟩

theorem bogus : C12.problem_spec (fun _ => some "zzz") ["a", "bb", "ccc"] := by
  rw [redundant]
  simp

theorem rejects : ¬ C12.problem_spec (fun _ => none) ["a", "bb", "ccc"] := by
  rw [redundant]
  simp

#print axioms redundant
#print axioms bogus
#print axioms rejects
end Pilot
