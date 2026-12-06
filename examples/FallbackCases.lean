import Lean

namespace FallbackCases

def sum (x y : Nat) : Nat := x + y
def applyAt (f : Nat → Nat) (n : Nat) : Nat := f n
def applyBinary (f : Nat → Nat → Nat) : Nat := f 0 1
def invoke (h : (Nat → Nat) → Nat) : Nat := h (fun x => x + 1)
def functionDifference (f : Nat → Nat) : Nat := f 1 - f 0
def higherDifference (h : (Nat → Nat) → Nat) : Nat := h (fun _ => 1) - h (fun _ => 0)
def intFunctionDifference (f : Int → Nat) : Nat := f 1 - f 0
def genericHigherDifference (h : (Int → Nat) → Nat) : Nat := h (fun _ => 1) - h (fun _ => 0)
def applyPredicate (p : Nat → Prop) : Prop := p 0
def stable (_x : Nat) : Nat := 7
def listLength (xs : List Nat) : Nat := xs.length
unsafe def unsafeId (x : Nat) : Nat := x
def predicate (x : Int) : Prop := x = 0
def indirectPredicate (x : Int) : Prop := predicate x ∨ x = 1
def existsPredicate (n : Nat) : Prop := ∃ x : Nat, x * x = n

opaque readIndex (n : Nat) (i : Fin (n + 1)) : Nat := i.val
opaque fixedIndex (n : Nat) (i : Fin (n + 1)) : Nat := 7
def indexedCall (n : Nat) : Nat := readIndex n ⟨n, Nat.lt_succ_self n⟩
def indexedStable (n : Nat) : Nat := fixedIndex n ⟨n, Nat.lt_succ_self n⟩
def indexedHigher (f : Nat → Nat) : Nat :=
  let n := f 0
  readIndex n ⟨n, Nat.lt_succ_self n⟩
def indexedHigherOrder (h : (Nat → Nat) → Nat) : Nat :=
  let n := h (fun x => x + 1)
  readIndex n ⟨n, Nat.lt_succ_self n⟩

end FallbackCases
