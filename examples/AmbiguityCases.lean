import Std

/- Examples for the opt-in output-uniqueness check. The array conditions
   illustrate why first-occurrence checks do not preserve all repetitions. -/
namespace AmbiguityCases

def tooLoose (x : Nat) (answer : Nat) : Prop :=
  x ≤ answer ∧ answer ≤ x + 1

def exact (x : Nat) (answer : Nat) : Prop := answer = x + 1

def guarded (x y : Int) (_ : 0 < x) : Prop := x < y

def impossible (x _y : Int) (_ : x > 0 ∧ x < 0) : Prop := True

def guardedArrayPre (_xs : Array Int) : Prop := True

-- An intentionally weak specification for preserving order. Equal length
-- and equal multiplicities do not distinguish every placement of duplicates.
def firstIndices (xs result : Array Int) (_ : guardedArrayPre xs) : Prop :=
  xs.size = result.size ∧
  xs.all (fun v => xs.toList.count v == result.toList.count v) ∧
  xs.all (fun a => xs.all (fun b =>
    decide (xs.toList.idxOf a ≤ xs.toList.idxOf b →
            result.toList.idxOf a ≤ result.toList.idxOf b)))

def sameOrder (xs result : Array Int) (_ : guardedArrayPre xs) : Prop := xs = result

def booleanList (result xs : List Bool) : Bool := result.length == xs.length

def higherOrder (f : Nat → Nat) (result : Nat) : Prop := result = f 0

end AmbiguityCases
