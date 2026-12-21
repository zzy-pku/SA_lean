import Std

/- Self-contained demonstrations for the course tool. This file has no dependency
   on the analyzer, a solver, downloads, or unproved intermediate lemmas. -/
namespace AuditDemo

-- The right alternative requires a nonempty list and a present result.
-- Consequently the left alternative already succeeds whenever it does.
def longest (xs : List String) (r : Option String) : Prop :=
  (r = none ↔ xs.length = 0) ∨
    (∃ x, r = some x ∧ x ∈ xs ∧ ∀ y ∈ xs, y.length ≤ x.length)

def longestChecked (xs : List String) (r : Option String) : Prop :=
  (r = none ∧ xs.length = 0) ∨
    (∃ x, r = some x ∧ x ∈ xs ∧ ∀ y ∈ xs, y.length ≤ x.length)

-- These two assertions check an observed symptom independently of the engine.
theorem acceptsOutsider : longest ["a", "bbb"] (some "xx") :=
  Or.inl (by simp)

theorem rejectsOutsider : ¬ longestChecked ["a", "bbb"] (some "xx") := by
  simp [longestChecked]

def lowerBound (n : Nat) : Prop := 8 ≤ n ∧ 3 ≤ n
def emptyGuard (n : Nat) : Prop := (n < 3 ∧ 5 ≤ n) → n = 42

def shipping (weight : Int) : Int :=
  if weight ≥ 5 then (if weight < 3 then 100 else weight + 2) else 0

def credit (price fee : Int) : Int := price + fee
def debit (total fee : Int) : Int := total - fee

def payable (price fee : Int) : Int := debit (credit price fee) fee
def payableChecked (price fee : Int) : Int := debit (credit price (2 * fee)) fee

def check (mode amount noise : Int) : Prop :=
  mode = 0 ∨ amount + 2 * noise - noise - noise = 7

def bypass (a b c : Int) : Prop :=
  check ((a + b) + (a - b) - 2 * a) (a + b) c

-- An output with only an upper bound does not specify the exact change.
def change (paid : Nat) (result : Nat) : Prop := result ≤ paid
def changeChecked (paid : Nat) (result : Nat) : Prop := result = paid - 1

end AuditDemo
