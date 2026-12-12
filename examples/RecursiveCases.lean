import Lean

namespace RecursiveCases

-- The recursive argument really matters in the base case.
def usedAtBase (n value : Nat) : Nat :=
  match n with
  | 0 => value
  | k + 1 => usedAtBase k value + 1

-- The argument matters only in the recursive branch.
def usedInStep (n value : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => usedInStep k value + value

-- Each recursive call changes the value that will be inspected at the base.
def changedBeforeBase (n value : Nat) : Nat :=
  match n with
  | 0 => value
  | k + 1 => changedBeforeBase k (value + 1)

-- The parameter occurs in the base expression but cancels arithmetically.
def cancelBase (n value : Nat) : Nat :=
  match n with
  | 0 => value - value
  | k + 1 => cancelBase k value + 1

-- The parameter cancels at every recursive step.
def cancelStep (n value : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => cancelStep k value + (value - value) + 1

-- Cancellation of one occurrence must not hide a remaining use at the base.
def cancelButUsed (n value : Nat) : Nat :=
  match n with
  | 0 => (value - value) + value
  | k + 1 => cancelButUsed k value + 1

-- Subtracting different variables is not a self-subtraction rewrite.
def distinctSub (n left right : Nat) : Nat :=
  match n with
  | 0 => left - right
  | k + 1 => distinctSub k left right + 1

-- A non-recursive self-subtraction should also be checked.
def nonrecCancel (value : Nat) : Nat := value - value

-- The ignored parameter is passed through unchanged, including at the base.
def unused (n ignored : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => unused k ignored + 1

-- The first function does not read value directly, but its mutual peer does.
mutual
  def mutualLeft (n value : Nat) : Nat :=
    match n with
    | 0 => 0
    | k + 1 => mutualRight k value
  def mutualRight (n value : Nat) : Nat :=
    match n with
    | 0 => value
    | k + 1 => mutualLeft k value
end

end RecursiveCases
