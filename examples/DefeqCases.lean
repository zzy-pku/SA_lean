import Lean

namespace DefeqCases

-- Lean-blaster currently cannot translate the Fin argument to this opaque helper.
opaque readIndex (n : Nat) (i : Fin (n + 1)) : Nat := i.val

def countdown (n x : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => countdown k x

-- The parameter occurs in the body, but a fixed number of recursive steps
-- reduces countdown 3 x to zero for every x.
def hiddenRec (x : Nat) : Nat :=
  readIndex (countdown 3 x) ⟨0, by simp [countdown]⟩

def sensitiveCountdown (n x : Nat) : Nat :=
  match n with
  | 0 => x
  | k + 1 => sensitiveCountdown k x

-- Negative control: the value propagated to the base case affects the output.
def sensitiveRec (x : Nat) : Nat :=
  let n := sensitiveCountdown 3 x
  readIndex n ⟨n, Nat.lt_succ_self n⟩

opaque opaqueDiscard (_x : Nat) : Nat := 0

-- Runtime output is constant, but default definitional equality cannot unfold
-- opaqueDiscard. The candidate must stay unresolved rather than be guessed.
def hiddenOpaque (x : Nat) : Nat :=
  readIndex (opaqueDiscard x) ⟨0, by simp⟩

def unused (_x : Nat) : Nat := readIndex 0 ⟨0, by decide⟩

end DefeqCases
