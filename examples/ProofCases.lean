import Lean

namespace ProofCases

def check (x y : Int) : Prop := x = 0 ∨ y = 7

-- Both arguments matter globally. This call is true even without a hypothesis.
theorem cancelled (a : Int) : check (a - a) a :=
  Or.inl (Int.sub_self a)

-- The first argument is fixed by the hypothesis.
theorem constrained (a : Int) (h : a = 0) : check a 8 :=
  Or.inl h

-- No argument can satisfy the premise, so both universal conclusions hold.
theorem impossible (a : Int) (h : check 1 8) : check a 8 := by
  simp [check] at h

-- Unused definitions and anonymous examples are not roots.
def unrelated (x : Int) : Prop := x = 3
example : unrelated 3 := rfl

end ProofCases
