import VerinaBatch

namespace VerifyVerina

-- The Nat lower bound is tautological, but the two subtractions still force the digit.
theorem digit_iff (n r : Nat) (h : B11.lastDigit_precond n) :
    B11.lastDigit_postcond n r h ↔ r = n % 10 := by
  unfold B11.lastDigit_postcond
  omega

-- The search on A74 found two results on [], which is outside the task domain.
theorem empty_invalid : ¬ A74.solution_precond [] := by decide

theorem valid_unique (nums : List Nat) (h : A74.solution_precond nums)
    (r s : Nat) (hr : A74.solution_postcond nums r) (hs : A74.solution_postcond nums s) :
    r = s := by
  exact (hr h).2.trans (hs h).2.symm

-- Check the automatically found witness against the actual postcondition.
theorem even_order :
    B34.findEvenNumbers_postcond #[0,0,2] #[0,0,2] trivial ∧
    B34.findEvenNumbers_postcond #[0,0,2] #[0,2,0] trivial ∧
    B34.findEvenNumbers #[0,0,2] trivial = #[0,0,2] ∧
    B34.findEvenNumbers #[0,0,2] trivial ≠ #[0,2,0] := by
  decide +kernel

#print axioms digit_iff
#print axioms empty_invalid
#print axioms valid_unique
#print axioms even_order

end VerifyVerina
