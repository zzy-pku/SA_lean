import Init.Data.Nat.Bitwise.Lemmas

/- Independent witness for the guard of the case split in Nat.div2Induction.
   The full induction principle still applies to zero. The local branch begins
   after n_pos : n > 0 has been introduced. -/
namespace PublicLibraryReview

theorem noZeroBranch (n : Nat) (n_pos : n > 0) : ¬ n = 0 :=
  Nat.ne_of_gt n_pos

-- The original declaration handles n = 0 via the unrestricted outer argument.
theorem zeroInput : (0 : Nat) = 0 := by
  apply Nat.div2Induction (motive := fun n => n = n) 0
  intro n _
  rfl

#print axioms noZeroBranch
#print axioms zeroInput
end PublicLibraryReview
