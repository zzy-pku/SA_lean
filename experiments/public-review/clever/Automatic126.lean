import CleverAll

set_option maxHeartbeats 400000 in
theorem saAuditChecked_1fe27ad643a10000c4aeb015 : ∀ (impl : List ℤ → Bool) (lst : List ℤ), C126.problem_spec impl lst := by
  intros
  first
  | rfl
  | (simp [C126.problem_spec] <;> omega)
  | (simp [C126.problem_spec] <;> omega)

-- Only the imports and axiom reporting wrapper differ from the generated proof.
#print axioms saAuditChecked_1fe27ad643a10000c4aeb015
