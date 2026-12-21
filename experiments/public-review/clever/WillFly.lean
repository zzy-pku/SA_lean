import CleverRelations

-- trishullab/clever @ 8348039a, human_eval/problem_72.lean. See ../../clever/CLEVER-LICENSE.
namespace C72
-- The next implementation and theorem are verbatim upstream lines 62-101.
def implementation (q: List Int) (w: Int) : Bool :=
-- end_def implementation_signature
-- start_def implementation
(List.Palindrome q) ∧ (List.sum q ≤ w)
-- end_def implementation

-- Uncomment the following test cases after implementing the function
-- start_def test_cases
-- #test implementation [3, 2, 3] 9 = True
-- #test implementation [1, 2] 5 = False
-- #test implementation [3] 5 = True
-- #test implementation [3, 2, 3] 1 = False
-- #test implementation [1, 2, 3] 6 = False
-- #test implementation [5] 5 = True
-- end_def test_cases



-- start_def correctness_definition
theorem correctness
(q: List Int) (w: Int)
: problem_spec implementation q w
:=
-- end_def correctness_definition
-- start_def correctness_proof
by
unfold problem_spec
let result := implementation q w
use result
simp [result]
simp [implementation]
apply And.intro
intro h_is_palindrome h_q_sum
assumption
apply And.intro
intro h_palindrome
simp [h_palindrome]
intro h_q_sum h_palindrome
assumption
-- end_def correctness_proof

#print axioms correctness
theorem alwaysFalse (q : List Int) (w : Int) : problem_spec (fun _ _ => false) q w := by
  refine ⟨_, rfl, ?_⟩
  simp

theorem permitted_on_true_case : problem_spec (fun _ _ => false) [3] 5 :=
  alwaysFalse _ _

theorem different_answer : implementation [3] 5 = true := by
  unfold implementation
  decide +kernel
#print axioms alwaysFalse
#print axioms permitted_on_true_case
#print axioms different_answer
end C72
