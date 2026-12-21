import Proposed

-- Check the very same counterexamples, independently of alert counts.
namespace ProposedReview
theorem area_reject_zero : ¬ R45.problem_spec (fun _ _ => 0) 5 3 := by
  rintro ⟨_, rfl, h⟩
  exact (show ¬ ((2 * (0 : Rat)) / 5 = 3) by decide +kernel) (h.2 (by decide))

theorem odd_reject_zero : ¬ R85.problem_spec (fun _ => 0) [4,2,6,7] := by
  rintro ⟨_, rfl, h⟩
  have bad := h.2 (by decide)
  simp at bad

theorem sorted_reject_true : ¬ R126.problem_spec (fun _ => true) [1,3,2,4,5] := by
  rintro ⟨_, rfl, h⟩
  exact (show ¬ List.Pairwise (· ≤ ·) ([1,3,2,4,5] : List Int) by decide) (h.1 rfl)

theorem base_reject_bad_digit : ¬ R44.problem_spec (fun _ _ => "1!!!") 8 2 := by
  rintro ⟨_, rfl, h⟩
  have bad := ((h (by decide)).1 1 (by decide)).2
  exact (show ¬ ('0' ≤ '!') by decide) bad

theorem no_small_accept_zero : R122.problem_spec (fun _ _ => 0) [111] 1 := by
  refine ⟨_, rfl, ?_⟩
  intro _ _ _ _
  refine Or.inl ⟨?_, rfl⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  decide

theorem punctuation_reject_true : ¬ R134.problem_spec (fun _ => true) "!" := by
  have hs : "!".splitOn " " = ["!"] := by
    rw [String.splitOn, if_neg (by decide), String.splitOnAux,
        if_neg (by decide), if_neg (by decide), String.splitOnAux,
        if_pos (by decide)]
    decide +kernel
  rintro ⟨_, rfl, h⟩
  simp only [hs] at h
  exact (show ¬ (0 ≤ (("!".get 0).toLower.toNat : Int) - ('a'.toNat : Int)) by decide +kernel)
    ((h.mp True.intro).2.1)

theorem rotation_reject_true : ¬ R109.problem_spec (fun _ => true) [3,5,4,1,2] := by
  rintro ⟨_, rfl, h⟩
  obtain ⟨i, ys, ⟨hl, _, hi, he⟩, hs⟩ := (h.2 (by decide)).mp rfl
  change 5 = ys.length at hl
  change i < 5 at hi
  have inc (a b : Nat) (ab : a < b) (hb : b < 5) :
      ([3,5,4,1,2] : List Int)[(a + 5 - i) % 5]! ≤
      ([3,5,4,1,2] : List Int)[(b + 5 - i) % 5]! := by
    have ha' : a < ys.length := by omega
    have hb' : b < ys.length := by omega
    have hx := he a ⟨Nat.zero_le _, ha'⟩
    have hy := he b ⟨Nat.zero_le _, hb'⟩
    have hxy := hs.rel_get_of_lt (a := ⟨a,ha'⟩) (b := ⟨b,hb'⟩) ab
    rw [getElem!_pos ys a ha'] at hx
    rw [getElem!_pos ys b hb'] at hy
    exact le_trans (le_of_eq hx.symm) (le_trans hxy (le_of_eq hy))
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with e | e | e | e | e <;> subst i
  · exact (show ¬ (([3,5,4,1,2] : List Int)[(1 + 5 - 0) % 5]! ≤
        ([3,5,4,1,2] : List Int)[(2 + 5 - 0) % 5]!) by decide) (inc 1 2 (by decide) (by decide))
  · exact (show ¬ (([3,5,4,1,2] : List Int)[(2 + 5 - 1) % 5]! ≤
        ([3,5,4,1,2] : List Int)[(3 + 5 - 1) % 5]!) by decide) (inc 2 3 (by decide) (by decide))
  · exact (show ¬ (([3,5,4,1,2] : List Int)[(3 + 5 - 2) % 5]! ≤
        ([3,5,4,1,2] : List Int)[(4 + 5 - 2) % 5]!) by decide) (inc 3 4 (by decide) (by decide))
  · exact (show ¬ (([3,5,4,1,2] : List Int)[(0 + 5 - 3) % 5]! ≤
        ([3,5,4,1,2] : List Int)[(1 + 5 - 3) % 5]!) by decide) (inc 0 1 (by decide) (by decide))
  · exact (show ¬ (([3,5,4,1,2] : List Int)[(0 + 5 - 4) % 5]! ≤
        ([3,5,4,1,2] : List Int)[(1 + 5 - 4) % 5]!) by decide) (inc 0 1 (by decide) (by decide))

#print axioms rotation_reject_true
#print axioms area_reject_zero
#print axioms odd_reject_zero
#print axioms sorted_reject_true
#print axioms base_reject_bad_digit
#print axioms no_small_accept_zero
#print axioms punctuation_reject_true
end ProposedReview
