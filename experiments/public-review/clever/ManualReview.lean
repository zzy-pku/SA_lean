import CleverAll

namespace ManualReview

-- The independent proofs below use the original problem_spec definitions.
-- Removing a 0 ≤ n test on a Nat is behavior preserving; this is not
-- evidence of an error in the seven reported lower-bound sites.
theorem nat_lower_bound (n : Nat) : 0 ≤ n := Nat.zero_le n

-- 12: already known from the earlier pilot, here checked on the scanned definition.
theorem longest_content_unused (f : List String → Option String) (xs : List String) :
    C12.problem_spec f xs ↔ (f xs = none ↔ xs.length = 0) := by
  constructor
  · rintro ⟨_, rfl, ha | ⟨x, hx, hmem, _⟩⟩
    · exact ha
    · rw [hx]
      cases xs <;> simp_all
  · exact fun h => ⟨_, rfl, Or.inl h⟩

-- 45: the nonzero-base branch can never constrain the area.
theorem area_iff (f : Rat → Rat → Rat) (a h : Rat) :
    C45.problem_spec f a h ↔ (a = 0 → f a h = 0) := by
  constructor
  · rintro ⟨_, rfl, ok⟩ ha
    exact (ok ha).1
  · intro ok
    exact ⟨_, rfl, fun ha => ⟨ok ha, fun hn => False.elim (hn ha)⟩⟩

theorem zero_area_always_accepted (a h : Rat) :
    C45.problem_spec (fun _ _ => 0) a h :=
  (area_iff _ _ _).2 (fun _ => rfl)

example : (0 : Rat) ≠ 15/2 := by decide +kernel

-- 85: the nested contradictory premise removes every constraint.
theorem odd_index_arbitrary (f : List Int → Int) (xs : List Int) :
    C85.problem_spec f xs := by
  refine ⟨_, rfl, ?_⟩
  intro h impossible
  exact False.elim ((Nat.ne_of_gt impossible.2) h)

example : C85.problem_spec (fun _ => 0) [4,2,6,7] :=
  odd_index_arbitrary _ _

-- 126: the nested premise requires both a proposition and its negation.
theorem sorted_arbitrary (f : List Int → Bool) (xs : List Int) :
    C126.problem_spec f xs := by
  refine ⟨_, rfl, ?_⟩
  intro _ _ impossible
  exact False.elim (impossible.1 impossible.2)

example : C126.problem_spec (fun _ => true) [1,3,2,4,5] :=
  sorted_arbitrary _ _

-- 110: "YES" is always admissible, including the explicit negative test.
theorem exchange_yes (xs ys : List Int) :
    C110.problem_spec (fun _ _ => "YES") xs ys := by
  refine ⟨_, rfl, ?_⟩
  intro _ _
  refine ⟨fun _ => rfl, ?_, fun h => h.1 rfl⟩
  intro impossible
  exact False.elim ((show "YES" ≠ "NO" by decide) impossible)

example : C110.problem_spec (fun _ _ => "YES") [1,2,3,4] [1,5,3,4] :=
  exchange_yes _ _

-- 44: the map from non-digits to Nat clips negative differences to zero.
theorem base_illegal_symbol :
    C44.problem_spec (fun _ _ => "1!!!") 8 2 := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro i hi _
  change i < 4 at hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with h | h | h | h <;> subst i <;> decide

-- 134: a punctuation mark is forced to be classified as a letter.
theorem splitBang : "!".splitOn " " = ["!"] := by
  rw [String.splitOn, if_neg (by decide), String.splitOnAux,
      if_neg (by decide), if_neg (by decide), String.splitOnAux,
      if_pos (by decide)]
  decide +kernel

theorem checkBang : "!".length = 1 ∧
    (0 ≤ ("!".get 0).toLower.toNat - 'a'.toNat ∧
       ("!".get 0).toLower.toNat - 'a'.toNat ≤ 25) := by decide +kernel

theorem punctuation_accepted :
    C134.problem_spec (fun _ => true) "!" := by
  refine ⟨_, rfl, ?_⟩
  simp only [splitBang]
  exact ⟨fun _ => checkBang, fun _ => True.intro⟩

theorem punctuation_correct_rejected :
    ¬ C134.problem_spec (fun _ => false) "!" := by
  rintro ⟨_, rfl, ok⟩
  simp only [splitBang] at ok
  exact (show false ≠ true by decide) (ok.mpr checkBang)

-- 109: the alerted 0 ≤ i, 0 ≤ j are harmless. A separate error in
-- the same indexing expression clips j-i before applying modulo.
theorem fake_rotation :
    C109.problem_spec (fun _ => true) [3,5,4,1,2] := by
  refine ⟨_, rfl, ?_⟩
  constructor
  · intro _
    refine ⟨4, [3,3,3,3,3], ⟨rfl, Nat.zero_le _, by decide, ?_⟩, by change List.Pairwise (· ≤ ·) ([3,3,3,3,3] : List Int); decide⟩
    intro j hj
    have h : j < 5 := hj.2
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases cases with e | e | e | e | e <;> subst j <;> decide
  · intro _
    exact ⟨by simp, rfl⟩

-- 122: the alert itself is a routine Nat lower bound. A separate
-- unconditional existential rejects valid inputs with no selected number.
theorem no_small_entry (f : List Int → Nat → Int) :
    ¬ C122.problem_spec f [111] 1 := by
  rintro ⟨_, _, ok⟩
  obtain ⟨i, hi, hsize, _⟩ := (ok (by decide) (by decide) (by decide) (by decide)).2
  have : i = 0 := by omega
  subst i
  exact (show ¬ (([111] : List Int)[0]! ≤ 99) by decide) hsize

-- 5: both a correct singleton and an incorrect trailing delimiter pass.
theorem singleton_witness :
    C5.problem_spec (fun _ _ => [0]) [0] 0 ∧
    C5.problem_spec (fun _ _ => [0,0]) [0] 0 := by
  constructor <;> refine ⟨_, rfl, ?_⟩ <;> decide +kernel

theorem singleton_intersperse : ([0] : List Int).intersperse 0 = [0] := by decide

-- 35: the alert arose only on the empty list. On any nonempty list,
-- compare the two maximum witnesses in both directions.
theorem max_unique (f g : List Int → Int) (xs : List Int) (h : 0 < xs.length) :
    C35.problem_spec f xs → C35.problem_spec g xs → f xs = g xs := by
  rintro ⟨_, rfl, p⟩ ⟨_, rfl, q⟩
  obtain ⟨high1, i, hi, eq1⟩ := p h
  obtain ⟨high2, j, hj, eq2⟩ := q h
  exact le_antisymm (eq1 ▸ high2 i hi) (eq2 ▸ high1 j hj)

-- 68: a length-three answer violates the stated two-element format.
theorem pluck_witness :
    C68.problem_spec (fun _ => [0,0]) [0] ∧
    C68.problem_spec (fun _ => [0,1,0]) [0] := by
  constructor <;> refine ⟨_, rfl, ?_⟩ <;> decide +kernel

-- 69: on a legal singleton, the sentinel -1 is incorrectly accepted.
theorem singleton_search :
    C69.problem_spec (fun _ => -1) [1] ∧
    C69.problem_spec (fun _ => 1) [1] := by
  constructor <;> refine ⟨_, rfl, ?_⟩ <;> decide +kernel

-- 159: the two totals are inconsistent with conservation of carrots.
theorem carrots_witness :
    C159.problem_spec (fun _ _ _ => [0,0]) 0 0 0 ∧
    C159.problem_spec (fun _ _ _ => [0,1]) 0 0 0 := by
  constructor <;> refine ⟨_, rfl, ?_⟩ <;> decide

-- 30: both orders satisfy the spec, including on an official test input.
theorem reversed_filter :
    C30.problem_spec (fun _ => [6,5,2]) [-1,2,-4,5,6] := by
  refine ⟨_, rfl, ?_⟩
  decide

#print axioms nat_lower_bound
#print axioms longest_content_unused
#print axioms area_iff
#print axioms zero_area_always_accepted
#print axioms odd_index_arbitrary
#print axioms sorted_arbitrary
#print axioms exchange_yes
#print axioms base_illegal_symbol
#print axioms punctuation_accepted
#print axioms punctuation_correct_rejected
#print axioms fake_rotation
#print axioms no_small_entry
#print axioms singleton_witness
#print axioms max_unique
#print axioms singleton_intersperse
#print axioms pluck_witness
#print axioms singleton_search
#print axioms carrots_witness
#print axioms reversed_filter
-- Additional reproductions on boundary inputs and explicit upstream tests.
theorem base_empty (x b : Nat) (h : 0 < b ∧ b ≤ 10) :
    C44.problem_spec (fun _ _ => "") x b := by
  refine ⟨_, rfl, h, ?_⟩
  intro i hi
  change i < 0 at hi
  exact False.elim (Nat.not_lt_zero _ hi)

theorem singleton_official :
    C5.problem_spec (fun _ _ => [1,4]) [1] 4 ∧
    ([1] : List Int).intersperse 4 = [1] := by
  exact ⟨⟨_, rfl, by decide +kernel⟩, by decide⟩

theorem rejects_empty_rotation : ¬ C109.problem_spec (fun _ => true) [] := by
  rintro ⟨_, rfl, h⟩
  obtain ⟨i, _, ⟨_, _, hi, _⟩, _⟩ := h.mp ⟨fun _ => by simp, rfl⟩
  exact Nat.not_lt_zero i hi

theorem all_large_impossible (f : List Int → Nat → Int) (xs : List Int) (k : Nat)
    (hx : 1 ≤ xs.length) (hx' : xs.length ≤ 100) (hk : 1 ≤ k) (hk' : k ≤ xs.length)
    (large : ∀ i, i < k → 100 ≤ xs[i]!) : ¬ C122.problem_spec f xs k := by
  rintro ⟨_, _, h⟩
  obtain ⟨i, hi, he, _⟩ := (h hx hx' hk hk').2
  have := large i hi
  omega

theorem digit_accepted : C134.problem_spec (fun _ => true) "0" := by
  have split : "0".splitOn " " = ["0"] := by
    rw [String.splitOn, if_neg (by decide), String.splitOnAux,
        if_neg (by decide), if_neg (by decide), String.splitOnAux,
        if_pos (by decide)]
    decide +kernel
  refine ⟨_, rfl, ?_⟩
  simp only [split]
  exact ⟨fun _ => by decide +kernel, fun _ => True.intro⟩

#print axioms base_empty
#print axioms singleton_official
#print axioms rejects_empty_rotation
#print axioms all_large_impossible
#print axioms digit_accepted
end ManualReview
