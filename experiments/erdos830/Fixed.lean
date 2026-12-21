-- Adapted imports and isolated declarations for Lean 4.24.0.
-- https://github.com/google-deepmind/formal-conjectures/blob/47a6c1a08d5494e4ce7417d17068105a78712ec2/FormalConjectures/ErdosProblems/830.lean
-- IsAmicable comes from FormalConjecturesForMathlib/NumberTheory/Amicable.lean in the same revision.
/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Real.Archimedean



/-!
# Amicable numbers

Two natural numbers $a$ and $b$ are amicable if $\sigma(a) = \sigma(b) = a + b$,
where $\sigma$ is the sum-of-divisors function.
-/

open scoped ArithmeticFunction.sigma

/--
We say that $a,b\in \mathbb{N}$ are an amicable pair if $\sigma(a)=\sigma(b)=a+b$.
-/
@[mk_iff]
structure IsAmicable (a b : ℕ) : Prop where
  left : σ 1 a = a + b
  right : σ 1 b = a + b
  ne : a ≠ b

namespace Erdos830

open scoped Classical in
/--
Let $A(x)$ count the number of amicable pairs $1\leq a\leq b\leq x$.
-/
noncomputable abbrev A (x : ℝ) : ℝ :=
  ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun (a, b) ↦ a ≤ b ∧ IsAmicable a b).card
end Erdos830

-- Added local counterexample for the repaired declaration.
open Erdos830
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem pair220 : IsAmicable 220 284 := by
  constructor
  · rw [ArithmeticFunction.sigma_one_apply]
    decide +kernel
  · rw [ArithmeticFunction.sigma_one_apply]
    decide +kernel
  · decide

theorem fixedDiff : A 0 ≠ A 284 := by
  classical
  have z : A 0 = 0 := by simp [A]
  have p : 0 < A 284 := by
    unfold A
    apply Nat.cast_pos.mpr
    apply Finset.card_pos.mpr
    refine ⟨(220,284), Finset.mem_filter.mpr ⟨?_, by exact ⟨by decide, pair220⟩⟩⟩
    simp only [Finset.mem_product, Finset.mem_Icc, Nat.floor_ofNat]
    decide
  rw [z]
  exact ne_of_lt p
#print axioms fixedDiff
