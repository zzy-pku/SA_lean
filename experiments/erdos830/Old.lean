-- Adapted imports and isolated declarations for Lean 4.24.0.
-- https://github.com/google-deepmind/formal-conjectures/blob/2ff75e1ab78d4f864368fb061ddc57a4934359bc/FormalConjectures/ErdosProblems/830.lean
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
Let $A(x)$ counts the number of amicable $1\leq a\leq b\leq x$.
-/
noncomputable abbrev A (x : ℝ) : ℝ :=
  (1 / 2) * Finset.card <| (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
    fun (a, b) ↦ IsAmicable a b
end Erdos830
