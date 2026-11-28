/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Foundations.Normalize

/-!
# Finite-state Markov chains: stationarity and detailed balance

A Markov kernel on a finite state space `α` is a row-stochastic matrix
`P ∈ Matrix.rowStochastic K α` (Mathlib): `P x y` is the probability of moving from `x`
to `y`.  A distribution, or more generally a weight function, is a row vector
`μ : α → K`, and one step of the chain sends `μ` to `μ ᵥ* P`.

## Main definitions

* `IsStationary π P`: `π ᵥ* P = π`.
* `IsReversible π P`: detailed balance, `π x * P x y = π y * P y x`.

## Main statements

* `IsReversible.isStationary`: detailed balance implies stationarity.
* `IsStationary.mul`, `IsStationary.pow`, `IsStationary.convexCombo`: stationarity is
  preserved by composition, iteration and mixture of kernels.
* `IsReversible.convexCombo`: reversibility is preserved by mixtures.  It is *not*
  preserved by composition; see `LeanSymbolEmergence.Counterexamples.Composition`.
* `isPMF_vecMul`: a stochastic kernel maps distributions to distributions.

Both properties are stated for arbitrary weight functions `π`, not only normalized ones:
they are homogeneous in `π`, so they pass to `normalize π` (`IsStationary.normalize`).
-/

namespace SymbolEmergence

open Finset Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type*} [Fintype α]

lemma vecMul_apply' (μ : α → K) (P : Matrix α α K) (y : α) :
    (μ ᵥ* P) y = ∑ x, μ x * P x y := rfl

/-- `π` is stationary (invariant) for the kernel `P`. -/
def IsStationary (π : α → K) (P : Matrix α α K) : Prop := π ᵥ* P = π

/-- Detailed balance: `π` is reversible for the kernel `P`. -/
def IsReversible (π : α → K) (P : Matrix α α K) : Prop := ∀ x y, π x * P x y = π y * P y x

variable {π μ : α → K} {P Q : Matrix α α K}

section
variable [DecidableEq α]

/-- **Detailed balance implies stationarity.** -/
theorem IsReversible.isStationary (h : IsReversible π P) (hP : P ∈ rowStochastic K α) :
    IsStationary π P := by
  funext y
  calc (π ᵥ* P) y = ∑ x, π y * P y x := sum_congr rfl fun x _ => h x y
    _ = π y * ∑ x, P y x := by rw [mul_sum]
    _ = π y := by rw [sum_row_of_mem_rowStochastic hP, mul_one]

lemma isStationary_one (π : α → K) : IsStationary π (1 : Matrix α α K) := vecMul_one π

/-- A stochastic kernel maps distributions to distributions. -/
theorem isPMF_vecMul (hμ : IsPMF μ) (hP : P ∈ rowStochastic K α) : IsPMF (μ ᵥ* P) := by
  refine ⟨fun y => sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (nonneg_of_mem_rowStochastic hP), ?_⟩
  calc ∑ y, (μ ᵥ* P) y = ∑ x, ∑ y, μ x * P x y := sum_comm
    _ = ∑ x, μ x := sum_congr rfl fun x _ => by
        rw [← mul_sum, sum_row_of_mem_rowStochastic hP, mul_one]
    _ = 1 := hμ.2

lemma isPMF_vecMul_pow (hμ : IsPMF μ) (hP : P ∈ rowStochastic K α) (n : ℕ) :
    IsPMF (μ ᵥ* P ^ n) :=
  isPMF_vecMul hμ (pow_mem hP n)

end

/-- **Composition preserves stationarity.**  If `π` is stationary for `P` and for `Q`,
it is stationary for "one step of `P`, then one step of `Q`". -/
theorem IsStationary.mul (hP : IsStationary π P) (hQ : IsStationary π Q) :
    IsStationary π (P * Q) := by
  unfold IsStationary at *
  rw [← vecMul_vecMul, hP, hQ]

/-- **Mixtures preserve stationarity.** -/
theorem IsStationary.convexCombo (hP : IsStationary π P) (hQ : IsStationary π Q) (t : K) :
    IsStationary π (t • P + (1 - t) • Q) := by
  unfold IsStationary at *
  rw [vecMul_add, vecMul_smul, vecMul_smul, hP, hQ]
  funext a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Mixtures preserve detailed balance.** -/
theorem IsReversible.convexCombo (hP : IsReversible π P) (hQ : IsReversible π Q) (t : K) :
    IsReversible π (t • P + (1 - t) • Q) := by
  intro x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add]
  rw [mul_left_comm, hP x y, mul_left_comm (π x), hQ x y]
  ring

section
variable [DecidableEq α]

theorem IsStationary.pow (hP : IsStationary π P) (n : ℕ) : IsStationary π (P ^ n) := by
  induction n with
  | zero => simpa using isStationary_one π
  | succ n ih => rw [pow_succ]; exact ih.mul hP

/-- A convex combination of stochastic kernels is stochastic. -/
lemma convexCombo_mem_rowStochastic (hP : P ∈ rowStochastic K α) (hQ : Q ∈ rowStochastic K α)
    {t : K} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t • P + (1 - t) • Q ∈ rowStochastic K α :=
  convex_rowStochastic hP hQ ht0 (sub_nonneg.2 ht1) (by ring)

end

/-- Stationarity is homogeneous: it holds for a weight iff it holds for any multiple, in
particular for the normalized distribution. -/
theorem IsStationary.normalize (hP : IsStationary π P) : IsStationary (normalize π) P := by
  unfold IsStationary at *
  funext y
  have := congrFun hP y
  simp only [vecMul_apply', normalize_apply] at this ⊢
  rw [← this, sum_div]
  exact sum_congr rfl fun x _ => by ring

/-- Detailed balance is homogeneous in the weight. -/
theorem IsReversible.normalize (hP : IsReversible π P) : IsReversible (normalize π) P := by
  intro x y
  simp only [normalize_apply, div_mul_eq_mul_div, hP x y]

end SymbolEmergence
