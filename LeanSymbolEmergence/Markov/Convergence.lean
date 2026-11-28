/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Markov.Basic

/-!
# Convergence of finite Markov chains in total variation

This file proves the convergence theorem for finite Markov chains by a direct
minorization (Doeblin) argument, without spectral theory.

A kernel `P` is *minorized* by a non-negative function `m : α → K` if `m y ≤ P x y` for
all `x, y`.  Writing `δ = ∑ y, m y`, one step of the chain contracts total variation by
the factor `1 - δ`.  The estimate is purely algebraic, so it holds over every ordered
field; only the final passage to the limit uses `ℝ`.

## Main definitions

* `tvDist μ ν`: total variation distance `(∑ a, |μ a - ν a|) / 2`.

## Main statements

* `tvDist_vecMul_le`: one-step contraction under a minorization.
* `tvDist_vecMul_pow_le`: `tvDist (μ ᵥ* P ^ n) π ≤ (1 - δ) ^ n` for a stationary
  distribution `π`.
* `tendsto_tvDist_vecMul_pow`: convergence to `π` over `ℝ` when `δ > 0`.
* `tendsto_tvDist_of_pos`: convergence for a kernel with strictly positive entries.
* `tendsto_tvDist_of_pow_pos`, `tendsto_tvDist_of_isPrimitive`: convergence when some
  power of the kernel is strictly positive, i.e. the kernel is primitive.  For a finite
  chain this is the same as irreducible and aperiodic; see
  `LeanSymbolEmergence.Markov.Aperiodic`.
* `IsStationary.unique_of_minorization`: uniqueness of the stationary distribution.

Detailed balance is *not* used anywhere in this file: convergence needs stationarity and
a mixing condition, and detailed balance is only one way of obtaining stationarity.
-/

namespace SymbolEmergence

open Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type*} [Fintype α]

/-- Total variation distance between two functions on a finite type (half the `ℓ¹`
distance).  For distributions it equals `max_A |μ A - ν A|`. -/
def tvDist (μ ν : α → K) : K := (∑ a, |μ a - ν a|) / 2

lemma tvDist_nonneg (μ ν : α → K) : 0 ≤ tvDist μ ν :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) zero_le_two

lemma tvDist_comm (μ ν : α → K) : tvDist μ ν = tvDist ν μ := by
  simp only [tvDist, abs_sub_comm]

@[simp] lemma tvDist_self (μ : α → K) : tvDist μ μ = 0 := by simp [tvDist]

lemma tvDist_eq_zero_iff {μ ν : α → K} : tvDist μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    have h' : ∑ a, |μ a - ν a| = 0 := by
      have := h; unfold tvDist at this; linarith [div_eq_zero_iff.1 this |>.resolve_right two_ne_zero]
    funext a
    have := (sum_eq_zero_iff_of_nonneg fun a _ => abs_nonneg (μ a - ν a)).1 h' a (mem_univ a)
    exact sub_eq_zero.1 (abs_eq_zero.1 this)
  · rintro rfl; simp

/-- Two distributions are at total variation distance at most one. -/
lemma tvDist_le_one {μ ν : α → K} (hμ : IsPMF μ) (hν : IsPMF ν) : tvDist μ ν ≤ 1 := by
  have h : ∑ a, |μ a - ν a| ≤ ∑ a, (μ a + ν a) := sum_le_sum fun a _ => by
    rw [abs_le]; constructor <;> linarith [hμ.1 a, hν.1 a]
  rw [sum_add_distrib, hμ.2, hν.2] at h
  unfold tvDist; linarith

variable [DecidableEq α]

/-- The `ℓ¹` contraction behind Doeblin's argument: on vectors of total mass zero, a
kernel minorized by `m` contracts the `ℓ¹` norm by `1 - ∑ y, m y`. -/
lemma sum_abs_vecMul_le {P : Matrix α α K} (hP : P ∈ rowStochastic K α) {m : α → K}
    (hm : ∀ x y, m y ≤ P x y) {v : α → K} (hv : ∑ x, v x = 0) :
    ∑ y, |(v ᵥ* P) y| ≤ (1 - ∑ y, m y) * ∑ x, |v x| := by
  have key : ∀ y, |(v ᵥ* P) y| ≤ ∑ x, |v x| * (P x y - m y) := by
    intro y
    have h : (v ᵥ* P) y = ∑ x, v x * (P x y - m y) := by
      simp only [vecMul_apply', mul_sub, sum_sub_distrib, ← sum_mul, hv, zero_mul, sub_zero]
    rw [h]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hm x y))]
  calc ∑ y, |(v ᵥ* P) y| ≤ ∑ y, ∑ x, |v x| * (P x y - m y) := sum_le_sum fun y _ => key y
    _ = ∑ x, ∑ y, |v x| * (P x y - m y) := sum_comm
    _ = ∑ x, |v x| * (1 - ∑ y, m y) := sum_congr rfl fun x _ => by
        rw [← mul_sum, sum_sub_distrib, sum_row_of_mem_rowStochastic hP]
    _ = (1 - ∑ y, m y) * ∑ x, |v x| := by rw [← sum_mul, mul_comm]

/-- **One-step contraction in total variation** under a minorization `m y ≤ P x y`. -/
theorem tvDist_vecMul_le {P : Matrix α α K} (hP : P ∈ rowStochastic K α) {m : α → K}
    (hm : ∀ x y, m y ≤ P x y) {μ ν : α → K} (hμ : IsPMF μ) (hν : IsPMF ν) :
    tvDist (μ ᵥ* P) (ν ᵥ* P) ≤ (1 - ∑ y, m y) * tvDist μ ν := by
  have hv : ∑ x, (μ - ν) x = 0 := by simp [sum_sub_distrib, hμ.2, hν.2]
  have := sum_abs_vecMul_le hP hm hv
  simp only [sub_vecMul, Pi.sub_apply] at this
  unfold tvDist
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right this zero_le_two

/-- The total mass of a minorizing function is at most one. -/
lemma sum_minorization_le_one [Nonempty α] {P : Matrix α α K} (hP : P ∈ rowStochastic K α)
    {m : α → K} (hm : ∀ x y, m y ≤ P x y) : ∑ y, m y ≤ 1 := by
  rw [← sum_row_of_mem_rowStochastic hP (Classical.arbitrary α)]
  exact sum_le_sum fun y _ => hm _ y

/-- A stochastic kernel never increases total variation distance. -/
theorem tvDist_vecMul_le_self {P : Matrix α α K} (hP : P ∈ rowStochastic K α) {μ ν : α → K}
    (hμ : IsPMF μ) (hν : IsPMF ν) : tvDist (μ ᵥ* P) (ν ᵥ* P) ≤ tvDist μ ν := by
  have := tvDist_vecMul_le hP (m := fun _ => 0)
    (fun x y => nonneg_of_mem_rowStochastic hP) hμ hν
  simpa using this

/-- **Geometric convergence in total variation.**  If `π` is a stationary distribution
of the stochastic kernel `P` and `P` is minorized by `m`, then from any initial
distribution `μ` the law after `n` steps is within `(1 - ∑ y, m y) ^ n` of `π`.
This holds over any ordered field. -/
theorem tvDist_vecMul_pow_le {P : Matrix α α K} (hP : P ∈ rowStochastic K α) {m : α → K}
    (hm : ∀ x y, m y ≤ P x y) {μ π : α → K} (hμ : IsPMF μ) (hπ : IsPMF π)
    (hstat : IsStationary π P) (n : ℕ) :
    tvDist (μ ᵥ* P ^ n) π ≤ (1 - ∑ y, m y) ^ n := by
  have := hμ.nonempty
  have hδ : 0 ≤ 1 - ∑ y, m y := sub_nonneg.2 (sum_minorization_le_one hP hm)
  induction n with
  | zero => simpa using tvDist_le_one hμ hπ
  | succ n ih =>
    have h := tvDist_vecMul_le hP hm (isPMF_vecMul_pow hμ hP n) hπ
    rw [vecMul_vecMul, ← pow_succ, hstat] at h
    calc tvDist (μ ᵥ* P ^ (n + 1)) π ≤ (1 - ∑ y, m y) * tvDist (μ ᵥ* P ^ n) π := h
      _ ≤ (1 - ∑ y, m y) * (1 - ∑ y, m y) ^ n := mul_le_mul_of_nonneg_left ih hδ
      _ = (1 - ∑ y, m y) ^ (n + 1) := by rw [pow_succ, mul_comm]

/-- **Uniqueness of the stationary distribution** under a minorization of positive
mass. -/
theorem IsStationary.unique_of_minorization {P : Matrix α α K} (hP : P ∈ rowStochastic K α)
    {m : α → K} (hm : ∀ x y, m y ≤ P x y) (hpos : 0 < ∑ y, m y) {π π' : α → K}
    (hπ : IsPMF π) (hπ' : IsPMF π') (hstat : IsStationary π P) (hstat' : IsStationary π' P) :
    π = π' := by
  have h := tvDist_vecMul_le hP hm hπ hπ'
  rw [hstat, hstat'] at h
  have h0 := tvDist_nonneg π π'
  rw [← tvDist_eq_zero_iff]
  nlinarith

/-- A strictly positive kernel on a finite non-empty state space is minorized by a
function of positive total mass (its column minima). -/
lemma exists_minorization_of_pos [Nonempty α] {P : Matrix α α K} (hpos : ∀ x y, 0 < P x y) :
    ∃ m : α → K, (∀ x y, m y ≤ P x y) ∧ 0 < ∑ y, m y := by
  refine ⟨fun y => univ.inf' univ_nonempty fun x => P x y,
    fun x y => inf'_le _ (mem_univ x), ?_⟩
  refine sum_pos (fun y _ => ?_) univ_nonempty
  rw [lt_inf'_iff]
  exact fun x _ => hpos x y

/-- **Uniqueness of the stationary distribution** of a strictly positive kernel. -/
theorem IsStationary.unique_of_pos {P : Matrix α α K} (hP : P ∈ rowStochastic K α)
    (hpos : ∀ x y, 0 < P x y) {π π' : α → K} (hπ : IsPMF π) (hπ' : IsPMF π')
    (hstat : IsStationary π P) (hstat' : IsStationary π' P) : π = π' := by
  have := hπ.nonempty
  obtain ⟨m, hm, hm'⟩ := exists_minorization_of_pos hpos
  exact IsStationary.unique_of_minorization hP hm hm' hπ hπ' hstat hstat'

/-- A stochastic kernel maps distributions to distributions; the `n`-step total
variation distance to a stationary distribution is non-increasing in `n`. -/
lemma tvDist_vecMul_pow_antitone {P : Matrix α α K} (hP : P ∈ rowStochastic K α)
    {μ π : α → K} (hμ : IsPMF μ) (hπ : IsPMF π) (hstat : IsStationary π P) :
    Antitone fun n => tvDist (μ ᵥ* P ^ n) π := by
  refine antitone_nat_of_succ_le fun n => ?_
  have h := tvDist_vecMul_le_self hP (isPMF_vecMul_pow hμ hP n) hπ
  rwa [vecMul_vecMul, ← pow_succ, hstat] at h

/-- Quantitative convergence when the `N`-step kernel is minorized:
`tvDist (μ ᵥ* P ^ n) π ≤ (1 - δ) ^ (n / N)`. -/
theorem tvDist_vecMul_pow_le_of_pow_minorization {P : Matrix α α K}
    (hP : P ∈ rowStochastic K α) {N : ℕ} {m : α → K} (hm : ∀ x y, m y ≤ (P ^ N) x y)
    {μ π : α → K} (hμ : IsPMF μ) (hπ : IsPMF π) (hstat : IsStationary π P) (n : ℕ) :
    tvDist (μ ᵥ* P ^ n) π ≤ (1 - ∑ y, m y) ^ (n / N) := by
  have h := tvDist_vecMul_pow_le (pow_mem hP N) hm hμ hπ (hstat.pow N) (n / N)
  rw [← pow_mul] at h
  exact (tvDist_vecMul_pow_antitone hP hμ hπ hstat (Nat.mul_div_le n N)).trans h

/-! ### Convergence over the reals -/

section Real

variable {P : Matrix α α ℝ} {μ π : α → ℝ}

/-- **Convergence theorem (minorization form).**  A stochastic kernel that is minorized
by a function of positive total mass converges in total variation to its stationary
distribution, from every initial distribution. -/
theorem tendsto_tvDist_vecMul_pow (hP : P ∈ rowStochastic ℝ α) {m : α → ℝ}
    (hm : ∀ x y, m y ≤ P x y) (hpos : 0 < ∑ y, m y) (hμ : IsPMF μ) (hπ : IsPMF π)
    (hstat : IsStationary π P) :
    Tendsto (fun n => tvDist (μ ᵥ* P ^ n) π) atTop (𝓝 0) := by
  have := hμ.nonempty
  have h1 : 0 ≤ 1 - ∑ y, m y := sub_nonneg.2 (sum_minorization_le_one hP hm)
  have h2 : 1 - ∑ y, m y < 1 := by linarith
  exact squeeze_zero (fun n => tvDist_nonneg _ _)
    (fun n => tvDist_vecMul_pow_le hP hm hμ hπ hstat n)
    (tendsto_pow_atTop_nhds_zero_of_lt_one h1 h2)

/-- **Convergence theorem for strictly positive kernels.** -/
theorem tendsto_tvDist_of_pos (hP : P ∈ rowStochastic ℝ α) (hpos : ∀ x y, 0 < P x y)
    (hμ : IsPMF μ) (hπ : IsPMF π) (hstat : IsStationary π P) :
    Tendsto (fun n => tvDist (μ ᵥ* P ^ n) π) atTop (𝓝 0) := by
  have := hμ.nonempty
  obtain ⟨m, hm, hm'⟩ := exists_minorization_of_pos hpos
  exact tendsto_tvDist_vecMul_pow hP hm hm' hμ hπ hstat

/-- **Convergence theorem when some power of the kernel is strictly positive.** -/
theorem tendsto_tvDist_of_pow_pos (hP : P ∈ rowStochastic ℝ α) {N : ℕ} (hN : 0 < N)
    (hpos : ∀ x y, 0 < (P ^ N) x y) (hμ : IsPMF μ) (hπ : IsPMF π) (hstat : IsStationary π P) :
    Tendsto (fun n => tvDist (μ ᵥ* P ^ n) π) atTop (𝓝 0) := by
  have := hμ.nonempty
  obtain ⟨m, hm, hm'⟩ := exists_minorization_of_pos hpos
  have h1 : 0 ≤ 1 - ∑ y, m y := sub_nonneg.2 (sum_minorization_le_one (pow_mem hP N) hm)
  have h2 : 1 - ∑ y, m y < 1 := by linarith
  refine squeeze_zero (fun n => tvDist_nonneg _ _)
    (fun n => tvDist_vecMul_pow_le_of_pow_minorization hP hm hμ hπ hstat n) ?_
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one h1 h2).comp
    (Nat.tendsto_div_const_atTop hN.ne')

/-- **Convergence theorem for primitive kernels** (Mathlib's `Matrix.IsPrimitive`). -/
theorem tendsto_tvDist_of_isPrimitive (hP : P ∈ rowStochastic ℝ α) (hprim : P.IsPrimitive)
    (hμ : IsPMF μ) (hπ : IsPMF π) (hstat : IsStationary π P) :
    Tendsto (fun n => tvDist (μ ᵥ* P ^ n) π) atTop (𝓝 0) := by
  obtain ⟨-, N, hN, hpos⟩ := hprim
  exact tendsto_tvDist_of_pow_pos hP hN hpos hμ hπ hstat

end Real

end SymbolEmergence
