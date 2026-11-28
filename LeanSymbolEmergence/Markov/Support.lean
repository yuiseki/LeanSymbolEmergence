/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Markov.ProposeAccept

/-!
# Hard constraints: supports, zero likelihoods, restricted chains

A hard constraint gives probability zero to impossible states.  The convergence theorems
so far assume strictly positive weights.  This file removes that assumption where it
can be removed and shows where it cannot.

## Main definitions

* `IsInvariantSet P S`: the chain cannot leave `S`.
* `SupportedOn μ S`: `μ` vanishes outside `S`.
* `mhAcceptEscape π Q`: the Metropolis–Hastings acceptance probability with the usual
  convention that a move out of a state of zero target weight is always accepted.  The
  library's `mhAccept` is unchanged: with division by zero equal to zero, it never
  accepts a move out of such a state.

## Main statements

* `exists_pos_of_mass_pos`, `evidence_eq_zero_iff`, `posterior_eq_zero_of_evidence_eq_zero`,
  `not_isPMF_posterior_of_evidence_eq_zero`: a posterior with positive normalizing
  constant has non-empty support; the evidence is zero exactly when no latent value is
  compatible with both prior and data, and then there is no posterior.  A zero evidence
  is the detectable sign of an inconsistent model.
* `mhKernel_apply_eq_zero_of_target_zero`, `isInvariantSet_support_mhKernel`: the
  Metropolis–Hastings chain never moves into a state of zero target weight, so the
  support is invariant.
* `mhKernel_apply_self_of_target_zero`: with the library's convention, a state of zero
  target weight is absorbing.  Started outside the support, the chain stays there.
* `mh_outside_support_not_tendsto`: hence there is no convergence from every initial
  state once the target has zeros.
* `mhEscape_isReversible`, `proposeAccept_escape_of_target_zero`: with the escape
  convention the kernel is still reversible for the target, and a state of zero weight
  is left as proposed.
* `tvDist_vecMul_pow_le_on`, `tendsto_tvDist_of_pos_on`, `tendsto_tvDist_of_pow_pos_on`:
  the Doeblin bound and convergence for a chain restricted to an invariant set: if some
  power of the kernel is positive between all pairs of states of the support, the chain
  started in the support converges to the stationary distribution supported there.

Counterexamples (unconditional convergence fails; single-cell updates split the support;
a block update repairs it) are in `Counterexamples/HardConstraints.lean`.
-/

namespace SymbolEmergence

open Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type*} [Fintype α]

/-! ### Support and zero evidence -/

/-- **A posterior with positive normalizing constant has non-empty support.** -/
theorem exists_pos_of_mass_pos {w : α → K} (hw : ∀ a, 0 ≤ w a) (h : 0 < mass w) :
    ∃ a, 0 < w a :=
  (mass_pos_iff hw).1 h

/-- **Zero evidence means an inconsistent model.**  The evidence vanishes exactly when
every latent value is excluded by the prior or by the data. -/
theorem evidence_eq_zero_iff {prior lik : α → K} (hp : ∀ a, 0 ≤ prior a)
    (hl : ∀ a, 0 ≤ lik a) : evidence prior lik = 0 ↔ ∀ a, prior a = 0 ∨ lik a = 0 := by
  have hnn : 0 ≤ evidence prior lik := sum_nonneg fun a _ => mul_nonneg (hp a) (hl a)
  constructor
  · intro h a
    by_contra hne
    simp only [not_or] at hne
    have hpos := (evidence_pos_iff hp hl).2
      ⟨a, lt_of_le_of_ne (hp a) (Ne.symm hne.1), lt_of_le_of_ne (hl a) (Ne.symm hne.2)⟩
    exact hpos.ne' h
  · intro h
    by_contra hne
    obtain ⟨a, ha, ha'⟩ := (evidence_pos_iff hp hl).1 (lt_of_le_of_ne hnn (Ne.symm hne))
    rcases h a with h0 | h0
    · exact ha.ne' h0
    · exact ha'.ne' h0

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- With zero evidence the formula for the posterior returns the zero function. -/
theorem posterior_eq_zero_of_evidence_eq_zero {prior lik : α → K}
    (h : evidence prior lik = 0) : posterior prior lik = 0 := by
  funext a
  simp [posterior_apply, h]

/-- **With zero evidence there is no posterior distribution.** -/
theorem not_isPMF_posterior_of_evidence_eq_zero {prior lik : α → K}
    (h : evidence prior lik = 0) : ¬ IsPMF (posterior prior lik) := by
  intro hp
  have := hp.2
  rw [posterior_eq_zero_of_evidence_eq_zero h] at this
  simp at this

/-! ### Invariant sets -/

/-- The chain with kernel `P` cannot leave the set `S`. -/
def IsInvariantSet (P : Matrix α α K) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y, y ∉ S → P x y = 0

/-- `μ` gives no weight to states outside `S`. -/
def SupportedOn (μ : α → K) (S : Finset α) : Prop := ∀ x, x ∉ S → μ x = 0

variable {P : Matrix α α K} {S : Finset α}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A law supported on an invariant set stays supported there. -/
lemma SupportedOn.vecMul {μ : α → K} (hS : IsInvariantSet P S) (hμ : SupportedOn μ S) :
    SupportedOn (μ ᵥ* P) S := by
  intro y hy
  refine sum_eq_zero fun x _ => ?_
  show μ x * P x y = 0
  by_cases hx : x ∈ S
  · rw [hS x hx y hy, mul_zero]
  · rw [hμ x hx, zero_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma IsInvariantSet.mul {Q : Matrix α α K} (hP : IsInvariantSet P S)
    (hQ : IsInvariantSet Q S) : IsInvariantSet (P * Q) S := by
  intro x hx y hy
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun z _ => ?_
  by_cases hz : z ∈ S
  · rw [hQ z hz y hy, mul_zero]
  · rw [hP x hx z hz, zero_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma IsInvariantSet.pow [DecidableEq α] (hP : IsInvariantSet P S) (n : ℕ) :
    IsInvariantSet (P ^ n) S := by
  induction n with
  | zero =>
    intro x hx y hy
    have : x ≠ y := fun h => hy (h ▸ hx)
    exact Matrix.one_apply_ne this
  | succ n ih => rw [pow_succ]; exact ih.mul hP

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma SupportedOn.vecMul_pow [DecidableEq α] {μ : α → K} (hS : IsInvariantSet P S)
    (hμ : SupportedOn μ S) (n : ℕ) : SupportedOn (μ ᵥ* P ^ n) S :=
  hμ.vecMul (hS.pow n)

/-! ### The Doeblin bound on an invariant set -/

section Doeblin

variable [DecidableEq α]

/-- The `ℓ¹` contraction for vectors supported on `S`, when the minorization holds on
`S` only. -/
lemma sum_abs_vecMul_le_on (hP : P ∈ rowStochastic K α) {m : α → K}
    (hm : ∀ x ∈ S, ∀ y, m y ≤ P x y) {v : α → K} (hv : ∑ x, v x = 0)
    (hvS : SupportedOn v S) : ∑ y, |(v ᵥ* P) y| ≤ (1 - ∑ y, m y) * ∑ x, |v x| := by
  have key : ∀ y, |(v ᵥ* P) y| ≤ ∑ x, |v x| * (P x y - m y) := by
    intro y
    have h : (v ᵥ* P) y = ∑ x, v x * (P x y - m y) := by
      simp only [vecMul_apply', mul_sub, sum_sub_distrib, ← sum_mul, hv, zero_mul, sub_zero]
    rw [h]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    by_cases hx : x ∈ S
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hm x hx y))]
    · simp [hvS x hx]
  calc ∑ y, |(v ᵥ* P) y| ≤ ∑ y, ∑ x, |v x| * (P x y - m y) := sum_le_sum fun y _ => key y
    _ = ∑ x, ∑ y, |v x| * (P x y - m y) := sum_comm
    _ = ∑ x, |v x| * (1 - ∑ y, m y) := sum_congr rfl fun x _ => by
        rw [← mul_sum, sum_sub_distrib, sum_row_of_mem_rowStochastic hP]
    _ = (1 - ∑ y, m y) * ∑ x, |v x| := by rw [← sum_mul, mul_comm]

/-- One-step contraction in total variation between two laws supported on `S`. -/
theorem tvDist_vecMul_le_on (hP : P ∈ rowStochastic K α) {m : α → K}
    (hm : ∀ x ∈ S, ∀ y, m y ≤ P x y) {μ ν : α → K} (hμ : IsPMF μ) (hν : IsPMF ν)
    (hμS : SupportedOn μ S) (hνS : SupportedOn ν S) :
    tvDist (μ ᵥ* P) (ν ᵥ* P) ≤ (1 - ∑ y, m y) * tvDist μ ν := by
  have hv : ∑ x, (μ - ν) x = 0 := by simp [sum_sub_distrib, hμ.2, hν.2]
  have hvS : SupportedOn (μ - ν) S := fun x hx => by simp [hμS x hx, hνS x hx]
  have := sum_abs_vecMul_le_on hP hm hv hvS
  simp only [sub_vecMul, Pi.sub_apply] at this
  unfold tvDist
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right this zero_le_two

/-- A distribution supported on `S` shows that `S` is not empty. -/
lemma SupportedOn.exists_mem {μ : α → K} (hμS : SupportedOn μ S) (hμ : IsPMF μ) :
    ∃ x, x ∈ S := by
  by_contra h
  simp only [not_exists] at h
  have : ∑ x, μ x = 0 := sum_eq_zero fun x _ => hμS x (h x)
  rw [hμ.2] at this
  exact one_ne_zero this

/-- **Geometric convergence on an invariant set.**  If the chain cannot leave `S`, is
minorized by `m` from every state of `S`, and `π` is a stationary distribution supported
on `S`, then from any initial distribution supported on `S` the law after `n` steps is
within `(1 - ∑ y, m y) ^ n` of `π`. -/
theorem tvDist_vecMul_pow_le_on (hP : P ∈ rowStochastic K α)
    (hS : IsInvariantSet P S) {m : α → K} (hm : ∀ x ∈ S, ∀ y, m y ≤ P x y) {μ π : α → K}
    (hμ : IsPMF μ) (hμS : SupportedOn μ S) (hπ : IsPMF π) (hπS : SupportedOn π S)
    (hstat : IsStationary π P) (n : ℕ) : tvDist (μ ᵥ* P ^ n) π ≤ (1 - ∑ y, m y) ^ n := by
  obtain ⟨x₀, hx₀⟩ := hμS.exists_mem hμ
  have hδ : 0 ≤ 1 - ∑ y, m y := by
    rw [sub_nonneg, ← sum_row_of_mem_rowStochastic hP x₀]
    exact sum_le_sum fun y _ => hm x₀ hx₀ y
  induction n with
  | zero => simpa using tvDist_le_one hμ hπ
  | succ n ih =>
    have h := tvDist_vecMul_le_on hP hm (isPMF_vecMul_pow hμ hP n) hπ
      (hμS.vecMul_pow hS n) hπS
    rw [vecMul_vecMul, ← pow_succ, hstat] at h
    calc tvDist (μ ᵥ* P ^ (n + 1)) π ≤ (1 - ∑ y, m y) * tvDist (μ ᵥ* P ^ n) π := h
      _ ≤ (1 - ∑ y, m y) * (1 - ∑ y, m y) ^ n := mul_le_mul_of_nonneg_left ih hδ
      _ = (1 - ∑ y, m y) ^ (n + 1) := by rw [pow_succ, mul_comm]

/-- A kernel that is positive between all pairs of states of a non-empty set `S` is
minorized, from every state of `S`, by a function of positive total mass. -/
lemma exists_minorization_on_of_pos (hP : ∀ x y, 0 ≤ P x y)
    (hne : S.Nonempty) (hpos : ∀ x ∈ S, ∀ y ∈ S, 0 < P x y) :
    ∃ m : α → K, (∀ x ∈ S, ∀ y, m y ≤ P x y) ∧ 0 < ∑ y, m y := by
  refine ⟨fun y => if y ∈ S then S.inf' hne fun x => P x y else 0, fun x hx y => ?_, ?_⟩
  · by_cases hy : y ∈ S
    · simp only [hy, ↓reduceIte]
      exact inf'_le _ hx
    · simp only [hy, ↓reduceIte]
      exact hP x y
  · obtain ⟨y₀, hy₀⟩ := hne
    refine sum_pos' (fun y _ => ?_) ⟨y₀, mem_univ _, ?_⟩
    · by_cases hy : y ∈ S
      · simp only [hy, ↓reduceIte]
        exact (lt_inf'_iff _).2 (fun x hx => hpos x hx y hy) |>.le
      · simp [hy]
    · simp only [hy₀, ↓reduceIte]
      exact (lt_inf'_iff _).2 fun x hx => hpos x hx y₀ hy₀

/-- **Convergence on the support.**  If the chain cannot leave `S` and moves with
positive probability between any two states of `S`, then started in `S` it converges
in total variation to the stationary distribution supported on `S`. -/
theorem tendsto_tvDist_of_pos_on {P : Matrix α α ℝ} {S : Finset α}
    (hP : P ∈ rowStochastic ℝ α) (hS : IsInvariantSet P S)
    (hpos : ∀ x ∈ S, ∀ y ∈ S, 0 < P x y) {μ π : α → ℝ} (hμ : IsPMF μ)
    (hμS : SupportedOn μ S) (hπ : IsPMF π) (hπS : SupportedOn π S)
    (hstat : IsStationary π P) :
    Tendsto (fun n => tvDist (μ ᵥ* P ^ n) π) atTop (𝓝 0) := by
  obtain ⟨x₀, hx₀⟩ := hμS.exists_mem hμ
  obtain ⟨m, hm, hm'⟩ := exists_minorization_on_of_pos
    (fun x y => nonneg_of_mem_rowStochastic hP) ⟨x₀, hx₀⟩ hpos
  have h1 : 0 ≤ 1 - ∑ y, m y := by
    rw [sub_nonneg, ← sum_row_of_mem_rowStochastic hP x₀]
    exact sum_le_sum fun y _ => hm x₀ hx₀ y
  have h2 : 1 - ∑ y, m y < 1 := by linarith
  exact squeeze_zero (fun n => tvDist_nonneg _ _)
    (fun n => tvDist_vecMul_pow_le_on hP hS hm hμ hμS hπ hπS hstat n)
    (tendsto_pow_atTop_nhds_zero_of_lt_one h1 h2)

/-- **Convergence on the support when some power of the kernel connects it.**  This is
the form of "irreducible and aperiodic on the support": the `N`-step kernel is positive
between any two states of `S`. -/
theorem tendsto_tvDist_of_pow_pos_on {P : Matrix α α ℝ} {S : Finset α}
    (hP : P ∈ rowStochastic ℝ α) (hS : IsInvariantSet P S) {N : ℕ} (hN : 0 < N)
    (hpos : ∀ x ∈ S, ∀ y ∈ S, 0 < (P ^ N) x y) {μ π : α → ℝ} (hμ : IsPMF μ)
    (hμS : SupportedOn μ S) (hπ : IsPMF π) (hπS : SupportedOn π S)
    (hstat : IsStationary π P) :
    Tendsto (fun n => tvDist (μ ᵥ* P ^ n) π) atTop (𝓝 0) := by
  obtain ⟨x₀, hx₀⟩ := hμS.exists_mem hμ
  have hPN := pow_mem hP N
  obtain ⟨m, hm, hm'⟩ := exists_minorization_on_of_pos
    (fun x y => nonneg_of_mem_rowStochastic hPN) ⟨x₀, hx₀⟩ hpos
  have h1 : 0 ≤ 1 - ∑ y, m y := by
    rw [sub_nonneg, ← sum_row_of_mem_rowStochastic hPN x₀]
    exact sum_le_sum fun y _ => hm x₀ hx₀ y
  have h2 : 1 - ∑ y, m y < 1 := by linarith
  have hbound : ∀ n, tvDist (μ ᵥ* P ^ n) π ≤ (1 - ∑ y, m y) ^ (n / N) := by
    intro n
    have h := tvDist_vecMul_pow_le_on hPN (hS.pow N) hm hμ hμS hπ hπS (hstat.pow N) (n / N)
    rw [← pow_mul] at h
    exact (tvDist_vecMul_pow_antitone hP hμ hπ hstat (Nat.mul_div_le n N)).trans h
  exact squeeze_zero (fun n => tvDist_nonneg _ _) hbound
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h1 h2).comp (Nat.tendsto_div_const_atTop hN.ne'))

end Doeblin

/-! ### Metropolis–Hastings and states of zero weight -/

section MH

variable [DecidableEq α] {π : α → K} {Q : Matrix α α K}

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype α] [DecidableEq α] in
lemma mhAccept_eq_zero_of_target_zero [LinearOrder K] [IsStrictOrderedRing K] {x y : α}
    (hy : π y = 0) : mhAccept π Q x y = 0 := by
  simp [mhAccept, hy]

/-- **Metropolis–Hastings never moves into a state of zero target weight.** -/
theorem mhKernel_apply_eq_zero_of_target_zero {x y : α} (hy : π y = 0) (hxy : x ≠ y) :
    mhKernel π Q x y = 0 := by
  rw [mhKernel_apply_of_ne π Q hxy, mhAccept_eq_zero_of_target_zero hy, mul_zero]

/-- **The support of the target is invariant** under the Metropolis–Hastings kernel. -/
theorem isInvariantSet_support_mhKernel (π : α → K) (Q : Matrix α α K) :
    IsInvariantSet (mhKernel π Q) (univ.filter fun x => π x ≠ 0) := by
  intro x hx y hy
  have hy0 : π y = 0 := by simpa using hy
  have hx0 : π x ≠ 0 := by simpa using hx
  exact mhKernel_apply_eq_zero_of_target_zero hy0 fun h => hx0 (h ▸ hy0)

/-- **With division by zero equal to zero, a state of zero target weight is
absorbing.**  The acceptance ratio out of such a state has a zero denominator, so every
proposal is rejected. -/
theorem mhKernel_apply_self_of_target_zero (hQ : Q ∈ rowStochastic K α) {x : α}
    (hx : π x = 0) : mhKernel π Q x x = 1 := by
  have ha : ∀ z, mhAccept π Q x z = 0 := fun z => by simp [mhAccept, hx]
  simp [mhKernel_apply, ha, sum_row_of_mem_rowStochastic hQ]

/-- The Metropolis–Hastings acceptance probability with the convention that a proposal
whose forward flow `π x * Q x y` is zero is always accepted.  It agrees with `mhAccept`
whenever that flow is non-zero. -/
def mhAcceptEscape (π : α → K) (Q : Matrix α α K) (x y : α) : K :=
  if π x * Q x y = 0 then 1 else mhAccept π Q x y

omit [Fintype α] [DecidableEq α] in
lemma mhAcceptEscape_of_ne {x y : α} (h : π x * Q x y ≠ 0) :
    mhAcceptEscape π Q x y = mhAccept π Q x y := by
  simp [mhAcceptEscape, h]

/-- **The escape convention keeps detailed balance.** -/
theorem mhEscape_isReversible (hπ : ∀ a, 0 ≤ π a) (hQ : ∀ x y, 0 ≤ Q x y) :
    IsReversible π (proposeAccept Q (mhAcceptEscape π Q)) := by
  refine proposeAccept_isReversible_of_flow fun x y => ?_
  by_cases hx : π x * Q x y = 0
  · by_cases hy : π y * Q y x = 0
    · rw [← mul_assoc, ← mul_assoc, hx, hy, zero_mul, zero_mul]
    · rw [← mul_assoc, ← mul_assoc, hx, zero_mul, mhAcceptEscape_of_ne hy,
        flow_mul_mhAccept hπ hQ, hx, min_eq_right (mul_nonneg (hπ y) (hQ y x))]
  · by_cases hy : π y * Q y x = 0
    · rw [← mul_assoc, ← mul_assoc, hy, zero_mul, mhAcceptEscape_of_ne hx,
        flow_mul_mhAccept hπ hQ, hy, min_eq_right (mul_nonneg (hπ x) (hQ x y))]
    · rw [← mul_assoc, ← mul_assoc, mhAcceptEscape_of_ne hx, mhAcceptEscape_of_ne hy,
        flow_mul_mhAccept hπ hQ, flow_mul_mhAccept hπ hQ, min_comm]

/-- **With the escape convention a state of zero weight is left as proposed.** -/
theorem proposeAccept_escape_of_target_zero {x y : α} (hx : π x = 0) (hxy : x ≠ y) :
    proposeAccept Q (mhAcceptEscape π Q) x y = Q x y := by
  rw [proposeAccept_apply_of_ne Q _ hxy]
  simp [mhAcceptEscape, hx]

/-- The point mass at a state that the chain never leaves is stationary. -/
theorem isStationary_single_of_self_one (hQ : mhKernel π Q ∈ rowStochastic K α) {x : α}
    (hx : mhKernel π Q x x = 1) : IsStationary (Pi.single x 1) (mhKernel π Q) := by
  have hrow : ∀ y, y ≠ x → mhKernel π Q x y = 0 := by
    intro y hy
    have hsum := sum_row_of_mem_rowStochastic hQ x
    rw [← add_sum_erase univ _ (mem_univ x), hx] at hsum
    have h0 : ∑ z ∈ univ.erase x, mhKernel π Q x z = 0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg fun z _ => nonneg_of_mem_rowStochastic hQ).1 h0 y
      (mem_erase.2 ⟨hy, mem_univ y⟩)
  funext y
  rw [vecMul_apply', sum_eq_single x (fun z _ hz => by simp [hz])
    (fun h => absurd (mem_univ x) h)]
  by_cases hy : y = x
  · subst hy; simp [hx]
  · simp [hy, hrow y hy]

end MH

/-- A chain started in a stationary distribution other than `π` does not converge to
`π`. -/
theorem not_tendsto_of_isStationary_ne [DecidableEq α] {P : Matrix α α ℝ} {μ π : α → ℝ}
    (hμ : IsStationary μ P) (hne : μ ≠ π) :
    ¬ Tendsto (fun n => tvDist (μ ᵥ* P ^ n) π) atTop (𝓝 0) := by
  intro h
  have hconst : (fun n => tvDist (μ ᵥ* P ^ n) π) = fun _ => tvDist μ π := by
    funext n
    rw [hμ.pow n]
  rw [hconst] at h
  have := tendsto_nhds_unique h tendsto_const_nhds
  exact hne (tvDist_eq_zero_iff.1 this.symm)

/-- **No unconditional convergence with hard constraints.**  If the target gives weight
zero to a state `x`, the Metropolis–Hastings chain of this library started at `x` does
not converge to the target: it never leaves `x`.  Convergence can only be claimed for
chains started in the support (`tendsto_tvDist_of_pow_pos_on`). -/
theorem mh_outside_support_not_tendsto [DecidableEq α] {π : α → ℝ} {Q : Matrix α α ℝ}
    (hπ : ∀ a, 0 ≤ π a) (hQ : Q ∈ rowStochastic ℝ α) {x : α} (hx : π x = 0) :
    ¬ Tendsto (fun n => tvDist ((Pi.single x 1 : α → ℝ) ᵥ* mhKernel π Q ^ n) (normalize π))
      atTop (𝓝 0) := by
  refine not_tendsto_of_isStationary_ne
    (isStationary_single_of_self_one (mhKernel_mem_rowStochastic hπ hQ)
      (mhKernel_apply_self_of_target_zero hQ hx)) fun h => ?_
  have := congrFun h x
  simp [hx] at this

end SymbolEmergence
