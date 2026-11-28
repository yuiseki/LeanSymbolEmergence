/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Markov.Convergence

/-!
# The Metropolis–Hastings algorithm on a finite state space

Given a target weight `π : α → K` (it need not be normalized) and a proposal kernel
`Q : Matrix α α K`, the Metropolis–Hastings chain proposes `y` from `Q x` and accepts
it with probability

  `mhAccept π Q x y = min 1 (π y * Q y x / (π x * Q x y))`,

staying at `x` on rejection.

## Main definitions

* `mhAccept π Q x y`: the acceptance probability.
* `mhKernel π Q`: the transition kernel, including the self-transition on rejection.
* `indepKernel q`: the proposal kernel that ignores the current state (independence
  sampler), used by the naming game.

## Main statements

* `mhAccept_nonneg`, `mhAccept_le_one`: the acceptance probability is a probability.
* `mhKernel_mem_rowStochastic`: the MH kernel is a stochastic kernel.
* `mhKernel_isReversible`: detailed balance with respect to the target.  This needs only
  non-negativity of `π` and `Q`: no positivity and no normalization.
* `mhKernel_isStationary`: the target is stationary.
* `mhKernel_pos`: with positive target and proposal the kernel is strictly positive.
* `tendsto_tvDist_mhKernel`: with positive target and proposal, the chain converges in
  total variation to the normalized target from any initial distribution.

Detailed balance and convergence are separate statements with different hypotheses.

## Convention at zero

Division by zero is zero in Lean, so if `π x * Q x y = 0` the acceptance probability is
`0` rather than the textbook `1`.  The move `x → y` then has probability
`Q x y * 0 = 0` under either convention unless `π x = 0 < Q x y`, i.e. unless the chain
is at a state outside the support of the target; all statements here are true as stated
under the Lean convention.
-/

namespace SymbolEmergence

open Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The Metropolis–Hastings acceptance probability of a move `x → y`. -/
def mhAccept (π : α → K) (Q : Matrix α α K) (x y : α) : K :=
  min 1 (π y * Q y x / (π x * Q x y))

variable {π : α → K} {Q : Matrix α α K}

/-- **The acceptance probability is at most one.** -/
theorem mhAccept_le_one (π : α → K) (Q : Matrix α α K) (x y : α) : mhAccept π Q x y ≤ 1 :=
  min_le_left _ _

/-- **The acceptance probability is non-negative.** -/
theorem mhAccept_nonneg (hπ : ∀ a, 0 ≤ π a) (hQ : ∀ x y, 0 ≤ Q x y) (x y : α) :
    0 ≤ mhAccept π Q x y :=
  le_min zero_le_one
    (div_nonneg (mul_nonneg (hπ y) (hQ y x)) (mul_nonneg (hπ x) (hQ x y)))

lemma mhAccept_pos (hπ : ∀ a, 0 < π a) (hQ : ∀ x y, 0 < Q x y) (x y : α) :
    0 < mhAccept π Q x y :=
  lt_min zero_lt_one (div_pos (mul_pos (hπ y) (hQ y x)) (mul_pos (hπ x) (hQ x y)))

/-- The probability flow of an accepted move is the minimum of the two proposal flows.
The right-hand side is symmetric in `x` and `y`, which is detailed balance. -/
lemma flow_mul_mhAccept (hπ : ∀ a, 0 ≤ π a) (hQ : ∀ x y, 0 ≤ Q x y) (x y : α) :
    π x * Q x y * mhAccept π Q x y = min (π x * Q x y) (π y * Q y x) := by
  have ha : 0 ≤ π x * Q x y := mul_nonneg (hπ x) (hQ x y)
  have hb : 0 ≤ π y * Q y x := mul_nonneg (hπ y) (hQ y x)
  unfold mhAccept
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, min_eq_left hb]
  · have hc : π x * Q x y * (π y * Q y x / (π x * Q x y)) = π y * Q y x := by
      rw [mul_comm, div_mul_cancel₀ _ h.ne']
    rw [mul_min_of_nonneg _ _ ha, mul_one, hc]

/-- The Metropolis–Hastings transition kernel.  The first summand is "propose `y` and
accept"; the second is the total rejection probability, added on the diagonal. -/
def mhKernel (π : α → K) (Q : Matrix α α K) : Matrix α α K :=
  Matrix.of fun x y =>
    Q x y * mhAccept π Q x y + if x = y then ∑ z, Q x z * (1 - mhAccept π Q x z) else 0

lemma mhKernel_apply (π : α → K) (Q : Matrix α α K) (x y : α) :
    mhKernel π Q x y =
      Q x y * mhAccept π Q x y + if x = y then ∑ z, Q x z * (1 - mhAccept π Q x z) else 0 :=
  rfl

lemma mhKernel_apply_of_ne (π : α → K) (Q : Matrix α α K) {x y : α} (h : x ≠ y) :
    mhKernel π Q x y = Q x y * mhAccept π Q x y := by
  simp [mhKernel_apply, h]

/-- **The MH kernel is a stochastic kernel.** -/
theorem mhKernel_mem_rowStochastic (hπ : ∀ a, 0 ≤ π a) (hQ : Q ∈ rowStochastic K α) :
    mhKernel π Q ∈ rowStochastic K α := by
  have hQ0 : ∀ x y, 0 ≤ Q x y := fun x y => nonneg_of_mem_rowStochastic hQ
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [mhKernel_apply]
    refine add_nonneg (mul_nonneg (hQ0 x y) (mhAccept_nonneg hπ hQ0 x y)) ?_
    split_ifs
    · exact sum_nonneg fun z _ =>
        mul_nonneg (hQ0 x z) (sub_nonneg.2 (mhAccept_le_one π Q x z))
    · exact le_rfl
  · simp only [mhKernel_apply, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    calc ∑ z, Q x z * mhAccept π Q x z + ∑ z, Q x z * (1 - mhAccept π Q x z)
        = ∑ z, Q x z := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun z _ => by ring
      _ = 1 := sum_row_of_mem_rowStochastic hQ x

/-- **Detailed balance for Metropolis–Hastings.**  The target weight `π` is reversible
for the MH kernel, assuming only that `π` and `Q` are non-negative. -/
theorem mhKernel_isReversible (hπ : ∀ a, 0 ≤ π a) (hQ : ∀ x y, 0 ≤ Q x y) :
    IsReversible π (mhKernel π Q) := by
  intro x y
  by_cases h : x = y
  · subst h; rfl
  · rw [mhKernel_apply_of_ne π Q h, mhKernel_apply_of_ne π Q (Ne.symm h), ← mul_assoc,
      ← mul_assoc, flow_mul_mhAccept hπ hQ, flow_mul_mhAccept hπ hQ, min_comm]

/-- **The target is stationary for Metropolis–Hastings.** -/
theorem mhKernel_isStationary (hπ : ∀ a, 0 ≤ π a) (hQ : Q ∈ rowStochastic K α) :
    IsStationary π (mhKernel π Q) :=
  (mhKernel_isReversible hπ fun _ _ => nonneg_of_mem_rowStochastic hQ).isStationary
    (mhKernel_mem_rowStochastic hπ hQ)

/-- With a positive target and a positive proposal, every MH transition has positive
probability. -/
theorem mhKernel_pos (hπ : ∀ a, 0 < π a) (hQ : ∀ x y, 0 < Q x y) (x y : α) :
    0 < mhKernel π Q x y := by
  rw [mhKernel_apply]
  refine add_pos_of_pos_of_nonneg (mul_pos (hQ x y) (mhAccept_pos hπ hQ x y)) ?_
  split_ifs
  · exact sum_nonneg fun z _ =>
      mul_nonneg (hQ x z).le (sub_nonneg.2 (mhAccept_le_one π Q x z))
  · exact le_rfl

/-- **Convergence of Metropolis–Hastings.**  With a strictly positive target weight and a
strictly positive stochastic proposal kernel, the law of the MH chain converges in total
variation to the normalized target, from every initial distribution. -/
theorem tendsto_tvDist_mhKernel {π : α → ℝ} {Q : Matrix α α ℝ} (hπ : ∀ a, 0 < π a)
    (hQ : Q ∈ rowStochastic ℝ α) (hQpos : ∀ x y, 0 < Q x y) {μ : α → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist (μ ᵥ* mhKernel π Q ^ n) (normalize π)) atTop (𝓝 0) := by
  have := hμ.nonempty
  have hπ0 : ∀ a, 0 ≤ π a := fun a => (hπ a).le
  exact tendsto_tvDist_of_pos (mhKernel_mem_rowStochastic hπ0 hQ) (mhKernel_pos hπ hQpos) hμ
    (isPMF_normalize hπ0 (mass_pos_of_pos hπ)) (mhKernel_isStationary hπ0 hQ).normalize

/-! ### Independence proposals -/

/-- The proposal kernel that draws the next state from a fixed distribution `q`,
ignoring the current state. -/
def indepKernel (q : α → K) : Matrix α α K := Matrix.of fun _ y => q y

@[simp] lemma indepKernel_apply (q : α → K) (x y : α) : indepKernel q x y = q y := rfl

lemma indepKernel_mem_rowStochastic {q : α → K} (hq : IsPMF q) :
    indepKernel q ∈ rowStochastic K α := by
  rw [mem_rowStochastic_iff_sum]
  exact ⟨fun _ y => hq.1 y, fun _ => hq.2⟩

end SymbolEmergence
