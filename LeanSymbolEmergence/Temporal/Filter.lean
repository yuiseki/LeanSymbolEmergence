/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Bayesian.Provenance
import LeanSymbolEmergence.Distributed.TwoAgent

/-!
# Bayesian filtering for a finite hidden Markov model

A hidden state `x_t : α` evolves by a stochastic kernel `T` (the state transition
model).  At each time the data are summarized by a likelihood `l_t : α → K`, the
probability of what was observed at time `t` as a function of the state (the observation
model evaluated at the data).

## Main definitions

* `predict T μ = μ ᵥ* T`: the prediction step.
* `filterStep T μ l = posterior (predict T μ) l`: predict, then update on the data.
* `filter T μ ls`: the Bayes filter over a list of likelihoods, normalizing at every
  step.
* `forward T μ ls`: the unnormalized forward recursion, whose value at `x` is the joint
  weight of the whole observation history and the final state `x`.

## Main statements

* `chapman_kolmogorov`, `predict_pow_add`: multi-step prediction composes.
* `isPMF_predict`: prediction maps distributions to distributions.
* `forward_cons_apply`: one step of the forward recursion is the marginal over the
  previous state of (previous weight) × (transition) × (likelihood).
* `filter_eq_normalize_forward`: **the sequential filter agrees with the posterior given
  the whole history**: normalizing at every step gives the same result as normalizing
  the joint weight of the history once at the end.
* `filterStep_two_agents`: observations made at the same time by two agents,
  conditionally independent given the state, can be fused in either order or at once.
* `filterStep_fusion_div_prior`: if the two agents update the common prediction
  separately, the fused result is the product of their posteriors divided by the
  prediction; without the division the prediction is counted twice.
* `tendsto_tvDist_filter_exchange`: the two agents can obtain the fused filtering
  distribution by the decentralized exchange protocol, with the prediction as prior.

Smoothing and the path-sum form of `forward` over whole trajectories are not formalized.
-/

namespace SymbolEmergence

open Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type*} [Fintype α]

/-- The prediction step: push the current belief through the transition kernel. -/
def predict (T : Matrix α α K) (μ : α → K) : α → K := μ ᵥ* T

/-- One step of the Bayes filter: predict, then condition on the data. -/
def filterStep (T : Matrix α α K) (μ l : α → K) : α → K := posterior (predict T μ) l

/-- The Bayes filter: process the likelihoods of successive times, normalizing at every
step. -/
def filter (T : Matrix α α K) : (α → K) → List (α → K) → α → K
  | μ, [] => μ
  | μ, l :: ls => filter T (filterStep T μ l) ls

/-- The unnormalized forward recursion. -/
def forward (T : Matrix α α K) : (α → K) → List (α → K) → α → K
  | μ, [] => μ
  | μ, l :: ls => forward T (predict T μ * l) ls

/-- Every evidence met by the filter along the way is non-zero: the data have positive
probability under the model. -/
def EvidencesNeZero (T : Matrix α α K) : (α → K) → List (α → K) → Prop
  | _, [] => True
  | μ, l :: ls => evidence (predict T μ) l ≠ 0 ∧ EvidencesNeZero T (filterStep T μ l) ls

variable {T : Matrix α α K} {μ : α → K}

/-- One forward step is the sum over the previous state of the joint weight
(previous weight) × (transition probability) × (likelihood of the new data). -/
lemma forward_cons_apply (l : α → K) (y : α) :
    (predict T μ * l) y = ∑ x, μ x * T x y * l y := by
  simp only [predict, Pi.mul_apply, vecMul_apply', sum_mul]

section Decidable

variable [DecidableEq α]

/-- **Chapman–Kolmogorov equation.** -/
theorem chapman_kolmogorov (T : Matrix α α K) (m n : ℕ) (x z : α) :
    (T ^ (m + n)) x z = ∑ y, (T ^ m) x y * (T ^ n) y z := by
  rw [pow_add, Matrix.mul_apply]

/-- Predicting `m + n` steps ahead is predicting `m` steps and then `n` more. -/
theorem predict_pow_add (T : Matrix α α K) (μ : α → K) (m n : ℕ) :
    predict (T ^ (m + n)) μ = predict (T ^ n) (predict (T ^ m) μ) := by
  simp only [predict, pow_add, vecMul_vecMul]

/-- Prediction maps distributions to distributions. -/
theorem isPMF_predict (hT : T ∈ rowStochastic K α) (hμ : IsPMF μ) : IsPMF (predict T μ) :=
  isPMF_vecMul hμ hT

end Decidable

/-- The forward recursion is homogeneous in the initial weight. -/
lemma forward_const_mul (c : K) (μ : α → K) (ls : List (α → K)) :
    forward T (fun x => c * μ x) ls = fun x => c * forward T μ ls x := by
  induction ls generalizing μ with
  | nil => rfl
  | cons l ls ih =>
    have h : predict T (fun x => c * μ x) * l = fun x => c * (predict T μ * l) x := by
      funext y
      simp only [predict, Pi.mul_apply, vecMul_apply', mul_sum, sum_mul]
      exact sum_congr rfl fun x _ => by ring
    simp only [forward]
    rw [h, ih]

/-- **Sequential filtering equals conditioning on the whole history.**  If the data have
non-zero probability at every step, the filter that normalizes at every step returns the
normalization of the unnormalized forward weight, i.e. the posterior of the current
state given all observations so far. -/
theorem filter_eq_normalize_forward {ls : List (α → K)} (hμ : mass μ = 1)
    (h : EvidencesNeZero T μ ls) : filter T μ ls = normalize (forward T μ ls) := by
  induction ls generalizing μ with
  | nil => simp only [filter, forward]; exact (normalize_eq_self hμ).symm
  | cons l ls ih =>
    obtain ⟨h1, h2⟩ := h
    have hmass : mass (filterStep T μ l) = 1 := mass_normalize h1
    have hstep : filterStep T μ l =
        fun x => (evidence (predict T μ) l)⁻¹ * (predict T μ * l) x := by
      funext x
      simp only [filterStep, posterior_apply, Pi.mul_apply, div_eq_mul_inv]
      ring
    simp only [filter, forward]
    rw [ih hmass h2, hstep, forward_const_mul, normalize_const_mul (inv_ne_zero h1)]

/-- With a stochastic kernel and strictly positive likelihoods the data always have
positive probability, so the filter is well defined. -/
theorem evidencesNeZero_of_pos [DecidableEq α] (hT : T ∈ rowStochastic K α) (hμ : IsPMF μ)
    {ls : List (α → K)} (hls : ∀ l ∈ ls, ∀ x, 0 < l x) : EvidencesNeZero T μ ls := by
  induction ls generalizing μ with
  | nil => trivial
  | cons l ls ih =>
    have hl : ∀ x, 0 < l x := hls l (by simp)
    have hpred := isPMF_predict hT hμ
    have hZ : 0 < evidence (predict T μ) l := by
      have := hpred.nonempty
      obtain ⟨x, hx⟩ : ∃ x, 0 < predict T μ x := by
        by_contra hne
        simp only [not_exists, not_lt] at hne
        have h0 : ∑ x, predict T μ x ≤ 0 := sum_nonpos fun x _ => hne x
        rw [hpred.2] at h0
        exact absurd h0 (by norm_num)
      exact (evidence_pos_iff hpred.1 fun x => (hl x).le).2 ⟨x, hx, hl x⟩
    exact ⟨hZ.ne', ih (isPMF_posterior hpred.1 (fun x => (hl x).le) hZ)
      fun l' hl' => hls l' (by simp [hl'])⟩

/-! ### Several agents observing at the same time -/

/-- **Fusion of simultaneous observations.**  If two agents' observations at the same
time are conditionally independent given the state, conditioning on both at once is the
same as conditioning on one and then on the other, in either order. -/
theorem filterStep_two_agents {lA lB : α → K} (hA : evidence (predict T μ) lA ≠ 0)
    (hB : evidence (predict T μ) lB ≠ 0) :
    filterStep T μ (lA * lB) = posterior (filterStep T μ lA) lB ∧
      filterStep T μ (lA * lB) = posterior (filterStep T μ lB) lA := by
  refine ⟨(posterior_posterior hA lB).symm, ?_⟩
  rw [mul_comm]
  exact (posterior_posterior hB lA).symm

/-- **Decentralized update, centralized result.**  If each agent updates the common
prediction on its own data, the centralized filtering distribution is the product of the
two local results divided by the prediction.  The plain product would count the
prediction twice. -/
theorem filterStep_fusion_div_prior {lA lB : α → K} (hA : evidence (predict T μ) lA ≠ 0)
    (hB : evidence (predict T μ) lB ≠ 0) (hmass : mass (predict T μ) = 1) :
    normalize (fun x => filterStep T μ lA x * filterStep T μ lB x / predict T μ x) =
      filterStep T μ (lA * lB) := by
  have h1 : evidence (predict T μ) (1 * lA) ≠ 0 := by rwa [one_mul]
  have h2 : evidence (predict T μ) (1 * lB) ≠ 0 := by rwa [one_mul]
  have h3 : evidence (predict T μ) 1 ≠ 0 := by
    simp only [evidence, mul_one, hmass]; exact one_ne_zero
  have key := fusion_div_common (prior := predict T μ) (c := 1) h1 h2 h3
  have hC : posterior (predict T μ) 1 = predict T μ := by
    simp only [posterior, mul_one]; exact normalize_eq_self hmass
  simp only [one_mul, hC] at key
  exact key

/-- **The naming game as an observation update.**  With the prediction as the shared
prior, the decentralized exchange between the two agents converges to the centralized
filtering distribution given both agents' data. -/
theorem tendsto_tvDist_filter_exchange [DecidableEq α] {T : Matrix α α ℝ} {μ lA lB : α → ℝ}
    (hpred : ∀ x, 0 < predict T μ x) (hA : ∀ x, 0 < lA x) (hB : ∀ x, 0 < lB x) {ν : α → ℝ}
    (hν : IsPMF ν) :
    Tendsto (fun n => tvDist
      (ν ᵥ* exchangeKernel (speakerOf (predict T μ) lA) (listenerOf lB) ^ n)
      (filterStep T μ (lA * lB))) atTop (𝓝 0) :=
  tendsto_tvDist_exchangeKernel hpred hA hB hν

end SymbolEmergence
