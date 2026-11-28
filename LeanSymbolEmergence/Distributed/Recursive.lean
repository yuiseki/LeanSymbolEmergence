/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Distributed.MultiAgent
import LeanSymbolEmergence.Markov.Perturbation

/-!
# A recursive naming game with finitely many inner iterations

Agents `0, 1, 2, …` hold likelihoods `lik k`.  The target at level `k` is the posterior
given the data of agents `0, …, k`.

The *simplified recursive naming game* analysed here:

* level `0`: agent `0` utters an exact sample of its own posterior;
* level `k + 1`: a chain on the sign of agent `k + 1` is started from a fixed law `ν₀`
  and run for `T` steps; in each step a fresh output of level `k` is proposed and agent
  `k + 1` accepts with its own likelihood ratio.  The sign after `T` steps is the output
  of level `k + 1`.

With `T → ∞` every level is exact; that idealization is `groupExchange_isStationary`.
For finite `T` the output of each level is only approximately distributed as its target.

## Main statements

* `recursiveNamingGame_error_le`: for every depth `d` there is `δ ∈ (0, 1]` such that
  for every `T` the output of level `d` is within
  `(1 - δ) ^ T * ∑ j < d, (1 / δ) ^ j` of the posterior of the agents `0, …, d`.
* `recursiveNamingGame_tendsto`: hence the error tends to zero as `T → ∞`.
* `judgments_eq`: one output of level `d` costs `∑ i < d, T ^ (i + 1)` judgments by
  listeners.  The bound improves geometrically in `T` while the cost grows like `T ^ d`.

## What this is not

It is not the algorithm of Inukai et al. (2023) with finite `T`.  There the inner games
keep their state between outer steps, so the proposal depends on the past; that chain
lives on the product of all agents' signs and is not covered.  The paper's statements
are limits as `T → ∞`; the statements here give a rate for the simplified algorithm and
no information about the paper's finite-`T` algorithm.  The constant `δ` is not
computed: it comes from positivity on a finite set.
-/

namespace SymbolEmergence

open Finset Matrix Filter Topology

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The posterior given the data of the agents `0, …, k`. -/
def levelTarget {K : Type*} [Field K] (prior : W → K) (lik : ℕ → W → K) (k : ℕ) : W → K :=
  posterior prior (groupLik lik (range (k + 1)))

/-- The law of the output of level `d` of the simplified recursive naming game with `T`
inner steps per level. -/
def recursiveLaw {K : Type*} [Field K] [LinearOrder K] (prior : W → K) (lik : ℕ → W → K)
    (ν₀ : W → K) (T : ℕ) : ℕ → W → K :=
  nestedLaw (levelTarget prior lik) (fun k => (unanimousListener lik {k + 1}).accept) ν₀ T

/-- The number of listener judgments needed for one output of level `d`. -/
def judgments (T : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => T * (judgments T d + 1)

/-- One output of level `d` costs `T + T² + … + T^d` judgments. -/
theorem judgments_eq (T d : ℕ) : judgments T d = ∑ i ∈ range d, T ^ (i + 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [judgments, ih, sum_range_succ', mul_add, mul_sum]
    simp only [pow_succ, pow_zero, one_mul, mul_one]
    congr 1
    exact sum_congr rfl fun i _ => by ring

section Real

variable {prior : W → ℝ} {lik : ℕ → W → ℝ}

/-- The exact chain of level `k + 1` is the exchange between the group `0, …, k` and the
single listener `k + 1`. -/
lemma proposeAccept_level (prior : W → ℝ) (lik : ℕ → W → ℝ) (k : ℕ) :
    proposeAccept (indepKernel (levelTarget prior lik k))
        (unanimousListener lik {k + 1}).accept =
      groupExchange prior lik (range (k + 1)) {k + 1} := rfl

lemma levelTarget_succ (prior : W → ℝ) (lik : ℕ → W → ℝ) (k : ℕ) :
    levelTarget prior lik (k + 1) =
      normalize (groupWeight prior lik (range (k + 1) ∪ {k + 1})) := by
  have : range (k + 1 + 1) = range (k + 1) ∪ {k + 1} := by
    rw [range_add_one, union_comm]; rfl
  rw [levelTarget, this]
  rfl

/-- **Error of the simplified recursive naming game with `T` inner steps.**  For a
positive prior and positive likelihoods, and every depth `d`, there is a constant
`δ ∈ (0, 1]` such that for every number `T` of inner steps the output of level `d` is
within `(1 - δ) ^ T * ∑ j < d, (1 / δ) ^ j` of the posterior given the data of the
agents `0, …, d`. -/
theorem recursiveNamingGame_error_le (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w)
    {ν₀ : W → ℝ} (hν₀ : IsPMF ν₀) (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ T : ℕ,
      tvDist (recursiveLaw prior lik ν₀ T d) (levelTarget prior lik d) ≤
        (1 - δ) ^ T * ∑ j ∈ range d, (1 / δ) ^ j := by
  have := hν₀.nonempty
  have hmin : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k < d, ∃ m : W → ℝ,
      (∀ x y, m y ≤ proposeAccept (indepKernel (levelTarget prior lik k))
        (unanimousListener lik {k + 1}).accept x y) ∧ δ ≤ ∑ y, m y := by
    induction d with
    | zero => exact ⟨1, one_pos, le_rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ d ih =>
      obtain ⟨δ, hδ, hδ1, h⟩ := ih
      obtain ⟨m, hm, hm'⟩ := exists_minorization_of_pos
        (groupExchange_pos hp hl (range (d + 1)) {d + 1})
      refine ⟨min δ (∑ y, m y), lt_min hδ hm', (min_le_left _ _).trans hδ1, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · obtain ⟨m', hm1, hm2⟩ := h k hk
        exact ⟨m', hm1, (min_le_left _ _).trans hm2⟩
      · exact ⟨m, hm, min_le_right _ _⟩
  obtain ⟨δ, hδ, hδ1, hmin⟩ := hmin
  refine ⟨δ, hδ, hδ1, fun T => ?_⟩
  refine recursive_error_le (target := levelTarget prior lik)
    (fun k => isPMF_posterior (fun w => (hp w).le) (fun w => (groupLik_pos hp hl _ w).le)
      (evidence_pos_of_pos hp (groupLik_pos hp hl _)))
    (fun k x y => (unanimous_accept_pos hp hl {k + 1} x y).le)
    (fun k => unanimous_accept_le_one hl {k + 1}) hν₀ hδ hδ1 T d hmin fun k _ => ?_
  rw [proposeAccept_level, levelTarget_succ]
  exact groupExchange_isStationary hp hl (by simp)

/-- **More inner iterations repair the approximation.**  For every fixed depth, the law
of the output of the simplified recursive naming game converges in total variation, as
the number of inner steps tends to infinity, to the posterior given the data of all the
agents involved. -/
theorem recursiveNamingGame_tendsto (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w)
    {ν₀ : W → ℝ} (hν₀ : IsPMF ν₀) (d : ℕ) :
    Tendsto (fun T : ℕ => tvDist (recursiveLaw prior lik ν₀ T d) (levelTarget prior lik d))
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hδ1, h⟩ := recursiveNamingGame_error_le hp hl hν₀ d
  exact squeeze_zero (fun T => tvDist_nonneg _ _) h (tendsto_recursive_error hδ hδ1 d)

end Real

end SymbolEmergence
