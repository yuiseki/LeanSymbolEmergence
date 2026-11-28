/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Bayesian.Posterior

/-!
# Posterior predictive distributions and the value of information

A quantity `y : Y` is to be predicted from information `z : Z`.  Their joint weight is
`p y z`.  A *predictor* assigns to every `z` a function `q z : Y → K`, read as predicted
probabilities, and is scored by the Brier score
`brier (q z) y = ∑ y', (q z y' - [y' = y])²`.

## Main definitions

* `bayesPredictor p`: the posterior predictive distribution `p(y | z)`.
* `expectedBrier p q`: the expected Brier score of the predictor `q` under `p`.
* `coarsen g p`: the joint weight of `y` and the coarser information `g z`.

## Main statements

* `isPMF_bayesPredictor`: the posterior predictive distribution is a probability
  distribution whenever the information has positive probability.
* `expectedBrier_eq_bayes_add`: the expected score of any predictor is the expected
  score of the Bayes predictor plus a non-negative term.
* `bayesPredictor_optimal`: the Bayes predictor minimizes the expected Brier score.
* `expectedBrier_bayes_le_coarsen`: **more information does not hurt in expectation.**
  The Bayes predictor that uses `z` has expected score at most that of the Bayes
  predictor that uses only `g z`.

These are statements about expectations under the *same* joint weight that defines the
predictor: the model is assumed to be correctly specified.  Nothing is claimed for an
individual outcome, and nothing for a predictor built from a wrong model (see
`Counterexamples/Limits.lean`).  The results are classical: the Brier score is a proper
scoring rule.
-/

namespace SymbolEmergence

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Y Z Z' : Type*} [Fintype Y] [Fintype Z] [Fintype Z'] [DecidableEq Y]

/-- The Brier score of the predicted probabilities `q` when the outcome is `y`. -/
def brier (q : Y → K) (y : Y) : K := ∑ y', (q y' - if y' = y then 1 else 0) ^ 2

/-- The expected Brier score of the predictor `q` under the joint weight `p`. -/
def expectedBrier (p : Y → Z → K) (q : Z → Y → K) : K := ∑ z, ∑ y, p y z * brier (q z) y

/-- The posterior predictive distribution of `y` given the information `z`. -/
def bayesPredictor (p : Y → Z → K) : Z → Y → K := fun z => normalize fun y => p y z

omit [DecidableEq Y] [Fintype Z] in
/-- **The posterior predictive distribution is a probability distribution**, for
information of positive probability. -/
theorem isPMF_bayesPredictor {p : Y → Z → K} (hp : ∀ y z, 0 ≤ p y z) {z : Z}
    (hz : 0 < ∑ y, p y z) : IsPMF (bayesPredictor p z) :=
  isPMF_normalize (fun y => hp y z) hz

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The score summed against the weights of one column, in closed form. -/
lemma sum_mul_brier (c q : Y → K) :
    ∑ y, c y * brier q y = ∑ y', ((∑ y, c y) * q y' ^ 2 - 2 * q y' * c y' + c y') := by
  simp only [brier, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y' _ => ?_
  have h : ∀ y, c y * (q y' - if y' = y then 1 else 0) ^ 2 =
      c y * q y' ^ 2 - (if y' = y then 2 * q y' * c y else 0) +
        (if y' = y then c y else 0) := by
    intro y; split_ifs <;> ring
  simp only [h, sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_mul]

/-- For one value of the information: the score of any prediction is the score of the
posterior predictive distribution plus the squared distance to it. -/
lemma sum_mul_brier_eq {c : Y → K} (hc : ∀ y, 0 ≤ c y) (q : Y → K) :
    ∑ y, c y * brier q y =
      ∑ y, c y * brier (normalize c) y + (∑ y, c y) * ∑ y', (q y' - normalize c y') ^ 2 := by
  rw [sum_mul_brier, sum_mul_brier, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y' _ => ?_
  rcases (sum_nonneg fun y _ => hc y : 0 ≤ ∑ y, c y).eq_or_lt with hm | hm
  · have h0 : c y' = 0 := (sum_eq_zero_iff_of_nonneg fun y _ => hc y).1 hm.symm y' (mem_univ _)
    simp [← hm, h0]
  · simp only [normalize_apply, mass]
    field_simp
    ring

/-- **Decomposition of the expected Brier score.** -/
theorem expectedBrier_eq_bayes_add {p : Y → Z → K} (hp : ∀ y z, 0 ≤ p y z) (q : Z → Y → K) :
    expectedBrier p q = expectedBrier p (bayesPredictor p) +
      ∑ z, (∑ y, p y z) * ∑ y', (q z y' - bayesPredictor p z y') ^ 2 := by
  simp only [expectedBrier, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => sum_mul_brier_eq (fun y => hp y z) (q z)

/-- **The posterior predictive distribution is the best predictor in expectation**, for
the Brier score, among all predictors that use the same information. -/
theorem bayesPredictor_optimal {p : Y → Z → K} (hp : ∀ y z, 0 ≤ p y z) (q : Z → Y → K) :
    expectedBrier p (bayesPredictor p) ≤ expectedBrier p q := by
  rw [expectedBrier_eq_bayes_add hp q]
  exact le_add_of_nonneg_right (sum_nonneg fun z _ =>
    mul_nonneg (sum_nonneg fun y _ => hp y z) (sum_nonneg fun y' _ => sq_nonneg _))

/-- The joint weight of `y` and the coarser information `g z`. -/
def coarsen [DecidableEq Z'] (g : Z → Z') (p : Y → Z → K) : Y → Z' → K :=
  fun y z' => ∑ z ∈ univ.filter (fun z => g z = z'), p y z

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A predictor that uses only the coarse information has the same expected score under
the fine and under the coarse joint weight. -/
lemma expectedBrier_comp [DecidableEq Z'] (g : Z → Z') (p : Y → Z → K) (q : Z' → Y → K) :
    expectedBrier p (fun z => q (g z)) = expectedBrier (coarsen g p) q := by
  simp only [expectedBrier, coarsen, sum_mul]
  rw [← sum_fiberwise univ g]
  refine sum_congr rfl fun z' _ => ?_
  calc ∑ z ∈ univ.filter (fun z => g z = z'), ∑ y, p y z * brier (q (g z)) y
      = ∑ z ∈ univ.filter (fun z => g z = z'), ∑ y, p y z * brier (q z') y :=
        sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2]
    _ = ∑ y, ∑ z ∈ univ.filter (fun z => g z = z'), p y z * brier (q z') y := sum_comm

/-- **More information does not hurt in expectation.**  Under a correctly specified
model, the posterior predictive distribution given `z` has expected Brier score at most
that of the posterior predictive distribution given the coarser `g z`. -/
theorem expectedBrier_bayes_le_coarsen [DecidableEq Z'] {p : Y → Z → K}
    (hp : ∀ y z, 0 ≤ p y z) (g : Z → Z') :
    expectedBrier p (bayesPredictor p) ≤
      expectedBrier (coarsen g p) (bayesPredictor (coarsen g p)) := by
  rw [← expectedBrier_comp]
  exact bayesPredictor_optimal hp _

end SymbolEmergence
