/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Bayesian.Predictive
import LeanSymbolEmergence.Emergence.Minimal

/-!
# A shared sign helps to predict what the other agent perceives

Agent `B` cannot see what agent `A` perceives.  It can predict it from its own percept
`b`, or from its own percept together with a sign `m` uttered by `A`.  The sign is drawn
from `A`'s posterior given `A`'s percept, as in the naming game.

## Main definitions

* `perceptJoint prior likA likB`: the joint weight of the two percepts,
  `∑ w, prior w * likA a w * likB b w`.
* `signalJoint prior likA likB`: the joint weight of `A`'s percept `a` and of what `B`
  knows after listening, the pair `(b, m)`.

## Main statements

* `coarsen_signalJoint`: forgetting the sign gives back the joint weight of the percepts.
* `sign_does_not_hurt`: the posterior predictive distribution of `A`'s percept given
  `(b, m)` has expected Brier score at most that of the one given `b` alone.
* `Minimal.expectedBrier_before`, `Minimal.expectedBrier_after`,
  `Minimal.sign_strictly_helps`: in the minimal model with noise `1/4`, where `A`'s
  percept is its private categorization of the two objects, the expected score drops
  from `47/63` to `74240032749/100036777984`.  The improvement is strict, and small:
  the sign tells `B` whether `A` puts the two objects in the same category, not which
  category labels `A` uses.

The statements are about expectations under the correctly specified model.  For a
particular percept the prediction after listening can be worse.
-/

namespace SymbolEmergence

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section General

variable {W OA OB : Type*} [Fintype W] [Fintype OA] [Fintype OB] [DecidableEq OA]
  [DecidableEq OB]

/-- The joint weight of the two agents' percepts; `likA a w` is the probability that `A`
perceives `a` when the latent variable is `w`. -/
def perceptJoint (prior : W → K) (likA : OA → W → K) (likB : OB → W → K) : OA → OB → K :=
  fun a b => ∑ w, prior w * likA a w * likB b w

/-- The joint weight of `A`'s percept and of `B`'s percept together with the sign that
`A` utters, drawn from `A`'s posterior given its percept. -/
def signalJoint (prior : W → K) (likA : OA → W → K) (likB : OB → W → K) : OA → OB × W → K :=
  fun a z => perceptJoint prior likA likB a z.1 * posterior prior (likA a) z.2

variable {prior : W → K} {likA : OA → W → K} {likB : OB → W → K}

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype OA] [DecidableEq OA] in
/-- Forgetting the sign gives back the joint weight of the two percepts. -/
theorem coarsen_signalJoint (hZ : ∀ a, evidence prior (likA a) ≠ 0) :
    coarsen Prod.fst (signalJoint prior likA likB) = perceptJoint prior likA likB := by
  funext a b
  have hsum : ∑ m, posterior prior (likA a) m = 1 := by
    simp only [posterior_apply, ← sum_div, ← evidence_eq_sum]
    exact div_self (hZ a)
  simp only [coarsen, signalJoint, sum_filter, Fintype.sum_prod_type]
  rw [sum_eq_single b (fun b' _ hb => by simp [hb]) (fun h => absurd (mem_univ b) h)]
  simp only [↓reduceIte, ← mul_sum, hsum, mul_one]

omit [DecidableEq OB] in
lemma signalJoint_nonneg (hp : ∀ w, 0 ≤ prior w) (hA : ∀ a w, 0 ≤ likA a w)
    (hB : ∀ b w, 0 ≤ likB b w) (a : OA) (z : OB × W) : 0 ≤ signalJoint prior likA likB a z :=
  mul_nonneg (sum_nonneg fun w _ => mul_nonneg (mul_nonneg (hp w) (hA a w)) (hB z.1 w))
    (div_nonneg (mul_nonneg (hp _) (hA a _))
      (sum_nonneg fun w _ => mul_nonneg (hp w) (hA a w)))

/-- **Listening does not hurt prediction, in expectation.**  The Bayes prediction of
`A`'s percept from `B`'s own percept and the uttered sign has expected Brier score at
most that of the Bayes prediction from `B`'s own percept alone. -/
theorem sign_does_not_hurt (hp : ∀ w, 0 ≤ prior w) (hA : ∀ a w, 0 ≤ likA a w)
    (hB : ∀ b w, 0 ≤ likB b w) (hZ : ∀ a, evidence prior (likA a) ≠ 0) :
    expectedBrier (signalJoint prior likA likB) (bayesPredictor (signalJoint prior likA likB)) ≤
      expectedBrier (perceptJoint prior likA likB)
        (bayesPredictor (perceptJoint prior likA likB)) := by
  rw [← coarsen_signalJoint hZ]
  exact expectedBrier_bayes_le_coarsen (signalJoint_nonneg hp hA hB) Prod.fst

end General

namespace Minimal

/-- The probability that an agent of the minimal model perceives the categories `c`
when the sign system is `s` (its dictionary is unknown and summed out). -/
def perceive (ε : K) (c : Obj → Cat) (s : SignSystem) : K := (observer ε).lik c s

/-- Before listening: `B` predicts `A`'s categorization from its own. -/
theorem expectedBrier_before :
    expectedBrier (perceptJoint prior (perceive (1 / 4 : ℚ)) (perceive (1 / 4)))
      (bayesPredictor (perceptJoint prior (perceive (1 / 4 : ℚ)) (perceive (1 / 4)))) =
      47 / 63 := by
  decide +kernel

/-- After listening: `B` predicts `A`'s categorization from its own and the sign system
that `A` uttered. -/
theorem expectedBrier_after :
    expectedBrier (signalJoint prior (perceive (1 / 4 : ℚ)) (perceive (1 / 4)))
      (bayesPredictor (signalJoint prior (perceive (1 / 4 : ℚ)) (perceive (1 / 4)))) =
      74240032749 / 100036777984 := by
  decide +kernel

/-- **The sign strictly improves the expected prediction** of the other agent's private
categorization, in the minimal model with noise `1/4`. -/
theorem sign_strictly_helps :
    expectedBrier (signalJoint prior (perceive (1 / 4 : ℚ)) (perceive (1 / 4)))
      (bayesPredictor (signalJoint prior (perceive (1 / 4 : ℚ)) (perceive (1 / 4)))) <
    expectedBrier (perceptJoint prior (perceive (1 / 4 : ℚ)) (perceive (1 / 4)))
      (bayesPredictor (perceptJoint prior (perceive (1 / 4 : ℚ)) (perceive (1 / 4)))) := by
  rw [expectedBrier_before, expectedBrier_after]
  norm_num

end Minimal

end SymbolEmergence
