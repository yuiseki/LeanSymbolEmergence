/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Bayesian.Provenance

/-!
# Counterexamples: counting evidence twice gives a wrong posterior

Two latent values with prior `(1/3, 2/3)` and one observation with likelihood
`(1, 1/2)`.

* The correct posterior is `(1/2, 1/2)`.
* Treating the observation as two independent observations gives `(2/3, 1/3)`
  (`duplicate_ne`).
* A copy of the observation is "synthetic data": it is generated from the observation
  alone.  Treated correctly it changes nothing (`synthetic_copy_eq`); treated as an
  independent real observation it is the duplicate above (`synthetic_as_real_ne`).
* Two agents share the prior and a common observation with likelihood `(1/2, 1)`, and
  each has private evidence.  The normalized product of their local posteriors is not
  the posterior given all the evidence (`naive_fusion_ne`); dividing by the posterior
  given the common evidence repairs it (`fusion_div_common_eq`).
-/

namespace SymbolEmergence.Counterexamples

/-- Prior on two latent values. -/
def dcPrior : Bool → ℚ := fun w => if w then 2 / 3 else 1 / 3

/-- Likelihood of the observation actually made. -/
def dcLik : Bool → ℚ := fun w => if w then 1 / 2 else 1

/-- The correct posterior is `(1/2, 1/2)`. -/
theorem correct_posterior : posterior dcPrior dcLik false = 1 / 2 := by decide +kernel

/-- **Counting an observation twice gives a different, overconfident posterior.** -/
theorem duplicate_ne :
    posterior (posterior dcPrior dcLik) dcLik false = 2 / 3 ∧
      posterior (posterior dcPrior dcLik) dcLik ≠ posterior dcPrior dcLik := by
  decide +kernel

/-- A copy of the observation, recognized as derived from it, changes nothing. -/
theorem synthetic_copy_eq :
    normalize (fun w => dcPrior w * dcLik w * 1) = posterior dcPrior dcLik :=
  posterior_derived one_ne_zero

/-- **Synthetic data used as an independent real observation gives a wrong
posterior.**  The copy has the same marginal likelihood as the original; multiplying it
in as if it were independent is the duplicate above. -/
theorem synthetic_as_real_ne :
    posterior dcPrior (dcLik * dcLik) ≠ posterior dcPrior dcLik := by
  decide +kernel

/-- Likelihood of an observation that both agents have seen. -/
def dcCommon : Bool → ℚ := fun w => if w then 1 else 1 / 2

/-- Private evidence of agent `A`. -/
def dcPrivA : Bool → ℚ := fun w => if w then 1 else 1 / 2

/-- Private evidence of agent `B`. -/
def dcPrivB : Bool → ℚ := fun w => if w then 1 / 3 else 1

/-- **The product of local posteriors with shared evidence is wrong.**  Both agents hold
the prior and the common observation; each also has private evidence.  The normalized
product of their posteriors is not the posterior given all the evidence. -/
theorem naive_fusion_ne :
    normalize (posterior dcPrior (dcCommon * dcPrivA) * posterior dcPrior (dcCommon * dcPrivB)) ≠
      posterior dcPrior (dcCommon * dcPrivA * dcPrivB) := by
  decide +kernel

/-- Dividing out the posterior given the common evidence repairs it, here as in
general. -/
theorem fusion_div_common_eq :
    normalize (fun w => posterior dcPrior (dcCommon * dcPrivA) w *
        posterior dcPrior (dcCommon * dcPrivB) w / posterior dcPrior dcCommon w) =
      posterior dcPrior (dcCommon * dcPrivA * dcPrivB) :=
  fusion_div_common (by decide +kernel) (by decide +kernel) (by decide +kernel)

end SymbolEmergence.Counterexamples
