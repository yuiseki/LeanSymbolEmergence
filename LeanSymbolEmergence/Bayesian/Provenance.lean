/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Bayesian.ConditionalIndependence

/-!
# Evidence that is not independent: duplicates, shared evidence, derived data

Multiplying likelihoods is correct when the observations are conditionally independent
given the latent variable.  This file records what happens otherwise.

## Duplicated observations

* `posterior_duplicate`: updating twice on the same likelihood `l` is updating once on
  `l * l`.
* `duplicate_odds`: this multiplies the posterior odds between any two latent values by
  their likelihood ratio once more, so
* `duplicate_overconfident`: the duplicated posterior is strictly more confident than
  the correct one, in favour of whatever the observation favoured.
* `posterior_duplicate_eq_of_const`: it is harmless only if the observation was
  uninformative.

## Shared evidence

Two agents have a common likelihood `c` (evidence both have seen) and private
likelihoods `a`, `b`.  Their local posteriors are `posterior prior (c * a)` and
`posterior prior (c * b)`.

* `naive_fusion`: normalizing the product of the local posteriors gives the posterior
  for prior `prior * prior` and likelihood `c * c * (a * b)`: the prior and the common
  evidence are counted twice.
* `fusion_div_common`: dividing by the posterior given the common evidence alone
  corrects this exactly: `normalize (pA * pB / pC) = posterior prior (c * a * b)`.
  The correction needs the common posterior `pC` to be known, and the private evidence
  to be conditionally independent given the latent variable.

## Derived and synthetic data

* `posterior_derived`: if `y` is generated from the observation `x` alone, with
  probability `gen x y` not depending on the latent variable, then conditioning on
  `(x, y)` gives the same posterior as conditioning on `x`: `y` is not new evidence
  about the world.
* `posterior_general_sequential`: without conditional independence, sequential updating
  is still correct if the second update uses the likelihood of `y` *given* `x`,
  `p(y ∣ x, w)`, in place of the marginal `p(y ∣ w)`.

Counterexamples are in `LeanSymbolEmergence/Counterexamples/DoubleCounting.lean`.
-/

namespace SymbolEmergence

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-! ### Duplicated observations -/

/-- Updating twice on the same observation is updating on the squared likelihood. -/
theorem posterior_duplicate {prior l : α → K} (hZ : evidence prior l ≠ 0) :
    posterior (posterior prior l) l = posterior prior (l * l) :=
  posterior_posterior hZ l

/-- **Duplication multiplies the odds again.**  Between any two latent values, the odds
under the duplicated posterior are the correct posterior odds times the likelihood
ratio. -/
theorem duplicate_odds {prior l : α → K} (hZ : evidence prior l ≠ 0)
    (hZ2 : evidence prior (l * l) ≠ 0) (x y : α) :
    posterior prior (l * l) x * (posterior prior l y * l y) =
      posterior prior (l * l) y * (posterior prior l x * l x) := by
  simp only [posterior_apply, Pi.mul_apply]
  field_simp

/-- **Duplication makes the posterior overconfident.**  If the observation favours `x`
over `y` (`l y < l x`) and both have positive prior and likelihood, counting the
observation twice strictly increases the posterior odds of `x` against `y`. -/
theorem duplicate_overconfident {prior l : α → K} (hp : ∀ a, 0 ≤ prior a)
    (hl : ∀ a, 0 ≤ l a) {x y : α} (hx : 0 < prior x) (hy : 0 < prior y) (hly : 0 < l y)
    (hlt : l y < l x) :
    posterior prior l x * posterior prior (l * l) y <
      posterior prior l y * posterior prior (l * l) x := by
  have hlx : 0 < l x := hly.trans hlt
  have hZ : 0 < evidence prior l := (evidence_pos_iff hp hl).2 ⟨x, hx, hlx⟩
  have hZ2 : 0 < evidence prior (l * l) :=
    (evidence_pos_iff hp fun a => mul_nonneg (hl a) (hl a)).2 ⟨x, hx, mul_pos hlx hlx⟩
  simp only [posterior_apply, Pi.mul_apply]
  rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff_of_pos_right (mul_pos hZ hZ2)]
  have h1 : 0 < prior x * prior y * l x * l y := by positivity
  nlinarith

/-- Duplication is harmless when the observation does not discriminate between latent
values. -/
theorem posterior_duplicate_eq_of_const {prior l : α → K} {c : K} (hc : c ≠ 0)
    (hl : ∀ a, l a = c) : posterior prior (l * l) = posterior prior l := by
  have h1 : l = fun a => c * (1 : α → K) a := by funext a; simp [hl]
  have h2 : l * l = fun a => (c * c) * (1 : α → K) a := by funext a; simp [hl]
  rw [h2, posterior_const_mul (mul_ne_zero hc hc), h1, posterior_const_mul hc]

/-! ### Shared evidence -/

/-- **Naive fusion double counts.**  The normalized product of two local posteriors that
share the prior and a common likelihood `c` is the posterior in which the prior and `c`
enter twice. -/
theorem naive_fusion {prior c a b : α → K} (hA : evidence prior (c * a) ≠ 0)
    (hB : evidence prior (c * b) ≠ 0) :
    normalize (posterior prior (c * a) * posterior prior (c * b)) =
      posterior (prior * prior) (c * c * (a * b)) := by
  have h : posterior prior (c * a) * posterior prior (c * b) =
      fun w => (evidence prior (c * a) * evidence prior (c * b))⁻¹ *
        ((prior * prior) * (c * c * (a * b))) w := by
    funext w
    simp only [Pi.mul_apply, posterior_apply]
    field_simp
  rw [h, normalize_const_mul (inv_ne_zero (mul_ne_zero hA hB))]
  rfl

/-- **Fusion with the common information divided out.**  If the posterior `pC` given
the common evidence alone is known, dividing the product of the local posteriors by it
gives exactly the posterior given the common evidence and both private evidences. -/
theorem fusion_div_common {prior c a b : α → K} (hA : evidence prior (c * a) ≠ 0)
    (hB : evidence prior (c * b) ≠ 0) (hC : evidence prior c ≠ 0) :
    normalize (fun w => posterior prior (c * a) w * posterior prior (c * b) w /
        posterior prior c w) = posterior prior (c * a * b) := by
  have h : (fun w => posterior prior (c * a) w * posterior prior (c * b) w /
      posterior prior c w) =
      fun w => (evidence prior c / (evidence prior (c * a) * evidence prior (c * b))) *
        (prior * (c * a * b)) w := by
    funext w
    simp only [Pi.mul_apply, posterior_apply]
    by_cases h0 : prior w * c w = 0
    · have h1 : prior w * (c w * a w) = 0 := by rw [← mul_assoc, h0, zero_mul]
      have h2 : prior w * (c w * a w * b w) = 0 := by
        rw [mul_assoc (c w), ← mul_assoc (prior w), h0, zero_mul]
      rw [h1, h2]; simp
    · have hp : prior w ≠ 0 := left_ne_zero_of_mul h0
      have hc : c w ≠ 0 := right_ne_zero_of_mul h0
      field_simp
  rw [h, normalize_const_mul (div_ne_zero hC (mul_ne_zero hA hB))]
  rfl

/-! ### Derived data and general sequential updating -/

/-- **Data derived from an observation is not new evidence.**  If `y` is generated from
`x` with a probability `g = gen x y` that does not depend on the latent variable, the
posterior given `(x, y)` is the posterior given `x`. -/
theorem posterior_derived {prior l : α → K} {g : K} (hg : g ≠ 0) :
    normalize (fun w => prior w * l w * g) = posterior prior l := by
  unfold posterior
  rw [← normalize_const_mul hg (prior * l)]
  congr 1
  funext w
  simp only [Pi.mul_apply]
  ring

/-- The conditional `p(y ∣ x, w)`. -/
def condYGivenX (J : α → β → γ → K) (x : β) (y : γ) (w : α) : K := J w x y / marginalX J w x

/-- If `p(w, x) = 0` then `p(w, x, y) = 0`. -/
lemma eq_zero_of_marginalX_eq_zero {J : α → β → γ → K} (hJ : ∀ w x y, 0 ≤ J w x y) {w : α}
    {x : β} (h : marginalX J w x = 0) (y : γ) : J w x y = 0 :=
  (sum_eq_zero_iff_of_nonneg fun y _ => hJ w x y).1 h y (mem_univ y)

/-- **Sequential updating without conditional independence.**  For an arbitrary joint
distribution, updating on `x` and then on `y` is correct provided the second update uses
the likelihood of `y` given `x`.  Conditional independence is exactly the case in which
that likelihood does not depend on `x`. -/
theorem posterior_general_sequential {J : α → β → γ → K} (hJ : ∀ w x y, 0 ≤ J w x y)
    (x : β) (y : γ) (hx : evidence (latentMarginal J) (condX J x) ≠ 0) :
    normalize (fun w => J w x y) =
      posterior (posterior (latentMarginal J) (condX J x)) (condYGivenX J x y) := by
  rw [posterior_posterior hx]
  unfold posterior
  congr 1
  funext w
  simp only [Pi.mul_apply, condX, condYGivenX]
  by_cases h0 : latentMarginal J w = 0
  · rw [eq_zero_of_latentMarginal_eq_zero hJ h0, h0, zero_mul]
  · by_cases h1 : marginalX J w x = 0
    · rw [eq_zero_of_marginalX_eq_zero hJ h1, h1]; simp
    · field_simp

end SymbolEmergence
