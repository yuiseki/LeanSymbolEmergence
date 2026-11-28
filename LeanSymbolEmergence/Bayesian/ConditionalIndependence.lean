/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Bayesian.Posterior

/-!
# Conditional independence of two observations given a latent variable

`J : α → β → γ → K` is a joint probability mass function of a latent variable `w : α`
and two observations `x : β`, `y : γ`.

## Main definitions

* `latentMarginal J`, `marginalX J`, `marginalY J`: marginals of the joint.
* `CondIndep J`: `x` and `y` are conditionally independent given `w`, in the
  division-free form `p(w,x,y) p(w) = p(w,x) p(w,y)`.
* `generativeJoint prior obsX obsY`: the joint of the generative model
  `w ∼ prior`, `x ∼ obsX w`, `y ∼ obsY w`.

## Main statements

* `isPMF_generativeJoint`: the generative model defines a joint distribution.
* `condIndep_generativeJoint`: in the generative model the observations are
  conditionally independent given the latent variable.
* `CondIndep.posterior_eq`: **factorization of the posterior.**  For any conditionally
  independent joint, the posterior of `w` given `(x, y)` is the Bayesian posterior for
  the prior `p(w)` and the product likelihood `p(x | w) p(y | w)`.
* `CondIndep.posterior_eq_sequential`: hence it can be computed by updating on `x` and
  then on `y`.
-/

namespace SymbolEmergence

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- The marginal `p(w)` of the latent variable. -/
def latentMarginal (J : α → β → γ → K) (w : α) : K := ∑ x, ∑ y, J w x y

/-- The marginal `p(w, x)`. -/
def marginalX (J : α → β → γ → K) (w : α) (x : β) : K := ∑ y, J w x y

/-- The marginal `p(w, y)`. -/
def marginalY (J : α → β → γ → K) (w : α) (y : γ) : K := ∑ x, J w x y

/-- The conditional `p(x | w)`. -/
def condX (J : α → β → γ → K) (x : β) (w : α) : K := marginalX J w x / latentMarginal J w

/-- The conditional `p(y | w)`. -/
def condY (J : α → β → γ → K) (y : γ) (w : α) : K := marginalY J w y / latentMarginal J w

/-- Conditional independence of the two observations given the latent variable:
`p(w, x, y) * p(w) = p(w, x) * p(w, y)`.  Where `p(w) > 0` this is
`p(x, y | w) = p(x | w) * p(y | w)`. -/
def CondIndep (J : α → β → γ → K) : Prop :=
  ∀ w x y, J w x y * latentMarginal J w = marginalX J w x * marginalY J w y

/-- The joint distribution of the generative model in which the latent `w` is drawn from
`prior` and the two observations are then drawn independently from `obsX w` and
`obsY w`. -/
def generativeJoint (prior : α → K) (obsX : α → β → K) (obsY : α → γ → K) :
    α → β → γ → K := fun w x y => prior w * obsX w x * obsY w y

section Generative

variable {prior : α → K} {obsX : α → β → K} {obsY : α → γ → K}

lemma marginalX_generativeJoint (hY : ∀ w, ∑ y, obsY w y = 1) (w : α) (x : β) :
    marginalX (generativeJoint prior obsX obsY) w x = prior w * obsX w x := by
  simp only [marginalX, generativeJoint]
  rw [← mul_sum, hY, mul_one]

lemma marginalY_generativeJoint (hX : ∀ w, ∑ x, obsX w x = 1) (w : α) (y : γ) :
    marginalY (generativeJoint prior obsX obsY) w y = prior w * obsY w y := by
  simp only [marginalY, generativeJoint]
  rw [← sum_mul, ← mul_sum, hX, mul_one]

lemma latentMarginal_generativeJoint (hX : ∀ w, ∑ x, obsX w x = 1)
    (hY : ∀ w, ∑ y, obsY w y = 1) (w : α) :
    latentMarginal (generativeJoint prior obsX obsY) w = prior w := by
  have h : ∀ x, ∑ y, generativeJoint prior obsX obsY w x y = prior w * obsX w x :=
    fun x => marginalX_generativeJoint hY w x
  simp only [latentMarginal, h]
  rw [← mul_sum, hX, mul_one]

/-- The generative model defines a probability distribution on triples `(w, x, y)`. -/
theorem isPMF_generativeJoint (hprior : IsPMF prior) (hX : ∀ w, IsPMF (obsX w))
    (hY : ∀ w, IsPMF (obsY w)) :
    (∀ w x y, 0 ≤ generativeJoint prior obsX obsY w x y) ∧
      ∑ w, ∑ x, ∑ y, generativeJoint prior obsX obsY w x y = 1 := by
  refine ⟨fun w x y => mul_nonneg (mul_nonneg (hprior.1 w) ((hX w).1 x)) ((hY w).1 y), ?_⟩
  have := fun w => latentMarginal_generativeJoint (prior := prior) (fun w => (hX w).2)
    (fun w => (hY w).2) w
  simp only [latentMarginal] at this
  simp only [this, hprior.2]

/-- **The generative model is conditionally independent.** -/
theorem condIndep_generativeJoint (hX : ∀ w, ∑ x, obsX w x = 1)
    (hY : ∀ w, ∑ y, obsY w y = 1) : CondIndep (generativeJoint prior obsX obsY) := by
  intro w x y
  rw [latentMarginal_generativeJoint hX hY, marginalX_generativeJoint hY,
    marginalY_generativeJoint hX]
  simp only [generativeJoint]
  ring

end Generative

variable {J : α → β → γ → K}

lemma latentMarginal_nonneg (hJ : ∀ w x y, 0 ≤ J w x y) (w : α) : 0 ≤ latentMarginal J w :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => hJ w x y

/-- If `p(w) = 0` then `p(w, x, y) = 0`. -/
lemma eq_zero_of_latentMarginal_eq_zero (hJ : ∀ w x y, 0 ≤ J w x y) {w : α}
    (h : latentMarginal J w = 0) (x : β) (y : γ) : J w x y = 0 := by
  have h1 := (sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ => hJ w x y).1 h x
    (mem_univ x)
  exact (sum_eq_zero_iff_of_nonneg fun y _ => hJ w x y).1 h1 y (mem_univ y)

/-- Under conditional independence the joint factorizes as
`p(w, x, y) = p(w) * (p(x | w) * p(y | w))`. -/
theorem CondIndep.joint_eq (h : CondIndep J) (hJ : ∀ w x y, 0 ≤ J w x y) (w : α) (x : β)
    (y : γ) : J w x y = latentMarginal J w * (condX J x w * condY J y w) := by
  by_cases h0 : latentMarginal J w = 0
  · rw [eq_zero_of_latentMarginal_eq_zero hJ h0, h0, zero_mul]
  · have := h w x y
    simp only [condX, condY]
    field_simp
    linear_combination this

/-- **Factorization of the posterior under conditional independence.**  The posterior of
the latent variable given both observations is the Bayesian posterior with prior `p(w)`
and likelihood `p(x | w) * p(y | w)`. -/
theorem CondIndep.posterior_eq (h : CondIndep J) (hJ : ∀ w x y, 0 ≤ J w x y) (x : β)
    (y : γ) :
    normalize (fun w => J w x y) = posterior (latentMarginal J) (condX J x * condY J y) := by
  unfold posterior
  congr 1
  funext w
  exact h.joint_eq hJ w x y

/-- **Sequential form.**  Under conditional independence, the posterior given both
observations is obtained by updating the prior on `x` and then on `y`. -/
theorem CondIndep.posterior_eq_sequential (h : CondIndep J) (hJ : ∀ w x y, 0 ≤ J w x y)
    (x : β) (y : γ) (hx : evidence (latentMarginal J) (condX J x) ≠ 0) :
    normalize (fun w => J w x y) =
      posterior (posterior (latentMarginal J) (condX J x)) (condY J y) := by
  rw [h.posterior_eq hJ, posterior_posterior hx]

end SymbolEmergence
