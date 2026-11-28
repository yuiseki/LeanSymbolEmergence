/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Foundations.Normalize

/-!
# Bayesian posteriors on a finite latent space

For a prior `prior : α → K` on a finite latent space and a likelihood `lik : α → K`
(the probability of the data actually observed, as a function of the latent value), this
file defines

* the marginal likelihood (evidence) `evidence prior lik = ∑ a, prior a * lik a`, which
  is the normalizing constant of Bayes' rule, and
* the posterior `posterior prior lik a = prior a * lik a / evidence prior lik`.

The likelihood is an arbitrary non-negative function of the latent variable: it need not
sum to one over `α`.

## Main statements

* `isPMF_posterior`: the posterior is a probability mass function as soon as the evidence
  is positive.
* `evidence_pos_iff`: the evidence is positive iff some latent value has positive prior
  and positive likelihood.
* `posterior_posterior`: updating on one likelihood and then on a second is the same as
  updating once on their product (sequential = batch).
* `posterior_comm`: the order of two updates does not matter.
* `updateAll_eq_posterior_prod`, `updateAll_perm`: the same for any finite list of
  likelihoods, and invariance under any reordering of the list.

The product form of the likelihood of several observations is what conditional
independence gives; see `LeanSymbolEmergence.Bayesian.ConditionalIndependence`.
-/

namespace SymbolEmergence

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type*} [Fintype α]

/-- The marginal likelihood (evidence) of the data: the normalizing constant of Bayes'
rule. -/
def evidence (prior lik : α → K) : K := mass (prior * lik)

/-- The Bayesian posterior `prior a * lik a / evidence prior lik`. -/
def posterior (prior lik : α → K) : α → K := normalize (prior * lik)

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma evidence_eq_sum (prior lik : α → K) : evidence prior lik = ∑ a, prior a * lik a := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma posterior_apply (prior lik : α → K) (a : α) :
    posterior prior lik a = prior a * lik a / evidence prior lik := rfl

/-- **Positivity of the evidence.**  With a non-negative prior and likelihood, the
evidence is positive iff some latent value is both a priori possible and compatible with
the data. -/
theorem evidence_pos_iff {prior lik : α → K} (hp : ∀ a, 0 ≤ prior a) (hl : ∀ a, 0 ≤ lik a) :
    0 < evidence prior lik ↔ ∃ a, 0 < prior a ∧ 0 < lik a := by
  unfold evidence
  rw [mass_pos_iff (w := prior * lik) fun a => mul_nonneg (hp a) (hl a)]
  refine exists_congr fun a => ?_
  constructor
  · intro h
    rw [Pi.mul_apply] at h
    rcases (hp a).eq_or_lt with h0 | h0
    · simp [← h0] at h
    · exact ⟨h0, (pos_iff_pos_of_mul_pos h).1 h0⟩
  · exact fun h => mul_pos h.1 h.2

lemma evidence_pos_of_pos [Nonempty α] {prior lik : α → K} (hp : ∀ a, 0 < prior a)
    (hl : ∀ a, 0 < lik a) : 0 < evidence prior lik :=
  mass_pos_of_pos fun a => mul_pos (hp a) (hl a)

/-- **The posterior is a distribution** whenever the evidence is positive. -/
theorem isPMF_posterior {prior lik : α → K} (hp : ∀ a, 0 ≤ prior a) (hl : ∀ a, 0 ≤ lik a)
    (hZ : 0 < evidence prior lik) : IsPMF (posterior prior lik) :=
  isPMF_normalize (fun a => mul_nonneg (hp a) (hl a)) hZ

lemma posterior_nonneg {prior lik : α → K} (hp : ∀ a, 0 ≤ prior a) (hl : ∀ a, 0 ≤ lik a)
    (a : α) : 0 ≤ posterior prior lik a :=
  normalize_nonneg (fun a => mul_nonneg (hp a) (hl a)) a

lemma posterior_pos {prior lik : α → K} (hp : ∀ a, 0 ≤ prior a) (hl : ∀ a, 0 ≤ lik a)
    {a : α} (ha : 0 < prior a) (ha' : 0 < lik a) : 0 < posterior prior lik a :=
  normalize_pos (fun a => mul_nonneg (hp a) (hl a)) (mul_pos ha ha')

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The posterior does not depend on a constant factor of the likelihood, so likelihoods
only need to be known up to proportionality. -/
lemma posterior_const_mul {c : K} (hc : c ≠ 0) (prior lik : α → K) :
    posterior prior (fun a => c * lik a) = posterior prior lik := by
  unfold posterior
  rw [← normalize_const_mul hc (prior * lik)]
  congr 1; funext a; simp only [Pi.mul_apply]; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The posterior does not depend on a constant factor of the prior, so an unnormalized
prior weight gives the same posterior. -/
lemma posterior_const_mul_prior {c : K} (hc : c ≠ 0) (prior lik : α → K) :
    posterior (fun a => c * prior a) lik = posterior prior lik := by
  unfold posterior
  rw [← normalize_const_mul hc (prior * lik)]
  congr 1; funext a; simp only [Pi.mul_apply]; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Sequential update equals batch update.**  Updating the prior on `l₁`, then updating
the resulting posterior on `l₂`, is the same as updating the prior once on the product
likelihood `l₁ * l₂`.  The only assumption is that the first evidence is non-zero. -/
theorem posterior_posterior {prior l₁ : α → K} (hZ : evidence prior l₁ ≠ 0) (l₂ : α → K) :
    posterior (posterior prior l₁) l₂ = posterior prior (l₁ * l₂) := by
  unfold posterior
  rw [normalize_normalize_mul hZ, mul_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Order invariance for two updates.** -/
theorem posterior_comm {prior l₁ l₂ : α → K} (h₁ : evidence prior l₁ ≠ 0)
    (h₂ : evidence prior l₂ ≠ 0) :
    posterior (posterior prior l₁) l₂ = posterior (posterior prior l₂) l₁ := by
  rw [posterior_posterior h₁, posterior_posterior h₂, mul_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The evidence of a second update, in terms of the evidences of the prior. -/
lemma evidence_posterior (prior l₁ l₂ : α → K) :
    evidence (posterior prior l₁) l₂ = evidence prior (l₁ * l₂) / evidence prior l₁ := by
  simp only [evidence, mass, posterior, Pi.mul_apply, normalize_apply]
  rw [sum_div]
  exact sum_congr rfl fun a _ => by ring

/-! ### Any finite number of updates -/

/-- Update a prior on a list of likelihoods, one at a time, from left to right. -/
def updateAll (prior : α → K) (ls : List (α → K)) : α → K := ls.foldl posterior prior

lemma list_prod_nonneg {ls : List (α → K)} (h : ∀ l ∈ ls, ∀ a, 0 ≤ l a) (a : α) :
    0 ≤ ls.prod a := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [List.prod_cons, Pi.mul_apply]
    exact mul_nonneg (h l (by simp) a) (ih fun l' hl' => h l' (by simp [hl']))

/-- **Sequential update equals batch update, for any number of observations.**
If the prior is a distribution, all likelihoods are non-negative and the data have
positive total evidence, then updating one likelihood at a time gives the posterior for
the product likelihood. -/
theorem updateAll_eq_posterior_prod {prior : α → K} (hprior : IsPMF prior)
    {ls : List (α → K)} (hls : ∀ l ∈ ls, ∀ a, 0 ≤ l a)
    (hZ : 0 < evidence prior ls.prod) : updateAll prior ls = posterior prior ls.prod := by
  induction ls generalizing prior with
  | nil =>
    simp only [updateAll, List.foldl_nil, List.prod_nil, posterior, mul_one]
    exact hprior.normalize_eq.symm
  | cons l ls ih =>
    have hl : ∀ a, 0 ≤ l a := hls l (by simp)
    have hls' : ∀ l' ∈ ls, ∀ a, 0 ≤ l' a := fun l' hl' => hls l' (by simp [hl'])
    rw [List.prod_cons] at hZ
    have hZ₁ : 0 < evidence prior l := by
      obtain ⟨a, ha, ha'⟩ := (evidence_pos_iff hprior.1
        fun a => mul_nonneg (hl a) (list_prod_nonneg hls' a)).1 hZ
      refine (evidence_pos_iff hprior.1 hl).2 ⟨a, ha, ?_⟩
      rcases (hl a).eq_or_lt with h0 | h0
      · simp [← h0] at ha'
      · exact h0
    have hZ₂ : 0 < evidence (posterior prior l) ls.prod := by
      rw [evidence_posterior]; exact div_pos hZ hZ₁
    have := ih (isPMF_posterior hprior.1 hl hZ₁) hls' hZ₂
    simp only [updateAll, List.foldl_cons, List.prod_cons] at this ⊢
    rw [this, posterior_posterior hZ₁.ne']

/-- **Order invariance.**  Under the assumptions of `updateAll_eq_posterior_prod`, the
result of sequential updating does not depend on the order in which the observations are
processed. -/
theorem updateAll_perm {prior : α → K} (hprior : IsPMF prior)
    {ls ls' : List (α → K)} (hperm : ls.Perm ls') (hls : ∀ l ∈ ls, ∀ a, 0 ≤ l a)
    (hZ : 0 < evidence prior ls.prod) : updateAll prior ls = updateAll prior ls' := by
  have hprod : ls.prod = ls'.prod := hperm.prod_eq
  rw [updateAll_eq_posterior_prod hprior hls hZ,
    updateAll_eq_posterior_prod hprior (fun l hl => hls l (hperm.mem_iff.2 hl)) (hprod ▸ hZ),
    hprod]

end SymbolEmergence
