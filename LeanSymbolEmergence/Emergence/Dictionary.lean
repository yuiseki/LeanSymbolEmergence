/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Distributed.TwoAgent

/-!
# Shared sign systems with unknown local dictionaries

A model in which the meaning of the shared signs is not given in advance.

* There is a finite set `Obj` of objects and a finite set `Sign` of candidate signs.
  Both are known to all agents, and so is the identity of each object (joint attention).
* A *sign system* is an assignment `s : Obj → Sign`.  It is the shared latent variable.
* Each observer has its own finite set `Cat` of internal categories and an unknown
  *local dictionary* `d : Sign → Cat`, with a prior `dictPrior`.
* The observer perceives, for each object `x`, a category drawn from the noisy channel
  `channel (d (s x))`.

Marginalizing the dictionary gives the observer's local likelihood of a sign system,
`Observer.lik`.  With it the model is an instance of the two-agent setting of
`LeanSymbolEmergence.Distributed.TwoAgent`, where the sign exchanged is a whole sign
system.

## Main statements

* `Observer.lik_nonneg`, `sum_fullPosterior`: marginalizing the local dictionaries gives
  a legitimate likelihood, and the marginal of the joint posterior over
  (sign system, dictionary of `A`, dictionary of `B`) is the posterior of the sign
  system.
* `Observer.lik_perm`: if the dictionary prior does not prefer any sign, the likelihood
  is invariant under every permutation of the signs.
* `posterior_perm`: hence so is the posterior, when the prior on sign systems is
  symmetric.
* `posterior_le_half_of_perm_ne`: **names are not identifiable.**  No data can give a
  sign system that is moved by some permutation of signs posterior probability above
  one half.

## Scope

The sets of objects and of candidate signs are fixed and known.  This model does not
address the emergence of the vocabulary size, the discovery of objects, or
compositional language.
-/

namespace SymbolEmergence

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Obj Sign Cat CatA CatB : Type*}

/-- An observer with internal categories `Cat`: a prior over its unknown local
dictionary from signs to categories, and its perceptual noise. -/
structure Observer (K : Type*) (Sign : Type*) (Cat : Type*) where
  /-- Prior over local dictionaries `d : Sign → Cat`. -/
  dictPrior : (Sign → Cat) → K
  /-- `channel k c` is the probability of perceiving category `c` when the dictionary
  says `k`. -/
  channel : Cat → Cat → K

namespace Observer

variable [Fintype Obj] [Fintype Sign] [Fintype Cat] [DecidableEq Sign]

/-- The probability of the perceived categories `c` given a dictionary `d` and a sign
system `s`: perceptions of different objects are independent. -/
def likGivenDict (o : Observer K Sign Cat) (c : Obj → Cat) (d : Sign → Cat)
    (s : Obj → Sign) : K := ∏ x, o.channel (d (s x)) (c x)

/-- The local likelihood of a sign system: the unknown dictionary is marginalized
out. -/
def lik (o : Observer K Sign Cat) (c : Obj → Cat) (s : Obj → Sign) : K :=
  ∑ d, o.dictPrior d * o.likGivenDict c d s

variable {o : Observer K Sign Cat}

lemma lik_nonneg (hd : ∀ d, 0 ≤ o.dictPrior d) (hc : ∀ k c, 0 ≤ o.channel k c)
    (c : Obj → Cat) (s : Obj → Sign) : 0 ≤ o.lik c s :=
  sum_nonneg fun d _ => mul_nonneg (hd d) (prod_nonneg fun _ _ => hc _ _)

lemma lik_pos [Nonempty (Sign → Cat)] (hd : ∀ d, 0 < o.dictPrior d)
    (hc : ∀ k c, 0 < o.channel k c) (c : Obj → Cat) (s : Obj → Sign) : 0 < o.lik c s :=
  sum_pos (fun d _ => mul_pos (hd d) (prod_pos fun _ _ => hc _ _)) univ_nonempty

/-- **Symmetry of the marginal likelihood.**  If the dictionary prior is invariant under
relabelling the signs by `σ`, then renaming the signs of a sign system by `σ` does not
change its likelihood. -/
theorem lik_perm (σ : Equiv.Perm Sign) (hσ : ∀ d : Sign → Cat, o.dictPrior (d ∘ σ) = o.dictPrior d)
    (c : Obj → Cat) (s : Obj → Sign) : o.lik c (σ ∘ s) = o.lik c s := by
  unfold lik likGivenDict
  rw [← Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl Cat))
    (fun d => o.dictPrior d * ∏ x, o.channel (d (s x)) (c x))]
  refine sum_congr rfl fun d _ => ?_
  have h : (σ.symm.arrowCongr (Equiv.refl Cat)) d = d ∘ σ := by
    funext a; simp [Equiv.arrowCongr]
  rw [h, hσ]
  rfl

end Observer

section Joint

variable [Fintype Obj] [DecidableEq Obj] [Fintype Sign] [Fintype CatA] [Fintype CatB]
  [DecidableEq Sign]

/-- The unnormalized joint weight of a sign system and the two local dictionaries, given
what the two observers perceived. -/
def fullWeight (prior : (Obj → Sign) → K) (oA : Observer K Sign CatA)
    (oB : Observer K Sign CatB) (cA : Obj → CatA) (cB : Obj → CatB) (s : Obj → Sign)
    (dA : Sign → CatA) (dB : Sign → CatB) : K :=
  prior s * (oA.dictPrior dA * oA.likGivenDict cA dA s) *
    (oB.dictPrior dB * oB.likGivenDict cB dB s)

/-- The joint posterior of sign system and local dictionaries (signs *and* their
meanings for each agent). -/
def fullPosterior (prior : (Obj → Sign) → K) (oA : Observer K Sign CatA)
    (oB : Observer K Sign CatB) (cA : Obj → CatA) (cB : Obj → CatB) (s : Obj → Sign)
    (dA : Sign → CatA) (dB : Sign → CatB) : K :=
  fullWeight prior oA oB cA cB s dA dB /
    ∑ s', ∑ dA', ∑ dB', fullWeight prior oA oB cA cB s' dA' dB'

variable {prior : (Obj → Sign) → K} {oA : Observer K Sign CatA} {oB : Observer K Sign CatB}
  {cA : Obj → CatA} {cB : Obj → CatB}

/-- Summing the joint weight over both dictionaries gives the two-agent joint weight of
the marginal likelihoods. -/
lemma sum_fullWeight (s : Obj → Sign) :
    ∑ dA, ∑ dB, fullWeight prior oA oB cA cB s dA dB =
      jointWeight prior (oA.lik cA) (oB.lik cB) s := by
  simp only [fullWeight, jointWeight, Observer.lik]
  rw [mul_assoc, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun dA _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun dB _ => by ring

/-- **Marginalizing the local dictionaries is legitimate.**  The marginal over both
dictionaries of the joint posterior of (sign system, dictionaries) is the Bayesian
posterior of the sign system for the marginal likelihoods. -/
theorem sum_fullPosterior (s : Obj → Sign) :
    ∑ dA, ∑ dB, fullPosterior prior oA oB cA cB s dA dB =
      posterior prior (oA.lik cA * oB.lik cB) s := by
  simp only [fullPosterior]
  simp_rw [← sum_div, sum_fullWeight]
  rw [← normalize_jointWeight]
  rfl

end Joint

/-! ### Symmetry and non-identifiability of names -/

section Symmetry

variable {α : Type*} [Fintype α]

/-- The posterior takes equal values at two points where prior and likelihood agree. -/
lemma posterior_eq_of_eq {prior lik : α → K} {a b : α} (hp : prior a = prior b)
    (hl : lik a = lik b) : posterior prior lik a = posterior prior lik b := by
  simp only [posterior_apply, hp, hl]

/-- Two distinct points of a distribution have total probability at most one. -/
lemma IsPMF.add_le_one [DecidableEq α] {p : α → K} (hp : IsPMF p) {a b : α} (h : a ≠ b) :
    p a + p b ≤ 1 := by
  rw [← hp.2, ← sum_pair h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hp.1 x

variable [Fintype Obj] [Fintype Sign] [DecidableEq Sign] [DecidableEq Obj]

/-- **The posterior is invariant under permutations of the signs**, when the prior on
sign systems and the likelihood are. -/
theorem posterior_perm {prior lik : (Obj → Sign) → K} (σ : Equiv.Perm Sign)
    (hp : ∀ s, prior (σ ∘ s) = prior s) (hl : ∀ s, lik (σ ∘ s) = lik s) (s : Obj → Sign) :
    posterior prior lik (σ ∘ s) = posterior prior lik s :=
  posterior_eq_of_eq (hp s) (hl s)

/-- **Names are not identifiable.**  If prior and likelihood are invariant under a
permutation `σ` of the signs, then a sign system that `σ` changes has posterior
probability at most `1/2`, whatever the data. -/
theorem posterior_le_half_of_perm_ne {prior lik : (Obj → Sign) → K} (σ : Equiv.Perm Sign)
    (hp : ∀ s, prior (σ ∘ s) = prior s) (hl : ∀ s, lik (σ ∘ s) = lik s)
    (hpost : IsPMF (posterior prior lik)) {s : Obj → Sign} (hs : σ ∘ s ≠ s) :
    posterior prior lik s ≤ 1 / 2 := by
  have h1 := hpost.add_le_one hs
  rw [posterior_perm σ hp hl s] at h1
  linarith

end Symmetry

end SymbolEmergence
