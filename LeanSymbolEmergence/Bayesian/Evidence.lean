/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Pi
import LeanSymbolEmergence.Bayesian.Provenance

/-!
# Provenance-aware Bayesian inference

Data sets in a world model often go back to the same original observations.  Here an
observation is not only a likelihood function: it has an identity.

## Setting

* `E` is a finite type of *evidence identifiers*.  Each `e : E` names one *primitive
  observation*, with likelihood `lik e : W → K`.
* The primitive observations are assumed conditionally independent given the latent
  variable.  This is an assumption on the model (`obsJoint`), and it is what makes a set
  of identifiers a sufficient description of what an agent knows.
* What an agent knows is a set `s : Finset E` of identifiers, its *provenance*.  Its
  posterior is `evPosterior prior lik s`.
* Fusion of two agents' knowledge is the union of their provenance sets.
* A `Datum` is a piece of data with its derivation: a primitive observation, a bundle of
  two data, or something derived from a datum without looking at the world again
  (a copy, a transformation, a synthetic sample).  Its `support` is the set of primitive
  observations it goes back to; this expression tree is the provenance DAG.

## Main statements

* `posterior_given_subset`: under conditional independence, the posterior given the
  observations with identifiers in `s`, the others being unobserved and summed out, is
  `evPosterior prior lik s`.  So the union-based rule computes the centralized
  posterior given everything the fusing agents have observed.
* `evPosterior_union_self`, `fuseAll_perm`, `fuseAll_eq_of_toFinset`: fusion is
  idempotent and does not depend on the order or on repetitions, hence not on the path
  by which the evidence arrived.
* `evLik_union_mul_inter`, `evPosterior_fusion`: the fused posterior from the two local
  posteriors and the posterior of the shared evidence, for any overlap
  (`post s * post t / post (s ∩ t)`, normalized).  This is the "distributed Bayes rule"
  of the data fusion literature.
* `Datum.naiveLik_eq`, `Datum.support_bundle_self`, `Datum.awareLik_derived`: treating
  data as independent multiplies a primitive likelihood once per occurrence in the
  derivation; the provenance-aware likelihood counts it once.  A derived datum adds
  nothing to its source.
* `evPosterior_synthetic`: a datum generated from known observations with a probability
  that does not depend on the latent variable does not change the posterior given those
  observations.

## What is not claimed

Identifiers do not create independence.  The calculus is exact when the primitive
observations are conditionally independent and derivations are lossless or their sources
are also known.  A lossy summary of unknown sources has a likelihood that no operation
on identifier sets produces, and dependence between primitive observations needs the
joint model (`posterior_general_sequential`).
-/

namespace SymbolEmergence

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {W E O : Type*} [Fintype W] [DecidableEq E]

/-- The likelihood of a set of primitive observations: the product of their
likelihoods. -/
def evLik (lik : E → W → K) (s : Finset E) : W → K := fun w => ∏ e ∈ s, lik e w

/-- The posterior of an agent whose provenance is the set `s`. -/
def evPosterior (prior : W → K) (lik : E → W → K) (s : Finset E) : W → K :=
  posterior prior (evLik lik s)

variable {prior : W → K} {lik : E → W → K}

/-! ### Union-based fusion is the centralized posterior -/

section Generative

variable [Fintype E] [Fintype O] [DecidableEq O]

/-- The generative model: a latent `w` and, independently given `w`, one outcome
`x e : O` for every primitive observation, with probability `ch e w (x e)`. -/
def obsJoint (prior : W → K) (ch : E → W → O → K) (w : W) (x : E → O) : K :=
  prior w * ∏ e, ch e w (x e)

omit [Fintype W] [LinearOrder K] [IsStrictOrderedRing K] in
/-- Summing the unobserved outcomes out leaves the likelihoods of the observed ones. -/
theorem sum_agree_prod {ch : E → W → O → K} (hch : ∀ e w, ∑ o, ch e w o = 1) (s : Finset E)
    (x : E → O) (w : W) :
    ∑ x' ∈ univ.filter (fun x' : E → O => ∀ e ∈ s, x' e = x e), ∏ e, ch e w (x' e) =
      ∏ e ∈ s, ch e w (x e) := by
  have hfilter : (univ.filter fun x' : E → O => ∀ e ∈ s, x' e = x e) =
      Fintype.piFinset fun e => if e ∈ s then {x e} else univ := by
    ext x'
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun h e => ?_, fun h e he => ?_⟩
    · by_cases he : e ∈ s
      · simp [he, h e he]
      · simp [he]
    · have := h e
      simpa [he] using this
  rw [hfilter, ← prod_univ_sum]
  rw [← prod_subset (subset_univ s) fun e _ he => by simp [he, hch]]
  exact prod_congr rfl fun e he => by simp [he]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Union-based fusion is centralized Bayesian updating.**  In the generative model
with conditionally independent primitive observations, the posterior of the latent
variable given the outcomes of the observations in `s` (the others unobserved) is the
posterior for the product of the likelihoods of the observations in `s`. -/
theorem posterior_given_subset {ch : E → W → O → K} (hch : ∀ e w, ∑ o, ch e w o = 1)
    (s : Finset E) (x : E → O) :
    normalize (fun w => ∑ x' ∈ univ.filter (fun x' : E → O => ∀ e ∈ s, x' e = x e),
        obsJoint prior ch w x') =
      evPosterior prior (fun e w => ch e w (x e)) s := by
  unfold evPosterior posterior
  congr 1
  funext w
  simp only [obsJoint, ← mul_sum, sum_agree_prod hch s x w, Pi.mul_apply, evLik]

end Generative

/-! ### Algebra of fusion -/

omit [Fintype W] [LinearOrder K] [IsStrictOrderedRing K] in
/-- The likelihoods of two provenance sets multiply to those of their union and their
intersection: shared evidence appears on both sides once. -/
theorem evLik_union_mul_inter (lik : E → W → K) (s t : Finset E) (w : W) :
    evLik lik (s ∪ t) w * evLik lik (s ∩ t) w = evLik lik s w * evLik lik t w :=
  prod_union_inter

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Fusion is idempotent.**  Fusing knowledge with itself, or with knowledge it already
contains, changes nothing. -/
theorem evPosterior_union_self (prior : W → K) (lik : E → W → K) (s : Finset E) :
    evPosterior prior lik (s ∪ s) = evPosterior prior lik s := by
  rw [union_self]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem evPosterior_union_of_subset (prior : W → K) (lik : E → W → K) {s t : Finset E}
    (h : t ⊆ s) : evPosterior prior lik (s ∪ t) = evPosterior prior lik s := by
  rw [union_eq_left.2 h]

/-- Fuse a list of provenance sets, one after the other. -/
def fuseAll (l : List (Finset E)) : Finset E := l.foldr (· ∪ ·) ∅

lemma mem_fuseAll {l : List (Finset E)} {e : E} : e ∈ fuseAll l ↔ ∃ s ∈ l, e ∈ s := by
  induction l with
  | nil => simp [fuseAll]
  | cons a l ih =>
    simp only [fuseAll, List.foldr_cons, mem_union, List.mem_cons, exists_eq_or_imp]
    exact or_congr Iff.rfl ih

/-- **The result of fusion depends only on which messages arrived**, not on their order
or on how many times each arrived. -/
theorem fuseAll_eq_of_toFinset {l l' : List (Finset E)} (h : l.toFinset = l'.toFinset) :
    fuseAll l = fuseAll l' := by
  ext e
  simp only [mem_fuseAll]
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s, by simpa using (h ▸ List.mem_toFinset.2 hs : s ∈ l'.toFinset), he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨s, by simpa using (h.symm ▸ List.mem_toFinset.2 hs : s ∈ l.toFinset), he⟩

/-- **Fusion does not depend on the order of arrival.** -/
theorem fuseAll_perm {l l' : List (Finset E)} (h : l.Perm l') : fuseAll l = fuseAll l' :=
  fuseAll_eq_of_toFinset (List.toFinset_eq_of_perm _ _ h)

/-- **Fusion from local posteriors, for any overlap.**  The posterior for the union of
two provenance sets is the normalized product of the two local posteriors divided by
the posterior of the shared evidence. -/
theorem evPosterior_fusion (prior : W → K) (lik : E → W → K) (s t : Finset E)
    (hs : evidence prior (evLik lik s) ≠ 0) (ht : evidence prior (evLik lik t) ≠ 0)
    (hi : evidence prior (evLik lik (s ∩ t)) ≠ 0) :
    normalize (fun w => evPosterior prior lik s w * evPosterior prior lik t w /
        evPosterior prior lik (s ∩ t) w) = evPosterior prior lik (s ∪ t) := by
  have h : (fun w => evPosterior prior lik s w * evPosterior prior lik t w /
      evPosterior prior lik (s ∩ t) w) =
      fun w => (evidence prior (evLik lik (s ∩ t)) /
        (evidence prior (evLik lik s) * evidence prior (evLik lik t))) *
          (prior * evLik lik (s ∪ t)) w := by
    funext w
    simp only [evPosterior, posterior_apply, Pi.mul_apply]
    have key := evLik_union_mul_inter lik s t w
    by_cases hp : prior w = 0
    · simp [hp]
    by_cases hl : evLik lik (s ∩ t) w = 0
    · have hu : evLik lik (s ∪ t) w = 0 := by
        obtain ⟨e, he, he0⟩ := prod_eq_zero_iff.1 hl
        exact prod_eq_zero (mem_union_left _ (mem_inter.1 he).1) he0
      have hst : evLik lik s w * evLik lik t w = 0 := by rw [← key, hu, zero_mul]
      rcases mul_eq_zero.1 hst with h0 | h0 <;> simp [h0, hu, hl]
    · have hu : evLik lik (s ∪ t) w = evLik lik s w * evLik lik t w / evLik lik (s ∩ t) w := by
        rw [eq_div_iff hl, key]
      rw [hu]
      field_simp
  rw [h, normalize_const_mul (div_ne_zero hi (mul_ne_zero hs ht))]
  rfl

/-! ### Data with a derivation -/

/-- A piece of data together with how it was obtained. -/
inductive Datum (E : Type*)
  /-- A primitive observation of the world. -/
  | prim : E → Datum E
  /-- Two data put together. -/
  | bundle : Datum E → Datum E → Datum E
  /-- A datum computed from another datum alone: a copy, a transformation, a synthetic
  sample.  No new look at the world is involved. -/
  | derived : Datum E → Datum E

namespace Datum

/-- The primitive observations a datum goes back to. -/
def support : Datum E → Finset E
  | prim e => {e}
  | bundle d₁ d₂ => d₁.support ∪ d₂.support
  | derived d => d.support

/-- How many times a primitive observation occurs in the derivation of a datum. -/
def count (e : E) : Datum E → ℕ
  | prim e' => if e' = e then 1 else 0
  | bundle d₁ d₂ => d₁.count e + d₂.count e
  | derived d => d.count e

/-- The likelihood obtained by treating every part of a datum as independent evidence. -/
def naiveLik (lik : E → W → K) : Datum E → W → K
  | prim e => lik e
  | bundle d₁ d₂ => fun w => d₁.naiveLik lik w * d₂.naiveLik lik w
  | derived d => d.naiveLik lik

/-- The provenance-aware likelihood: the primitive observations in the support, each
once. -/
def awareLik (lik : E → W → K) (d : Datum E) : W → K := evLik lik d.support

omit [Fintype W] [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Naive use counts every occurrence.**  Treating the parts of a datum as independent
raises each primitive likelihood to the number of times it occurs in the derivation. -/
theorem naiveLik_eq [Fintype E] (lik : E → W → K) (d : Datum E) (w : W) :
    d.naiveLik lik w = ∏ e, lik e w ^ d.count e := by
  induction d with
  | prim e => simp [naiveLik, count, pow_ite]
  | bundle d₁ d₂ ih₁ ih₂ => simp [naiveLik, count, ih₁, ih₂, pow_add, prod_mul_distrib]
  | derived d ih => simpa [naiveLik, count] using ih

omit [Fintype W] [LinearOrder K] [IsStrictOrderedRing K] in
lemma count_pos_iff {e : E} {d : Datum E} : 0 < d.count e ↔ e ∈ d.support := by
  induction d with
  | prim e' =>
    simp only [count, support, mem_singleton]
    split_ifs with h
    · simp [h]
    · simp [Ne.symm h]
  | bundle d₁ d₂ ih₁ ih₂ => simp [count, support, ← ih₁, ← ih₂]
  | derived d ih => simpa [count, support] using ih

omit [Fintype W] [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Naive and provenance-aware use agree exactly when nothing is repeated**: if every
primitive observation occurs at most once in the derivation, the two likelihoods are
equal. -/
theorem naiveLik_eq_awareLik [Fintype E] (lik : E → W → K) {d : Datum E}
    (h : ∀ e, d.count e ≤ 1) : d.naiveLik lik = d.awareLik lik := by
  funext w
  rw [naiveLik_eq, awareLik, evLik]
  rw [← prod_subset (subset_univ d.support) fun e _ he => by
    have : d.count e = 0 := by
      by_contra h0
      exact he (count_pos_iff.1 (Nat.pos_of_ne_zero h0))
    rw [this, pow_zero]]
  refine prod_congr rfl fun e he => ?_
  have h1 : d.count e = 1 := le_antisymm (h e) (count_pos_iff.2 he)
  rw [h1, pow_one]

omit [Fintype W] [LinearOrder K] [IsStrictOrderedRing K] in
/-- Bundling a datum with itself adds no provenance. -/
theorem support_bundle_self (d : Datum E) : (bundle d d).support = d.support := by
  simp [support]

omit [Fintype W] [LinearOrder K] [IsStrictOrderedRing K] in
/-- **A derived datum adds nothing to its source.**  The provenance-aware likelihood of
a datum bundled with something derived from it is the likelihood of the datum. -/
theorem awareLik_derived (lik : E → W → K) (d : Datum E) :
    (bundle d (derived d)).awareLik lik = d.awareLik lik := by
  simp [awareLik, support]

omit [Fintype W] [LinearOrder K] [IsStrictOrderedRing K] in
/-- Used naively, a datum bundled with a copy of itself counts twice. -/
theorem naiveLik_bundle_derived (lik : E → W → K) (d : Datum E) (w : W) :
    (bundle d (derived d)).naiveLik lik w = d.naiveLik lik w * d.naiveLik lik w := rfl

end Datum

/-- **Synthetic data from known observations is not evidence about the world.**  If a
datum is generated with probability `g ≠ 0` that depends on the observations in `s` but
not on the latent variable, then the posterior given those observations and the
synthetic datum is the posterior given the observations.  The condition matters twice:
the generation must not look at the world, and the observations it was generated from
must themselves be conditioned on. -/
theorem evPosterior_synthetic (prior : W → K) (lik : E → W → K) (s : Finset E) {g : K}
    (hg : g ≠ 0) :
    normalize (fun w => prior w * evLik lik s w * g) = evPosterior prior lik s :=
  posterior_derived hg

end SymbolEmergence
