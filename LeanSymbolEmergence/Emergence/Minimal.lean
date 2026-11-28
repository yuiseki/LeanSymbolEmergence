/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Emergence.Dictionary

/-!
# A minimal model of symbol emergence

The smallest non-trivial instance of `LeanSymbolEmergence.Emergence.Dictionary`.

* Two objects, two candidate signs, two internal categories per agent (all `Bool`).
* A sign system `s : Obj → Sign` has a uniform prior over the four assignments.
* Each agent's local dictionary `d : Sign → Cat` has a uniform prior over the four maps,
  independently of everything else.  No meaning is given to any sign in advance.
* Each agent perceives, for each object, the category `d (s x)` flipped with
  probability `ε` (`ε = 1/4` in the headline example).
* Agent `A` perceives the two objects in different categories (`obsA = id`), and so does
  agent `B` (`obsB = not`).  The two agents' category labels are unrelated: `B`'s data
  are `A`'s with the labels exchanged, and nothing in the model lets the agents compare
  labels.

A sign system *distinguishes* the objects if it gives them different signs.

## Main statements

For flip probability `ε ∈ [0, 1]`, the probability that the sign system distinguishes
the two objects is

* `probDistinct_prior`: `1/2` a priori,
* `probDistinct_single`: `1 / (1 + 4ε(1-ε))` given one agent's data,
* `probDistinct_joint`: `1 / (1 + (4ε(1-ε))²)` given both agents' data,

so that for `ε = 1/4` it is `1/2`, `4/7`, `16/25`
(`probDistinct_single_quarter`, `probDistinct_joint_quarter`), and for every
`0 < ε < 1`, `ε ≠ 1/2`:

* `prior_lt_single`: observation strictly raises it above the prior, and
* `single_lt_joint`: pooling the two agents' data strictly raises it further.

Symmetry and identifiability:

* `prior_perm`, `likA_perm`, `likB_perm`, `jointPosterior_perm`: prior, likelihoods and
  posterior are invariant under every permutation of the signs.
* `jointPosterior_le_half`: every individual sign system has posterior probability at
  most `1/2`: the data never determine which sign names which object.
* `structure_certain_names_undetermined`: at `ε = 0` the posterior is certain that the
  objects have different signs, while each of the two possible namings has probability
  exactly `1/2`.  Acquiring the structure of a shared sign system is not the same as
  determining names.
* `no_gain_at_half`: at `ε = 1/2` perception is pure noise and nothing is learned.

Decentralized inference:

* `mhng_tendsto_jointPosterior`: for `0 < ε < 1`, the Metropolis–Hastings naming game
  between the two agents, exchanging sign systems, converges in total variation to the
  joint posterior from any initial distribution.

## Scope

The candidate signs, the objects and their identity across agents are given.  The model
shows the emergence of a *shared structure* (which objects are told apart by signs)
from two private, differently labelled views; it does not show emergence of a
vocabulary, discovery of objects, or anything about natural language.
-/

namespace SymbolEmergence.Minimal

open Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A sum over functions out of `Bool` is a double sum over the two values. -/
lemma sum_bool_arrow {M β : Type*} [AddCommMonoid M] [Fintype β] [DecidableEq β]
    (f : (Bool → β) → M) : ∑ d, f d = ∑ a, ∑ b, f fun x => cond x b a := by
  refine Eq.trans ?_ (Fintype.sum_prod_type' fun a b => f fun x => cond x b a)
  refine Fintype.sum_equiv (Equiv.boolArrowEquivProd β) _ _ fun d => ?_
  congr 1
  funext x
  cases x <;> rfl

/-- The two objects. -/
abbrev Obj := Bool
/-- The two candidate signs. -/
abbrev Sign := Bool
/-- An agent's two internal categories. -/
abbrev Cat := Bool
/-- A sign system: which sign each object gets. -/
abbrev SignSystem := Obj → Sign

/-- Binary symmetric channel: the category is perceived correctly with probability
`1 - ε`. -/
def flipChannel (ε : K) (k c : Cat) : K := if c = k then 1 - ε else ε

/-- An observer with a uniform prior over its four possible dictionaries and flip
noise `ε`. -/
def observer (ε : K) : Observer K Sign Cat := ⟨fun _ => 1 / 4, flipChannel ε⟩

/-- The uniform prior over the four sign systems. -/
def prior : SignSystem → K := fun _ => 1 / 4

/-- Agent `A` perceives object `x` in category `x`. -/
def obsA : Obj → Cat := id
/-- Agent `B` perceives object `x` in category `!x`: also two different categories, with
the labels the other way round. -/
def obsB : Obj → Cat := not

/-- `A`'s local likelihood of a sign system, with `A`'s dictionary marginalized out. -/
def likA (ε : K) : SignSystem → K := (observer ε).lik obsA
/-- `B`'s local likelihood of a sign system, with `B`'s dictionary marginalized out. -/
def likB (ε : K) : SignSystem → K := (observer ε).lik obsB

/-- The probability, under `p`, that the sign system gives the two objects different
signs. -/
def probDistinct (p : SignSystem → K) : K := ∑ s, if s false = s true then 0 else p s

/-- `A`'s marginal likelihood in closed form. -/
lemma likA_eq (ε : K) (s : SignSystem) :
    likA ε s = if s false = s true then ε * (1 - ε) else 1 / 4 := by
  unfold likA Observer.lik Observer.likGivenDict
  rw [sum_bool_arrow]
  cases hf : s false <;> cases ht : s true <;>
    simp [observer, flipChannel, obsA, hf, ht] <;> ring

/-- `B`'s marginal likelihood in closed form: the same as `A`'s. -/
lemma likB_eq (ε : K) (s : SignSystem) :
    likB ε s = if s false = s true then ε * (1 - ε) else 1 / 4 := by
  unfold likB Observer.lik Observer.likGivenDict
  rw [sum_bool_arrow]
  cases hf : s false <;> cases ht : s true <;>
    simp [observer, flipChannel, obsB, hf, ht] <;> ring

lemma likA_mul_likB_eq (ε : K) (s : SignSystem) :
    (likA ε * likB ε) s = if s false = s true then (ε * (1 - ε)) ^ 2 else 1 / 16 := by
  rw [Pi.mul_apply, likA_eq, likB_eq]
  split_ifs <;> ring

/-- For a likelihood that takes the value `u` on the two sign systems that merge the
objects and `v` on the two that distinguish them, the posterior probability of
distinguishing is `v / (u + v)`. -/
lemma probDistinct_posterior {L : SignSystem → K} {u v : K}
    (hL : ∀ s, L s = if s false = s true then u else v) (huv : u + v ≠ 0) :
    probDistinct (posterior prior L) = v / (u + v) := by
  unfold probDistinct
  simp only [posterior_apply, evidence_eq_sum]
  rw [sum_bool_arrow, sum_bool_arrow]
  simp only [hL, prior, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ite_true,
    ite_false, Bool.true_eq_false, Bool.false_eq_true, zero_add, add_zero]
  have hD : (1 / 4 * u + 1 / 4 * v + (1 / 4 * v + 1 / 4 * u) : K) = (u + v) / 2 := by ring
  rw [hD, eq_div_iff huv]
  field_simp
  ring

/-- **Prior.**  A priori the sign system distinguishes the objects with probability
`1/2`. -/
theorem probDistinct_prior : probDistinct (prior : SignSystem → K) = 1 / 2 := by
  unfold probDistinct
  rw [sum_bool_arrow]
  simp [prior]
  norm_num

section Formulas

variable {ε : K}

lemma quad_nonneg (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : 0 ≤ 4 * ε * (1 - ε) :=
  mul_nonneg (mul_nonneg (by norm_num) h0) (sub_nonneg.2 h1)

/-- **One agent.**  Posterior probability of distinguishing, given `A`'s data alone. -/
theorem probDistinct_single (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    probDistinct (posterior prior (likA ε)) = 1 / (1 + 4 * ε * (1 - ε)) := by
  have h := quad_nonneg h0 h1
  rw [probDistinct_posterior (likA_eq ε) (by linarith)]
  field_simp
  ring

/-- By symmetry `B` alone learns exactly as much as `A` alone. -/
theorem probDistinct_single_B (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    probDistinct (posterior prior (likB ε)) = 1 / (1 + 4 * ε * (1 - ε)) := by
  have h := quad_nonneg h0 h1
  rw [probDistinct_posterior (likB_eq ε) (by linarith)]
  field_simp
  ring

/-- **Two agents.**  Posterior probability of distinguishing, given both agents'
data. -/
theorem probDistinct_joint (ε : K) :
    probDistinct (posterior prior (likA ε * likB ε)) = 1 / (1 + (4 * ε * (1 - ε)) ^ 2) := by
  have h : (0 : K) < (ε * (1 - ε)) ^ 2 + 1 / 16 := by positivity
  have h' : (0 : K) < 1 + (4 * ε * (1 - ε)) ^ 2 := by positivity
  rw [probDistinct_posterior (likA_mul_likB_eq ε) h.ne']
  field_simp
  ring

/-- The headline number for one agent: `4/7` at `ε = 1/4`. -/
theorem probDistinct_single_quarter :
    probDistinct (posterior prior (likA (1 / 4 : K))) = 4 / 7 := by
  rw [probDistinct_single (by norm_num) (by norm_num)]
  norm_num

/-- The headline number for two agents: `16/25` at `ε = 1/4`. -/
theorem probDistinct_joint_quarter :
    probDistinct (posterior prior (likA (1 / 4 : K) * likB (1 / 4))) = 16 / 25 := by
  rw [probDistinct_joint]
  norm_num

/-- The key quantity `4ε(1-ε)` lies strictly between `0` and `1` for informative,
imperfect perception. -/
lemma quad_mem_Ioo (h0 : 0 < ε) (h1 : ε < 1) (hhalf : ε ≠ 1 / 2) :
    0 < 4 * ε * (1 - ε) ∧ 4 * ε * (1 - ε) < 1 := by
  refine ⟨mul_pos (mul_pos (by norm_num) h0) (sub_pos.2 h1), ?_⟩
  have h : 0 < (2 * ε - 1) ^ 2 := by
    have : 2 * ε - 1 ≠ 0 := fun h => hhalf (by linarith)
    positivity
  nlinarith

/-- **Observation raises the probability of a distinguishing sign system** strictly
above the prior. -/
theorem prior_lt_single (h0 : 0 < ε) (h1 : ε < 1) (hhalf : ε ≠ 1 / 2) :
    probDistinct (prior : SignSystem → K) < probDistinct (posterior prior (likA ε)) := by
  obtain ⟨hq0, hq1⟩ := quad_mem_Ioo h0 h1 hhalf
  rw [probDistinct_prior, probDistinct_single h0.le h1.le]
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- **Collective inference beats individual inference**: pooling both agents' data
strictly raises the probability of a distinguishing sign system above what either agent
obtains alone. -/
theorem single_lt_joint (h0 : 0 < ε) (h1 : ε < 1) (hhalf : ε ≠ 1 / 2) :
    probDistinct (posterior prior (likA ε)) <
      probDistinct (posterior prior (likA ε * likB ε)) := by
  obtain ⟨hq0, hq1⟩ := quad_mem_Ioo h0 h1 hhalf
  rw [probDistinct_joint, probDistinct_single h0.le h1.le]
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

/-- The concrete instance: `1/2 < 4/7 < 16/25`. -/
theorem prior_lt_single_lt_joint_quarter :
    probDistinct (prior : SignSystem → K) < probDistinct (posterior prior (likA (1 / 4 : K))) ∧
      probDistinct (posterior prior (likA (1 / 4 : K))) <
        probDistinct (posterior prior (likA (1 / 4 : K) * likB (1 / 4))) :=
  ⟨prior_lt_single (by norm_num) (by norm_num) (by norm_num),
    single_lt_joint (by norm_num) (by norm_num) (by norm_num)⟩

/-- **A limit of the model.**  If perception is pure noise (`ε = 1/2`), the data carry
no information and both posteriors stay at the prior value `1/2`. -/
theorem no_gain_at_half :
    probDistinct (posterior prior (likA (1 / 2 : K))) = 1 / 2 ∧
      probDistinct (posterior prior (likA (1 / 2 : K) * likB (1 / 2))) = 1 / 2 := by
  constructor
  · rw [probDistinct_single (by norm_num) (by norm_num)]; norm_num
  · rw [probDistinct_joint]; norm_num

end Formulas

/-! ### Symmetry under permutations of the signs -/

/-- The prior on sign systems does not prefer any sign. -/
theorem prior_perm (σ : Equiv.Perm Sign) (s : SignSystem) :
    (prior (σ ∘ s) : K) = prior s := rfl

theorem likA_perm (ε : K) (σ : Equiv.Perm Sign) (s : SignSystem) :
    likA ε (σ ∘ s) = likA ε s :=
  Observer.lik_perm σ (fun _ => rfl) obsA s

theorem likB_perm (ε : K) (σ : Equiv.Perm Sign) (s : SignSystem) :
    likB ε (σ ∘ s) = likB ε s :=
  Observer.lik_perm σ (fun _ => rfl) obsB s

/-- **The joint posterior is invariant under every permutation of the signs.** -/
theorem jointPosterior_perm (ε : K) (σ : Equiv.Perm Sign) (s : SignSystem) :
    posterior prior (likA ε * likB ε) (σ ∘ s) = posterior prior (likA ε * likB ε) s :=
  posterior_perm σ (prior_perm σ) (fun s => by
    rw [Pi.mul_apply, Pi.mul_apply, likA_perm, likB_perm]) s

lemma likA_pos {ε : K} (h0 : 0 < ε) (h1 : ε < 1) (s : SignSystem) : 0 < likA ε s := by
  rw [likA_eq]
  split_ifs
  · exact mul_pos h0 (sub_pos.2 h1)
  · norm_num

lemma likB_pos {ε : K} (h0 : 0 < ε) (h1 : ε < 1) (s : SignSystem) : 0 < likB ε s := by
  rw [likB_eq]
  split_ifs
  · exact mul_pos h0 (sub_pos.2 h1)
  · norm_num

lemma prior_pos (s : SignSystem) : (0 : K) < prior s := by
  unfold prior; norm_num

/-- The joint posterior is a probability distribution on sign systems. -/
theorem isPMF_jointPosterior' {ε : K} (h0 : 0 < ε) (h1 : ε < 1) :
    IsPMF (posterior prior (likA ε * likB ε)) :=
  isPMF_jointPosterior prior_pos (likA_pos h0 h1) (likB_pos h0 h1)

/-- **Names are not determined.**  Every single sign system has joint posterior
probability at most `1/2`: exchanging the two signs gives another sign system that the
data support exactly as much. -/
theorem jointPosterior_le_half {ε : K} (h0 : 0 < ε) (h1 : ε < 1) (s : SignSystem) :
    posterior prior (likA ε * likB ε) s ≤ 1 / 2 := by
  refine posterior_le_half_of_perm_ne (Equiv.swap false true) (prior_perm _)
    (fun s => by rw [Pi.mul_apply, Pi.mul_apply, likA_perm, likB_perm])
    (isPMF_jointPosterior' h0 h1) fun h => ?_
  have := congrFun h false
  cases hs : s false <;> simp [hs] at this

/-- **Structure without names.**  With noiseless perception the joint posterior is
certain that the two objects carry different signs, yet each of the two sign systems
that achieve this has probability exactly `1/2`.  What is acquired is the structure of
the sign system, not the identity of the names. -/
theorem structure_certain_names_undetermined :
    probDistinct (posterior prior (likA (0 : K) * likB 0)) = 1 ∧
      posterior prior (likA (0 : K) * likB 0) (fun x => x) = 1 / 2 ∧
      posterior prior (likA (0 : K) * likB 0) (fun x => !x) = 1 / 2 := by
  refine ⟨by rw [probDistinct_joint]; norm_num, ?_, ?_⟩ <;>
  · simp only [posterior_apply, evidence_eq_sum]
    rw [sum_bool_arrow]
    simp [likA_eq, likB_eq, prior]
    norm_num

/-! ### Decentralized inference by the naming game -/

/-- **The naming game reaches the collective posterior.**  For `0 < ε < 1`, let `A`
repeatedly utter a sign system drawn from its own posterior and `B` accept or reject it
using only its own marginal likelihood.  Then the law of `B`'s sign system converges in
total variation to the joint posterior given both agents' data, from any initial
distribution. -/
theorem mhng_tendsto_jointPosterior {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {μ : SignSystem → ℝ}
    (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist
      (μ ᵥ* exchangeKernel (speakerOf prior (likA ε)) (listenerOf (likB ε)) ^ n)
      (posterior prior (likA ε * likB ε))) atTop (𝓝 0) :=
  tendsto_tvDist_exchangeKernel prior_pos (likA_pos h0 h1) (likB_pos h0 h1) hμ

/-- The same with the roles alternating: `A` speaks to `B`, then `B` speaks to `A`. -/
theorem mhng_alternating_tendsto_jointPosterior {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    {μ : SignSystem → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist
      (μ ᵥ* (exchangeKernel (speakerOf prior (likA ε)) (listenerOf (likB ε)) *
        exchangeKernel (speakerOf prior (likB ε)) (listenerOf (likA ε))) ^ n)
      (posterior prior (likA ε * likB ε))) atTop (𝓝 0) :=
  tendsto_tvDist_alternating prior_pos (likA_pos h0 h1) (likB_pos h0 h1) hμ

end SymbolEmergence.Minimal
