/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Emergence.Minimal
import LeanSymbolEmergence.NamingGame.FullGame
import LeanSymbolEmergence.Spatial.FactorGraph

/-!
# Learning signs and their meanings together

In `Emergence/Dictionary.lean` each agent's unknown local dictionary is summed out, and
the chain moves only the shared sign system.  Here the dictionaries are part of the
state.  The chain lives on

  `(s, dA, dB)`,  `s : Obj → Sign`,  `dA : Sign → CatA`,  `dB : Sign → CatB`,

and its target is the joint posterior `p(s, dA, dB | oA, oB) ∝ fullWeight`.  The sign
system `s` is *shared*; the dictionary `dA` is private to `A` and `dB` to `B`.  No
update reads the other agent's dictionary or observations.

## The updates

1. `A` resamples its dictionary from `p(dA | s, oA)` (`Game.gibbsA`).
2. `B` resamples its dictionary from `p(dB | s, oB)` (`Game.gibbsB`).
3. The sign system is updated by the naming game, either
   * as a whole (`Game.talkAB`, `Game.talkBA`): the speaker utters a complete sign
     system drawn from its conditional given its own dictionary, or
   * one region of objects at a time (`signSweep`): the speaker proposes signs for the
     objects of a region from its own factors, and the listener accepts with the ratio
     of its own likelihoods of those objects only.

## Main statements

* `dictGame_weight`: the game's target is the joint weight of `Dictionary.lean`.
* `margSign_dictGame`: the marginal of the joint posterior on the sign system is the
  posterior of the marginalized model.
* `dictGame_tendsto`, `dictGame_margSign_tendsto`: with whole-system utterances the
  chain converges to the joint posterior, and the law of the sign system converges to
  the posterior of the marginalized model.
* `weight_signFactors`: for fixed dictionaries the weight of a sign system is a product
  of factors on single objects, times the prior.  This is what makes object-wise
  updates possible: a factor of the *prior* that couples several objects is allowed,
  provided it is given as a factor and held by the speaker.
* `signSweep_isStationary`, `objRound_isStationary`, `objRound_tendsto`,
  `objRound_margSign_tendsto`: the same results for object-wise utterances.
* `Minimal.probDistinct_dictGame_quarter`: in the minimal model with noise `1/4`, the
  joint chain's limit gives the two objects different signs with probability `16/25`,
  the value obtained by marginalization in `Emergence/Minimal.lean`.

## What is not claimed

The dictionaries are resampled exactly from their conditionals, which costs a sum over
all dictionaries of one agent; a dictionary update one sign at a time is a further local
update of the same kind and is not written out.  The symmetry under renaming of signs
(`posterior_le_half_of_perm_ne`) is still there: the chain learns the meaning of signs
only up to that symmetry.
-/

namespace SymbolEmergence

open Finset Matrix Filter Topology MHNG Spatial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section General

variable {Obj Sign CatA CatB : Type*} [Fintype Obj] [DecidableEq Obj] [Fintype Sign]
  [DecidableEq Sign] [Fintype CatA] [DecidableEq CatA] [Fintype CatB] [DecidableEq CatB]

/-- The naming game whose private states are the two local dictionaries. -/
def dictGame (prior : (Obj → Sign) → K) (oA : Observer K Sign CatA) (oB : Observer K Sign CatB)
    (cA : Obj → CatA) (cB : Obj → CatB) : Game K (Obj → Sign) (Sign → CatA) (Sign → CatB) where
  prior := prior
  fA s d := oA.dictPrior d * oA.likGivenDict cA d s
  fB s d := oB.dictPrior d * oB.likGivenDict cB d s

variable {prior : (Obj → Sign) → K} {oA : Observer K Sign CatA} {oB : Observer K Sign CatB}
  {cA : Obj → CatA} {cB : Obj → CatB}

omit [DecidableEq CatA] [DecidableEq CatB] in
/-- The target of the game is the joint weight of sign system and dictionaries. -/
theorem dictGame_weight (x : State (Obj → Sign) (Sign → CatA) (Sign → CatB)) :
    (dictGame prior oA oB cA cB).weight x = fullWeight prior oA oB cA cB x.1 x.2.1 x.2.2 :=
  rfl

omit [DecidableEq CatA] [DecidableEq CatB] in
/-- **The sign marginal of the joint posterior is the posterior of the marginalized
model.**  Sampling the dictionaries and then forgetting them is the same as summing them
out. -/
theorem margSign_dictGame :
    margSign (normalize (dictGame prior oA oB cA cB).weight) =
      posterior prior (oA.lik cA * oB.lik cB) := by
  funext s
  rw [← sum_fullPosterior]
  simp only [margSign, normalize_apply, fullPosterior, dictGame_weight, mass,
    Fintype.sum_prod_type]

section Positive

variable [Nonempty Sign] [Nonempty CatA] [Nonempty CatB]
  (hdA : ∀ d, 0 < oA.dictPrior d) (hcA : ∀ k c, 0 < oA.channel k c)
  (hdB : ∀ d, 0 < oB.dictPrior d) (hcB : ∀ k c, 0 < oB.channel k c)

omit [DecidableEq Obj] [DecidableEq Sign] [DecidableEq CatA] [DecidableEq CatB] [Fintype CatB]
  [Fintype CatA] [Fintype Sign] [Nonempty Sign] [Nonempty CatA] [Nonempty CatB] in
include hdA hcA in
lemma dictGame_fA_pos (s : Obj → Sign) (d : Sign → CatA) :
    0 < (dictGame prior oA oB cA cB).fA s d :=
  mul_pos (hdA d) (prod_pos fun _ _ => hcA _ _)

omit [DecidableEq Obj] [DecidableEq Sign] [DecidableEq CatA] [DecidableEq CatB] [Fintype CatB]
  [Fintype CatA] [Fintype Sign] [Nonempty Sign] [Nonempty CatA] [Nonempty CatB] in
include hdB hcB in
lemma dictGame_fB_pos (s : Obj → Sign) (d : Sign → CatB) :
    0 < (dictGame prior oA oB cA cB).fB s d :=
  mul_pos (hdB d) (prod_pos fun _ _ => hcB _ _)

end Positive

/-- **Joint learning of signs and dictionaries converges** (whole sign systems are
uttered).  With a positive prior, positive dictionary priors and noise channels of full
support, the chain "`A` talks, `B` relearns its dictionary, `B` talks, `A` relearns its
dictionary" converges in total variation to the joint posterior of the sign system and
both dictionaries, from every initial distribution. -/
theorem dictGame_tendsto {prior : (Obj → Sign) → ℝ} {oA : Observer ℝ Sign CatA}
    {oB : Observer ℝ Sign CatB} {cA : Obj → CatA} {cB : Obj → CatB}
    (hp : ∀ s, 0 < prior s) (hdA : ∀ d, 0 < oA.dictPrior d) (hcA : ∀ k c, 0 < oA.channel k c)
    (hdB : ∀ d, 0 < oB.dictPrior d) (hcB : ∀ k c, 0 < oB.channel k c)
    {μ : State (Obj → Sign) (Sign → CatA) (Sign → CatB) → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist (μ ᵥ* (dictGame prior oA oB cA cB).gibbsRound ^ n)
      (normalize (dictGame prior oA oB cA cB).weight)) atTop (𝓝 0) :=
  Game.tendsto_tvDist_gibbsRound (G := dictGame prior oA oB cA cB) hp
    (dictGame_fA_pos hdA hcA) (dictGame_fB_pos hdB hcB) hμ

/-- **The shared sign system converges to the posterior of the marginalized model.** -/
theorem dictGame_margSign_tendsto {prior : (Obj → Sign) → ℝ} {oA : Observer ℝ Sign CatA}
    {oB : Observer ℝ Sign CatB} {cA : Obj → CatA} {cB : Obj → CatB}
    (hp : ∀ s, 0 < prior s) (hdA : ∀ d, 0 < oA.dictPrior d) (hcA : ∀ k c, 0 < oA.channel k c)
    (hdB : ∀ d, 0 < oB.dictPrior d) (hcB : ∀ k c, 0 < oB.channel k c)
    {μ : State (Obj → Sign) (Sign → CatA) (Sign → CatB) → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist (margSign (μ ᵥ* (dictGame prior oA oB cA cB).gibbsRound ^ n))
      (posterior prior (oA.lik cA * oB.lik cB))) atTop (𝓝 0) := by
  rw [← margSign_dictGame]
  exact tendsto_tvDist_margSign (dictGame_tendsto hp hdA hcA hdB hcB hμ)

/-! ### Object-wise utterances -/

section ObjectWise

variable {ιp : Type*} [Fintype ιp]

/-- For fixed dictionaries, the factors of the sign system: the factors `Fp` of the
prior, and for every object one factor of `A` and one factor of `B`. -/
def signFactors (Fp : ιp → Factor K Obj Sign) (oA : Observer K Sign CatA)
    (oB : Observer K Sign CatB) (cA : Obj → CatA) (cB : Obj → CatB) (dA : Sign → CatA)
    (dB : Sign → CatB) : ιp ⊕ (Obj ⊕ Obj) → Factor K Obj Sign :=
  Sum.elim Fp (Sum.elim (fun x => Factor.site x fun σ => oA.channel (dA σ) (cA x))
    fun x => Factor.site x fun σ => oB.channel (dB σ) (cB x))

/-- Ownership when `A` speaks: `A` holds the prior and its own factors, `B` its own.
`false` stands for `A` and `true` for `B`. -/
def ownerAB : ιp ⊕ (Obj ⊕ Obj) → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => false) fun _ => true)

/-- Ownership when `B` speaks: `B` holds the prior and its own factors, `A` its own. -/
def ownerBA : ιp ⊕ (Obj ⊕ Obj) → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun _ => false) fun _ => true)

variable {Fp : ιp → Factor K Obj Sign}

omit [DecidableEq Obj] [DecidableEq Sign] [DecidableEq CatA] [DecidableEq CatB] [Fintype CatB]
  [Fintype CatA] [Fintype Sign] in
/-- **For fixed dictionaries the weight of a sign system factorizes over objects**, up
to the prior. -/
theorem weight_signFactors (dA : Sign → CatA) (dB : Sign → CatB) (s : Obj → Sign) :
    weight (signFactors Fp oA oB cA cB dA dB) s =
      weight Fp s * oA.likGivenDict cA dA s * oB.likGivenDict cB dB s := by
  unfold signFactors
  rw [weight_sum_elim', weight_sum_elim', mul_assoc]
  rfl

/-- The game whose prior on sign systems is given by the factors `Fp`. -/
abbrev factorGame (Fp : ιp → Factor K Obj Sign) (oA : Observer K Sign CatA)
    (oB : Observer K Sign CatB) (cA : Obj → CatA) (cB : Obj → CatB) :
    Game K (Obj → Sign) (Sign → CatA) (Sign → CatB) :=
  dictGame (weight Fp) oA oB cA cB

/-- Update the sign system region by region: for each region of the list `l`, the agent
`p` proposes signs for the objects of the region from its own factors, and the other
agent accepts with the ratio of its own likelihoods of those objects.  The dictionaries
are not changed. -/
def signSweep (Fp : ιp → Factor K Obj Sign) (oA : Observer K Sign CatA)
    (oB : Observer K Sign CatB) (cA : Obj → CatA) (cB : Obj → CatB)
    (owner : ιp ⊕ (Obj ⊕ Obj) → Bool) (p : Bool) (l : List (Finset Obj)) :
    Matrix (State (Obj → Sign) (Sign → CatA) (Sign → CatB))
      (State (Obj → Sign) (Sign → CatA) (Sign → CatB)) K :=
  liftFiber splitW fun c =>
    sweep (fun A => decentralized (signFactors Fp oA oB cA cB c.1 c.2) owner A {p}ᶜ
      fun r => gibbsKernel (agentFiberWeight (signFactors Fp oA oB cA cB c.1 c.2) owner A r p)) l

section Positive

variable [Nonempty Sign] [Nonempty CatA] [Nonempty CatB]
  (hFp : ∀ i s, 0 < (Fp i).val s)
  (hdA : ∀ d, 0 < oA.dictPrior d) (hcA : ∀ k c, 0 < oA.channel k c)
  (hdB : ∀ d, 0 < oB.dictPrior d) (hcB : ∀ k c, 0 < oB.channel k c)
include hFp hcA hcB

omit [Fintype Obj] [DecidableEq Obj] [DecidableEq Sign] [DecidableEq CatA] [DecidableEq CatB]
  [Fintype CatB] [Fintype CatA] [Fintype Sign] [Nonempty Sign] [Nonempty CatA] [Nonempty CatB]
  [Fintype ιp] in
lemma signFactors_pos (dA : Sign → CatA) (dB : Sign → CatB) (i : ιp ⊕ (Obj ⊕ Obj))
    (s : Obj → Sign) : 0 < (signFactors Fp oA oB cA cB dA dB i).val s := by
  rcases i with i | x | x
  · exact hFp i s
  · exact hcA _ _
  · exact hcB _ _

theorem signSweep_mem_rowStochastic (owner : ιp ⊕ (Obj ⊕ Obj) → Bool) (p : Bool)
    (l : List (Finset Obj)) :
    signSweep Fp oA oB cA cB owner p l ∈ rowStochastic K _ :=
  liftFiber_mem_rowStochastic fun c => sweep_mem_rowStochastic fun _ _ =>
    decentralized_proposer_mem_rowStochastic (signFactors_pos hFp hcA hcB c.1 c.2) p

/-- **Object-wise utterances leave the joint posterior of signs and dictionaries
invariant.**  Whoever holds the prior factors proposes; the statement holds for every
assignment of the factors to the two agents and every list of regions. -/
theorem signSweep_isStationary (owner : ιp ⊕ (Obj ⊕ Obj) → Bool) (p : Bool)
    (l : List (Finset Obj)) :
    IsStationary (factorGame Fp oA oB cA cB).weight (signSweep Fp oA oB cA cB owner p l) := by
  refine liftFiber_isStationary fun c => ?_
  have h : IsStationary (weight (signFactors Fp oA oB cA cB c.1 c.2))
      (sweep (fun A => decentralized (signFactors Fp oA oB cA cB c.1 c.2) owner A {p}ᶜ
        fun r => gibbsKernel
          (agentFiberWeight (signFactors Fp oA oB cA cB c.1 c.2) owner A r p)) l) :=
    sweep_isStationary fun _ _ =>
      decentralized_proposer_isStationary (signFactors_pos hFp hcA hcB c.1 c.2) p
  have e : (fun s => (factorGame Fp oA oB cA cB).weight (splitW.symm (s, c))) =
      fun s => oA.dictPrior c.1 * oB.dictPrior c.2 *
        weight (signFactors Fp oA oB cA cB c.1 c.2) s := by
    funext s
    rw [weight_signFactors]
    simp only [Game.weight, dictGame, splitW, Equiv.refl_symm, Equiv.refl_apply]
    ring
  rw [e]
  exact h.const_mul _

/-- The object-wise sweep can turn any sign system into any other, when its regions
cover all objects. -/
theorem signSweep_pos (owner : ιp ⊕ (Obj ⊕ Obj) → Bool) (p : Bool) {l : List (Finset Obj)}
    (hcover : ∀ x, ∃ A ∈ l, x ∈ A) (s s' : Obj → Sign) (a : Sign → CatA) (b : Sign → CatB) :
    0 < signSweep Fp oA oB cA cB owner p l (s, a, b) (s', a, b) := by
  have hF := signFactors_pos (cA := cA) (cB := cB) hFp hcA hcB a b
  rw [signSweep, liftFiber_apply_of_eq (x := (s, a, b)) (y := (s', a, b)) rfl]
  exact sweep_pos
    (fun A _ _ _ => nonneg_of_mem_rowStochastic (decentralized_proposer_mem_rowStochastic hF p))
    (fun A _ _ _ hw => decentralized_proposer_pos hF p hw) s s' fun x hx => by
      obtain ⟨A, hA, hxA⟩ := hcover x
      exact absurd hxA (hx A hA)

/-- One round with object-wise utterances: `A` talks object by object, `B` relearns its
dictionary, `B` talks object by object, `A` relearns its dictionary. -/
def objRound (Fp : ιp → Factor K Obj Sign) (oA : Observer K Sign CatA)
    (oB : Observer K Sign CatB) (cA : Obj → CatA) (cB : Obj → CatB) (l : List (Finset Obj)) :
    Matrix (State (Obj → Sign) (Sign → CatA) (Sign → CatB))
      (State (Obj → Sign) (Sign → CatA) (Sign → CatB)) K :=
  signSweep Fp oA oB cA cB ownerAB false l * (factorGame Fp oA oB cA cB).gibbsB *
    signSweep Fp oA oB cA cB ownerBA true l * (factorGame Fp oA oB cA cB).gibbsA

include hdA hdB

theorem objRound_mem_rowStochastic (l : List (Finset Obj)) :
    objRound Fp oA oB cA cB l ∈ rowStochastic K _ :=
  mul_mem (mul_mem (mul_mem (signSweep_mem_rowStochastic hFp hcA hcB _ _ l)
    (Game.gibbsB_mem_rowStochastic (dictGame_fB_pos hdB hcB)))
    (signSweep_mem_rowStochastic hFp hcA hcB _ _ l))
    (Game.gibbsA_mem_rowStochastic (dictGame_fA_pos hdA hcA))

/-- **The joint posterior of signs and dictionaries is stationary for the object-wise
round.** -/
theorem objRound_isStationary (l : List (Finset Obj)) :
    IsStationary (normalize (factorGame Fp oA oB cA cB).weight) (objRound Fp oA oB cA cB l) :=
  ((((signSweep_isStationary hFp hcA hcB _ _ l).mul
    (Game.updateB_isStationary fun w => gibbsKernel_isStationary
      (fun b => (dictGame_fB_pos hdB hcB w b).le) (mass_pos_of_pos (dictGame_fB_pos hdB hcB w)))).mul
    (signSweep_isStationary hFp hcA hcB _ _ l)).mul
    (Game.updateA_isStationary fun w => gibbsKernel_isStationary
      (fun a => (dictGame_fA_pos hdA hcA w a).le)
      (mass_pos_of_pos (dictGame_fA_pos hdA hcA w)))).normalize

/-- Every transition of the object-wise round has positive probability, when the regions
cover all objects. -/
theorem objRound_pos {l : List (Finset Obj)} (hcover : ∀ x, ∃ A ∈ l, x ∈ A)
    (x y : State (Obj → Sign) (Sign → CatA) (Sign → CatB)) :
    0 < objRound Fp oA oB cA cB l x y := by
  obtain ⟨s, a, b⟩ := x
  obtain ⟨s', a', b'⟩ := y
  have hfA := dictGame_fA_pos (prior := weight Fp) (oB := oB) (cA := cA) (cB := cB) hdA hcA
  have hfB := dictGame_fB_pos (prior := weight Fp) (oA := oA) (cA := cA) (cB := cB) hdB hcB
  have nn := fun {M : Matrix (State (Obj → Sign) (Sign → CatA) (Sign → CatB)) _ K}
    (h : M ∈ rowStochastic K _) (i j : State (Obj → Sign) (Sign → CatA) (Sign → CatB)) =>
      nonneg_of_mem_rowStochastic h (i := i) (j := j)
  have s1 := signSweep_mem_rowStochastic (cA := cA) (cB := cB) hFp hcA hcB ownerAB false l
  have s2 := Game.gibbsB_mem_rowStochastic (G := factorGame Fp oA oB cA cB) hfB
  have s3 := signSweep_mem_rowStochastic (cA := cA) (cB := cB) hFp hcA hcB ownerBA true l
  have s4 := Game.gibbsA_mem_rowStochastic (G := factorGame Fp oA oB cA cB) hfA
  have h1 := signSweep_pos (cA := cA) (cB := cB) hFp hcA hcB ownerAB false hcover s s' a b
  have h2 : 0 < (factorGame Fp oA oB cA cB).gibbsB (s', a, b) (s', a, b') := by
    rw [Game.gibbsB_apply_same]
    exact normalize_pos (fun b => (hfB s' b).le) (hfB s' b')
  have h3 := signSweep_pos (cA := cA) (cB := cB) hFp hcA hcB ownerBA true hcover s' s' a b'
  have h4 : 0 < (factorGame Fp oA oB cA cB).gibbsA (s', a, b') (s', a', b') := by
    rw [Game.gibbsA_apply_same]
    exact normalize_pos (fun a => (hfA s' a).le) (hfA s' a')
  exact Game.mul_apply_pos (nn (mul_mem (mul_mem s1 s2) s3)) (nn s4)
    (Game.mul_apply_pos (nn (mul_mem s1 s2)) (nn s3) (Game.mul_apply_pos (nn s1) (nn s2) h1 h2) h3)
    h4

lemma isPMF_factorGame : IsPMF (normalize (factorGame Fp oA oB cA cB).weight) :=
  have hpos : ∀ x, 0 < (factorGame Fp oA oB cA cB).weight x := fun x =>
    Game.weight_pos (G := factorGame Fp oA oB cA cB) (fun s => prod_pos fun i _ => hFp i s)
      (dictGame_fA_pos hdA hcA) (dictGame_fB_pos hdB hcB) x
  isPMF_normalize (fun x => (hpos x).le) (mass_pos_of_pos hpos)

end Positive

/-- **Joint learning with object-wise utterances converges.**  The prior on sign systems
is a product of positive factors, dictionary priors are positive and noise channels have
full support.  If the regions of the list `l` cover all objects, the chain in which
signs are proposed and judged region by region, and each agent relearns its dictionary
after listening, converges in total variation to the joint posterior of the sign system
and both dictionaries. -/
theorem objRound_tendsto [Nonempty Sign] [Nonempty CatA] [Nonempty CatB]
    {Fp : ιp → Factor ℝ Obj Sign} {oA : Observer ℝ Sign CatA} {oB : Observer ℝ Sign CatB}
    {cA : Obj → CatA} {cB : Obj → CatB} (hFp : ∀ i s, 0 < (Fp i).val s)
    (hdA : ∀ d, 0 < oA.dictPrior d) (hcA : ∀ k c, 0 < oA.channel k c)
    (hdB : ∀ d, 0 < oB.dictPrior d) (hcB : ∀ k c, 0 < oB.channel k c)
    {l : List (Finset Obj)} (hcover : ∀ x, ∃ A ∈ l, x ∈ A)
    {μ : State (Obj → Sign) (Sign → CatA) (Sign → CatB) → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist (μ ᵥ* objRound Fp oA oB cA cB l ^ n)
      (normalize (factorGame Fp oA oB cA cB).weight)) atTop (𝓝 0) :=
  tendsto_tvDist_of_pos (objRound_mem_rowStochastic hFp hdA hcA hdB hcB l)
    (objRound_pos hFp hdA hcA hdB hcB hcover) hμ (isPMF_factorGame hFp hdA hcA hdB hcB)
    (objRound_isStationary hFp hdA hcA hdB hcB l)

/-- **With object-wise utterances the shared sign system converges to the posterior of
the marginalized model.** -/
theorem objRound_margSign_tendsto [Nonempty Sign] [Nonempty CatA] [Nonempty CatB]
    {Fp : ιp → Factor ℝ Obj Sign} {oA : Observer ℝ Sign CatA} {oB : Observer ℝ Sign CatB}
    {cA : Obj → CatA} {cB : Obj → CatB} (hFp : ∀ i s, 0 < (Fp i).val s)
    (hdA : ∀ d, 0 < oA.dictPrior d) (hcA : ∀ k c, 0 < oA.channel k c)
    (hdB : ∀ d, 0 < oB.dictPrior d) (hcB : ∀ k c, 0 < oB.channel k c)
    {l : List (Finset Obj)} (hcover : ∀ x, ∃ A ∈ l, x ∈ A)
    {μ : State (Obj → Sign) (Sign → CatA) (Sign → CatB) → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist (margSign (μ ᵥ* objRound Fp oA oB cA cB l ^ n))
      (posterior (weight Fp) (oA.lik cA * oB.lik cB))) atTop (𝓝 0) := by
  rw [← margSign_dictGame]
  exact tendsto_tvDist_margSign (objRound_tendsto hFp hdA hcA hdB hcB hcover hμ)

end ObjectWise

end General

/-! ### The minimal model, with the dictionaries sampled -/

namespace Minimal

/-- The minimal model as a joint model of the sign system and the two dictionaries. -/
def jointGame (ε : K) : Game K SignSystem (Sign → Cat) (Sign → Cat) :=
  dictGame prior (observer ε) (observer ε) obsA obsB

/-- **`16/25` again.**  In the joint posterior of sign system and dictionaries at noise
`1/4`, the two objects have different signs with probability `16/25`. -/
theorem probDistinct_dictGame_quarter :
    probDistinct (margSign (normalize (jointGame (1 / 4 : K)).weight)) = 16 / 25 := by
  rw [jointGame, margSign_dictGame]
  exact probDistinct_joint_quarter

/-- The uniform prior on sign systems as a product of one factor per object. -/
def priorFactors : Obj → Factor K Obj Sign := fun x => Factor.site x fun _ => 1 / 2

lemma weight_priorFactors : weight (priorFactors (K := K)) = prior := by
  funext s
  simp only [weight, priorFactors, Factor.site_val, Fintype.prod_bool, prior]
  norm_num

/-- One object at a time. -/
def singles : List (Finset Obj) := [{false}, {true}]

lemma singles_cover (x : Obj) : ∃ A ∈ singles, x ∈ A := by
  cases x <;> simp [singles]

/-- **Object-wise joint learning in the minimal model.**  For noise `0 < ε < 1`, the
chain that never utters a whole sign system (one object's sign is proposed and judged
at a time) and in which both agents resample their dictionaries, converges, and the law
of its sign system converges to the posterior of the marginalized model.  At `ε = 1/4`
that posterior distinguishes the two objects with probability `16/25`
(`probDistinct_joint_quarter`). -/
theorem objRound_margSign_tendsto {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    {μ : State SignSystem (Sign → Cat) (Sign → Cat) → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist
      (margSign (μ ᵥ* objRound priorFactors (observer ε) (observer ε) obsA obsB singles ^ n))
      (posterior prior (likA ε * likB ε))) atTop (𝓝 0) := by
  have hc : ∀ k c : Cat, 0 < (observer ε).channel k c := fun k c => by
    simp only [observer, flipChannel]; split_ifs <;> linarith
  have hd : ∀ d, 0 < (observer ε).dictPrior d := fun d => by simp [observer]
  have h := SymbolEmergence.objRound_margSign_tendsto (Fp := priorFactors)
    (cA := obsA) (cB := obsB) (fun _ _ => by simp [priorFactors]) hd hc hd hc singles_cover hμ
  rwa [weight_priorFactors] at h

end Minimal

end SymbolEmergence
