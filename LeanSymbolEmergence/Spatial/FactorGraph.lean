/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Markov.ProposeAccept
import LeanSymbolEmergence.Markov.Convergence

/-!
# Factorized spatial models and local updates

A *world* is a field `w : Cell → S` over a finite set of cells.  Its unnormalized
probability is a product of *local factors*,

  `weight F w = ∏ i, (F i).val w`,

where every factor `F i` comes with a finite *scope* of cells and a proof that its value
does not change when the field is changed outside that scope.  Priors on single cells,
spatial couplings between neighbouring cells, physical constraints and the likelihoods
of observations with a footprint are all factors.  This is a factor graph, or
equivalently a Markov random field written by its potentials; the mathematics of this
file is classical (see `docs/literature-review.md`).

## Main definitions

* `Factor`: a function of the field with a scope and a locality proof.
  `Factor.site`, `Factor.pair`, `Factor.ofFun` build factors.
* `weight F`, `touching F A` (the factors whose scope meets the region `A`),
  `localWeight F A`, `restWeight F A`.
* `neighbourhood F A`, `markovBlanket F A`.
* `regionSplit A`: a field is a field on `A` together with a field off `A`.
* `localKernel A P`: update the region `A` by a kernel that may read the rest.
  `localGibbs`, `localMH`, `decentralized` are instances.
* `sweep P l`: apply the updates of a list of regions in order.

## Main statements

* `weight_eq_rest_mul_local`, `restWeight_congr`: the factors that do not touch `A`
  cannot see a change inside `A`.  `weight_mul_localWeight` is the resulting identity
  for posterior ratios: only the touching factors matter.
* `fiberWeight_congr`: the local conditional of a region depends on the rest of the
  field only through the Markov blanket.
* `localGibbs_apply`: the local Gibbs update, computed from the touching factors alone,
  draws from the exact conditional distribution of the global model.
* `localKernel_isReversible`, `localKernel_isStationary`: an update that is correct for
  the local weight is correct for the global weight.  Instances: `localGibbs_*`,
  `localMH_*`.
* `decentralized_isReversible`: factors are owned by agents; a proposal for the region
  is judged by every agent in `t` with its own touching factors only, and applied if all
  accept.  If the proposal is reversible for the product of the weights of the agents
  *not* in `t`, the global weight is reversible.  `decentralized_symmetric_isReversible`
  (everybody judges a symmetric proposal) and `decentralized_proposer_isReversible`
  (one agent proposes from its own factors, the others judge) are the two main cases.
* `factorizedAccept_participants`: agents that own no touching factor accept with
  probability one, so they need not be asked.
* `agentWeight_congr`: an agent's decision depends only on the field over the scopes of
  its own touching factors.
* `sweep_pos`, `tendsto_tvDist_sweep`: if the regions of a sweep cover all cells and
  each update can reach every configuration of its region, the sweep converges to the
  normalized global weight.  `tendsto_tvDist_gibbsSweep` and
  `tendsto_tvDist_decentralizedSweep` are the instances for positive factors.

"The same stationary distribution" is not "the same kernel": the decentralized update
accepts less often than centralized Metropolis–Hastings (`factorizedAccept_le`).
-/

namespace SymbolEmergence.Spatial

open Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Cell S : Type*}

/-- A local factor of a spatial model: a function of the field together with the finite
set of cells it reads, and the proof that it reads nothing else. -/
structure Factor (K : Type*) (Cell S : Type*) where
  /-- The cells the factor depends on. -/
  scope : Finset Cell
  /-- The value of the factor on a field. -/
  val : (Cell → S) → K
  /-- Fields that agree on the scope give the same value. -/
  congr' : ∀ w w' : Cell → S, (∀ c ∈ scope, w c = w' c) → val w = val w'

namespace Factor

/-- The factor given by a function of the field restricted to `A`. -/
def ofFun (A : Finset Cell) (g : ({c // c ∈ A} → S) → K) : Factor K Cell S where
  scope := A
  val w := g fun c => w c
  congr' w w' h := by
    congr 1
    funext c
    exact h c c.2

/-- A factor on a single cell, such as a prior or a point observation. -/
def site (c : Cell) (g : S → K) : Factor K Cell S where
  scope := {c}
  val w := g (w c)
  congr' w w' h := by rw [h c (mem_singleton_self c)]

/-- A factor on a pair of cells, such as a coupling between neighbours. -/
def pair [DecidableEq Cell] (c d : Cell) (g : S → S → K) : Factor K Cell S where
  scope := {c, d}
  val w := g (w c) (w d)
  congr' w w' h := by
    rw [h c (by simp), h d (by simp)]

@[simp] lemma site_val (c : Cell) (g : S → K) (w : Cell → S) :
    (site c g : Factor K Cell S).val w = g (w c) := rfl

@[simp] lemma pair_val [DecidableEq Cell] (c d : Cell) (g : S → S → K) (w : Cell → S) :
    (pair c d g : Factor K Cell S).val w = g (w c) (w d) := rfl

/-- **Locality.**  Changing the field at a cell outside the scope does not change the
factor. -/
theorem val_update_of_notMem [DecidableEq Cell] (f : Factor K Cell S) (w : Cell → S)
    {c : Cell} (hc : c ∉ f.scope) (s : S) : f.val (Function.update w c s) = f.val w :=
  f.congr' _ _ fun c' hc' => Function.update_of_ne (fun h : c' = c => hc (h ▸ hc')) _ _

end Factor

section Model

variable {ι : Type*} [Fintype ι] [DecidableEq Cell]

/-- The unnormalized probability of a field: the product of all factors. -/
def weight (F : ι → Factor K Cell S) (w : Cell → S) : K := ∏ i, (F i).val w

/-- The factors whose scope meets the region `A`. -/
def touching (F : ι → Factor K Cell S) (A : Finset Cell) : Finset ι :=
  univ.filter fun i => ¬ Disjoint (F i).scope A

/-- The product of the factors that touch `A`. -/
def localWeight (F : ι → Factor K Cell S) (A : Finset Cell) (w : Cell → S) : K :=
  ∏ i ∈ touching F A, (F i).val w

/-- The product of the factors that do not touch `A`. -/
def restWeight (F : ι → Factor K Cell S) (A : Finset Cell) (w : Cell → S) : K :=
  ∏ i ∈ univ.filter (fun i => Disjoint (F i).scope A), (F i).val w

/-- All cells read by a factor that touches `A`. -/
def neighbourhood (F : ι → Factor K Cell S) (A : Finset Cell) : Finset Cell :=
  (touching F A).biUnion fun i => (F i).scope

/-- The Markov blanket of `A`: the cells outside `A` that share a factor with `A`. -/
def markovBlanket (F : ι → Factor K Cell S) (A : Finset Cell) : Finset Cell :=
  neighbourhood F A \ A

variable (F : ι → Factor K Cell S) (A : Finset Cell)

/-- The weight splits into the factors that touch `A` and those that do not. -/
theorem weight_eq_rest_mul_local (w : Cell → S) :
    weight F w = restWeight F A w * localWeight F A w :=
  (prod_filter_mul_prod_filter_not univ (fun i => Disjoint (F i).scope A) _).symm

lemma weight_eq_local_mul_rest (w : Cell → S) :
    weight F w = localWeight F A w * restWeight F A w := by
  rw [weight_eq_rest_mul_local F A, mul_comm]

omit [DecidableEq Cell] in
/-- The weight of two families of factors together is the product of their weights. -/
lemma weight_sum_elim' {κ : Type*} [Fintype κ] (F : ι → Factor K Cell S)
    (G : κ → Factor K Cell S) (w : Cell → S) :
    weight (Sum.elim F G) w = weight F w * weight G w := by
  simp [weight, Fintype.prod_sum_type]

variable {F A}

/-- **Factors that do not touch `A` cannot see a change inside `A`.** -/
theorem restWeight_congr {w w' : Cell → S} (h : ∀ c, c ∉ A → w c = w' c) :
    restWeight F A w = restWeight F A w' :=
  prod_congr rfl fun i hi =>
    (F i).congr' w w' fun c hc => h c (disjoint_left.1 (mem_filter.1 hi).2 hc)

/-- **Only the touching factors enter a posterior ratio.**  For two fields that differ
only inside `A`, the ratio of their weights is the ratio of their local weights; written
without division. -/
theorem weight_mul_localWeight {w w' : Cell → S} (h : ∀ c, c ∉ A → w c = w' c) :
    weight F w' * localWeight F A w = weight F w * localWeight F A w' := by
  rw [weight_eq_rest_mul_local F A w', weight_eq_rest_mul_local F A w, restWeight_congr h]
  ring

/-- The same statement as a ratio, when the weights do not vanish. -/
theorem weight_div_weight {w w' : Cell → S} (h : ∀ c, c ∉ A → w c = w' c)
    (hw : weight F w ≠ 0) : weight F w' / weight F w = localWeight F A w' / localWeight F A w := by
  have hl : localWeight F A w ≠ 0 := by
    intro h0
    apply hw
    rw [weight_eq_rest_mul_local F A w, h0, mul_zero]
  rw [div_eq_div_iff hw hl, mul_comm (localWeight F A w')]
  exact weight_mul_localWeight (F := F) h

/-- The local weight of `A` reads the field only on the neighbourhood of `A`. -/
theorem localWeight_congr {w w' : Cell → S} (h : ∀ c ∈ neighbourhood F A, w c = w' c) :
    localWeight F A w = localWeight F A w' :=
  prod_congr rfl fun i hi =>
    (F i).congr' w w' fun c hc => h c (mem_biUnion.2 ⟨i, hi, hc⟩)

/-! ### Regions and fibers -/

/-- A field is a field on the region `A` together with a field on the rest. -/
def regionSplit (A : Finset Cell) :
    (Cell → S) ≃ ({c // c ∈ A} → S) × ({c // c ∉ A} → S) :=
  Equiv.piEquivPiSubtypeProd (fun c => c ∈ A) fun _ => S

omit [DecidableEq Cell] in
lemma regionSplit_snd_eq_iff [DecidableEq Cell] {w w' : Cell → S} :
    (regionSplit A w).2 = (regionSplit A w').2 ↔ ∀ c, c ∉ A → w c = w' c := by
  constructor
  · intro h c hc
    exact congrFun h ⟨c, hc⟩
  · intro h
    funext c
    exact h c.1 c.2

lemma regionSplit_symm_apply_of_mem (f : {c // c ∈ A} → S) (r : {c // c ∉ A} → S)
    {c : Cell} (hc : c ∈ A) : (regionSplit A).symm (f, r) c = f ⟨c, hc⟩ := by
  simp [regionSplit, Equiv.piEquivPiSubtypeProd, hc]

lemma regionSplit_symm_apply_of_notMem (f : {c // c ∈ A} → S) (r : {c // c ∉ A} → S)
    {c : Cell} (hc : c ∉ A) : (regionSplit A).symm (f, r) c = r ⟨c, hc⟩ := by
  simp [regionSplit, Equiv.piEquivPiSubtypeProd, hc]

/-- Two fields with the same rest agree off the region. -/
lemma regionSplit_symm_agree (f f' : {c // c ∈ A} → S) (r : {c // c ∉ A} → S) (c : Cell)
    (hc : c ∉ A) : (regionSplit A).symm (f, r) c = (regionSplit A).symm (f', r) c := by
  rw [regionSplit_symm_apply_of_notMem f r hc, regionSplit_symm_apply_of_notMem f' r hc]

/-- The local weight of `A` as a function of the field on `A`, the rest being frozen at
`r`.  Its normalization is the local conditional distribution of the region. -/
def fiberWeight (F : ι → Factor K Cell S) (A : Finset Cell) (r : {c // c ∉ A} → S) :
    ({c // c ∈ A} → S) → K :=
  fun f => localWeight F A ((regionSplit A).symm (f, r))

/-- **Markov blanket.**  The local conditional of a region depends on the rest of the
field only through the cells of its Markov blanket. -/
theorem fiberWeight_congr {r r' : {c // c ∉ A} → S}
    (h : ∀ c (hc : c ∉ A), c ∈ markovBlanket F A → r ⟨c, hc⟩ = r' ⟨c, hc⟩) :
    fiberWeight F A r = fiberWeight F A r' := by
  funext f
  refine localWeight_congr fun c hc => ?_
  by_cases hA : c ∈ A
  · rw [regionSplit_symm_apply_of_mem f r hA, regionSplit_symm_apply_of_mem f r' hA]
  · rw [regionSplit_symm_apply_of_notMem f r hA, regionSplit_symm_apply_of_notMem f r' hA]
    exact h c hA (mem_sdiff.2 ⟨hc, hA⟩)

end Model

/-! ### Local update kernels -/

section Kernels

variable {ι : Type*} [Fintype ι] [Fintype Cell] [DecidableEq Cell] [Fintype S] [DecidableEq S]
variable {F : ι → Factor K Cell S} {A : Finset Cell}

/-- Update the region `A` by a kernel `P r` on the fields over `A`, which may depend on
the frozen rest `r` of the field. -/
def localKernel (A : Finset Cell)
    (P : ({c // c ∉ A} → S) → Matrix ({c // c ∈ A} → S) ({c // c ∈ A} → S) K) :
    Matrix (Cell → S) (Cell → S) K :=
  liftFiber (regionSplit A) P

variable {P : ({c // c ∉ A} → S) → Matrix ({c // c ∈ A} → S) ({c // c ∈ A} → S) K}

/-- **A locally reversible update is globally reversible.**  If for every frozen rest
the kernel is reversible for the product of the touching factors, then the update is
reversible for the product of all factors. -/
theorem localKernel_isReversible (h : ∀ r, IsReversible (fiberWeight F A r) (P r)) :
    IsReversible (weight F) (localKernel A P) :=
  liftFiber_isReversible_of_factor (weight_eq_local_mul_rest F A)
    (fun r f f' => restWeight_congr (regionSplit_symm_agree f f' r)) h

/-- **A locally stationary update is globally stationary.** -/
theorem localKernel_isStationary (h : ∀ r, IsStationary (fiberWeight F A r) (P r)) :
    IsStationary (weight F) (localKernel A P) :=
  liftFiber_isStationary_of_factor (weight_eq_local_mul_rest F A)
    (fun r f f' => restWeight_congr (regionSplit_symm_agree f f' r)) h

theorem localKernel_mem_rowStochastic (h : ∀ r, P r ∈ rowStochastic K _) :
    localKernel A P ∈ rowStochastic K (Cell → S) :=
  liftFiber_mem_rowStochastic h

lemma localKernel_nonneg (h : ∀ r f f', 0 ≤ P r f f') (w w' : Cell → S) :
    0 ≤ localKernel A P w w' :=
  liftFiber_nonneg h w w'

/-- A local update does not move the field outside its region. -/
theorem localKernel_apply_of_ne {w w' : Cell → S} {c : Cell} (hc : c ∉ A) (h : w c ≠ w' c) :
    localKernel A P w w' = 0 := by
  have hne : ¬ (regionSplit A w).2 = (regionSplit A w').2 :=
    fun h' => h (regionSplit_snd_eq_iff.1 h' c hc)
  simp only [localKernel, liftFiber_apply, hne, ↓reduceIte]

/-- If the fiber kernels can reach every configuration of the region, the local update
can reach every field that agrees with the current one off the region. -/
theorem localKernel_pos (h : ∀ r f f', 0 < P r f f') {w w' : Cell → S}
    (hw : ∀ c, c ∉ A → w c = w' c) : 0 < localKernel A P w w' := by
  rw [localKernel, liftFiber_apply_of_eq (regionSplit_snd_eq_iff.2 hw)]
  exact h _ _ _

/-! #### Gibbs and Metropolis–Hastings on a region -/

/-- The local Gibbs update: resample the region from the normalized product of the
factors that touch it. -/
def localGibbs (F : ι → Factor K Cell S) (A : Finset Cell) : Matrix (Cell → S) (Cell → S) K :=
  localKernel A fun r => gibbsKernel (fiberWeight F A r)

/-- The local Metropolis–Hastings update with proposal `Q r` on the region; the
acceptance ratio is computed from the touching factors only. -/
def localMH (F : ι → Factor K Cell S) (A : Finset Cell)
    (Q : ({c // c ∉ A} → S) → Matrix ({c // c ∈ A} → S) ({c // c ∈ A} → S) K) :
    Matrix (Cell → S) (Cell → S) K :=
  localKernel A fun r => mhKernel (fiberWeight F A r) (Q r)

/-- **Local Gibbs updates satisfy detailed balance for the global weight.** -/
theorem localGibbs_isReversible (F : ι → Factor K Cell S) (A : Finset Cell) :
    IsReversible (weight F) (localGibbs F A) :=
  localKernel_isReversible fun _ => gibbsKernel_isReversible _

/-- **Local Metropolis–Hastings updates satisfy detailed balance for the global
weight**, for non-negative factors and proposals. -/
theorem localMH_isReversible (hF : ∀ i w, 0 ≤ (F i).val w)
    {Q : ({c // c ∉ A} → S) → Matrix ({c // c ∈ A} → S) ({c // c ∈ A} → S) K}
    (hQ : ∀ r f f', 0 ≤ Q r f f') : IsReversible (weight F) (localMH F A Q) :=
  localKernel_isReversible fun r =>
    mhKernel_isReversible (fun _ => prod_nonneg fun i _ => hF i _) (hQ r)

theorem localMH_mem_rowStochastic (hF : ∀ i w, 0 ≤ (F i).val w)
    {Q : ({c // c ∉ A} → S) → Matrix ({c // c ∈ A} → S) ({c // c ∈ A} → S) K}
    (hQ : ∀ r, Q r ∈ rowStochastic K _) : localMH F A Q ∈ rowStochastic K (Cell → S) :=
  localKernel_mem_rowStochastic fun r =>
    mhKernel_mem_rowStochastic (fun _ => prod_nonneg fun i _ => hF i _) (hQ r)

/-- **Local Metropolis–Hastings updates leave the global weight invariant.** -/
theorem localMH_isStationary (hF : ∀ i w, 0 ≤ (F i).val w)
    {Q : ({c // c ∉ A} → S) → Matrix ({c // c ∈ A} → S) ({c // c ∈ A} → S) K}
    (hQ : ∀ r, Q r ∈ rowStochastic K _) : IsStationary (weight F) (localMH F A Q) :=
  (localMH_isReversible hF fun r _ _ => nonneg_of_mem_rowStochastic (hQ r)).isStationary
    (localMH_mem_rowStochastic hF hQ)

section Positive

variable [Nonempty S] (hF : ∀ i w, 0 < (F i).val w)
include hF

omit [Fintype Cell] [Fintype S] [DecidableEq S] [Nonempty S] in
lemma weight_pos (w : Cell → S) : 0 < weight F w := prod_pos fun i _ => hF i w

omit [Fintype Cell] [Fintype S] [DecidableEq S] [Nonempty S] in
lemma fiberWeight_pos (r : {c // c ∉ A} → S) (f : {c // c ∈ A} → S) :
    0 < fiberWeight F A r f := prod_pos fun i _ => hF i _

theorem localGibbs_mem_rowStochastic : localGibbs F A ∈ rowStochastic K (Cell → S) :=
  localKernel_mem_rowStochastic fun r =>
    gibbsKernel_mem_rowStochastic (fun f => (fiberWeight_pos hF r f).le)
      (mass_pos_of_pos (fiberWeight_pos hF r))

/-- **Local Gibbs updates leave the global weight invariant.** -/
theorem localGibbs_isStationary : IsStationary (weight F) (localGibbs F A) :=
  (localGibbs_isReversible F A).isStationary (localGibbs_mem_rowStochastic hF)

/-- **The local conditional is the global conditional.**  The probability that the
local Gibbs update, which reads only the touching factors, moves to a field `w'` that
agrees with `w` off the region is the conditional probability of `w'` under the global
weight given the field off the region. -/
theorem localGibbs_apply {w w' : Cell → S} (hw : ∀ c, c ∉ A → w c = w' c) :
    localGibbs F A w w' =
      weight F w' / ∑ f, weight F ((regionSplit A).symm (f, (regionSplit A w).2)) := by
  have hsnd := regionSplit_snd_eq_iff.2 hw
  rw [localGibbs, localKernel, liftFiber_apply_of_eq hsnd]
  simp only [gibbsKernel, indepKernel_apply, normalize_apply, mass, fiberWeight]
  have hw' : (regionSplit A).symm ((regionSplit A w').1, (regionSplit A w).2) = w' := by
    rw [hsnd]; simp
  have hR : ∀ f, weight F ((regionSplit A).symm (f, (regionSplit A w).2)) =
      localWeight F A ((regionSplit A).symm (f, (regionSplit A w).2)) * restWeight F A w' := by
    intro f
    rw [weight_eq_local_mul_rest F A]
    congr 1
    refine restWeight_congr fun c hc => ?_
    rw [regionSplit_symm_apply_of_notMem _ _ hc]
    exact hw c hc
  have hrest : restWeight F A w' ≠ 0 := (prod_pos fun i _ => hF i w').ne'
  simp only [hR, ← sum_mul, hw']
  rw [weight_eq_local_mul_rest F A w', mul_div_mul_right _ _ hrest]

theorem localGibbs_pos {w w' : Cell → S} (hw : ∀ c, c ∉ A → w c = w' c) :
    0 < localGibbs F A w w' :=
  localKernel_pos (fun r _ f' => by
    simp only [gibbsKernel, indepKernel_apply]
    exact normalize_pos (fun f => (fiberWeight_pos hF r f).le) (fiberWeight_pos hF r f')) hw

end Positive

/-! #### Decentralized updates: factors owned by agents -/

section Decentralized

variable {Ag : Type*} [DecidableEq Ag]

/-- The product of the factors that touch `A` and are owned by agent `j`: everything
agent `j` needs to know about a change inside `A`. -/
def agentWeight (F : ι → Factor K Cell S) (owner : ι → Ag) (A : Finset Cell) (j : Ag)
    (w : Cell → S) : K :=
  ∏ i ∈ (touching F A).filter (fun i => owner i = j), (F i).val w

/-- The cells agent `j` reads when it judges a change inside `A`. -/
def agentScope (F : ι → Factor K Cell S) (owner : ι → Ag) (A : Finset Cell) (j : Ag) :
    Finset Cell :=
  ((touching F A).filter fun i => owner i = j).biUnion fun i => (F i).scope

/-- The agents that own at least one factor touching `A`. -/
def participants (F : ι → Factor K Cell S) (owner : ι → Ag) (A : Finset Cell) : Finset Ag :=
  (touching F A).image owner

variable {owner : ι → Ag}

omit [Fintype Cell] [Fintype S] [DecidableEq S] in
/-- **Locality of an agent's decision.**  The quantity an agent evaluates depends only
on the field over the scopes of its own factors that touch the region. -/
theorem agentWeight_congr {j : Ag} {w w' : Cell → S}
    (h : ∀ c ∈ agentScope F owner A j, w c = w' c) :
    agentWeight F owner A j w = agentWeight F owner A j w' :=
  prod_congr rfl fun i hi => (F i).congr' w w' fun c hc => h c (mem_biUnion.2 ⟨i, hi, hc⟩)

omit [Fintype Cell] [Fintype S] [DecidableEq S] in
/-- An agent that owns no factor touching `A` has nothing to evaluate. -/
theorem agentWeight_eq_one {j : Ag} (hj : j ∉ participants F owner A) (w : Cell → S) :
    agentWeight F owner A j w = 1 := by
  refine prod_eq_one fun i hi => ?_
  rw [mem_filter] at hi
  exact absurd (mem_image.2 ⟨i, hi.1, hi.2⟩) hj

omit [Fintype Cell] [Fintype S] [DecidableEq S] in
/-- **Every touching factor is evaluated exactly once.**  The agents' local weights
multiply to the local weight of the region. -/
theorem prod_agentWeight [Fintype Ag] (w : Cell → S) :
    ∏ j, agentWeight F owner A j w = localWeight F A w :=
  prod_fiberwise (touching F A) owner fun i => (F i).val w

/-- The local weight agent `j` evaluates, as a function of the field on the region. -/
def agentFiberWeight (F : ι → Factor K Cell S) (owner : ι → Ag) (A : Finset Cell)
    (r : {c // c ∉ A} → S) (j : Ag) : ({c // c ∈ A} → S) → K :=
  fun f => agentWeight F owner A j ((regionSplit A).symm (f, r))

/-- **Agents that own no touching factor need not take part.**  Asking every agent is
the same as asking only the participants. -/
theorem factorizedAccept_participants [Fintype Ag] (r : {c // c ∉ A} → S)
    (f f' : {c // c ∈ A} → S) :
    factorizedAccept (agentFiberWeight F owner A r) univ f f' =
      factorizedAccept (agentFiberWeight F owner A r) (participants F owner A) f f' := by
  unfold factorizedAccept
  refine (prod_subset (subset_univ _) fun j _ hj => ?_).symm
  simp [agentFiberWeight, agentWeight_eq_one hj]

/-- The decentralized update of the region `A`: a new configuration of the region is
proposed by `Q r`, every agent `j ∈ t` accepts with probability
`min 1 (own weight after / own weight before)` computed from its own touching factors,
and the change is applied if all of them accept. -/
def decentralized (F : ι → Factor K Cell S) (owner : ι → Ag) (A : Finset Cell) (t : Finset Ag)
    (Q : ({c // c ∉ A} → S) → Matrix ({c // c ∈ A} → S) ({c // c ∈ A} → S) K) :
    Matrix (Cell → S) (Cell → S) K :=
  localKernel A fun r => proposeAccept (Q r) (factorizedAccept (agentFiberWeight F owner A r) t)

variable [Fintype Ag] {t : Finset Ag}
  {Q : ({c // c ∉ A} → S) → Matrix ({c // c ∈ A} → S) ({c // c ∈ A} → S) K}

/-- **Decentralized local updates satisfy detailed balance for the global weight.**
The agents in `t` judge; the proposal must be reversible for the product of the local
weights of the agents that do not judge.  Then every touching factor enters exactly
once, and the product of all factors of the model is reversible.  Factors and proposals
only need to be non-negative. -/
theorem decentralized_isReversible (hF : ∀ i w, 0 ≤ (F i).val w)
    (hQ : ∀ r, IsReversible (fun f => ∏ j ∈ tᶜ, agentFiberWeight F owner A r j f) (Q r)) :
    IsReversible (weight F) (decentralized F owner A t Q) := by
  refine localKernel_isReversible fun r => ?_
  have h := factorizedMH_isReversible (g := agentFiberWeight F owner A r) (t := t)
    (fun j f => prod_nonneg fun i _ => hF i _) (hQ r)
  have e : fiberWeight F A r = fun f => (∏ j ∈ tᶜ, agentFiberWeight F owner A r j f) *
      ∏ j ∈ t, agentFiberWeight F owner A r j f := by
    funext f
    rw [prod_compl_mul_prod]
    exact (prod_agentWeight _).symm
  rw [e]
  exact h

/-- **Everybody judges a symmetric proposal.**  With a symmetric proposal on the region,
the update in which every agent decides from its own factors is reversible for the
global weight. -/
theorem decentralized_symmetric_isReversible (hF : ∀ i w, 0 ≤ (F i).val w)
    (hQ : ∀ r f f', Q r f f' = Q r f' f) :
    IsReversible (weight F) (decentralized F owner A univ Q) :=
  decentralized_isReversible hF fun r f f' => by simp [hQ r f f']

/-- **One agent proposes from its own factors, the others judge.**  This is the
speaker–listener exchange of the naming game, for one region of a factorized model. -/
theorem decentralized_proposer_isReversible (hF : ∀ i w, 0 ≤ (F i).val w) (p : Ag) :
    IsReversible (weight F)
      (decentralized F owner A {p}ᶜ fun r => gibbsKernel (agentFiberWeight F owner A r p)) :=
  decentralized_isReversible hF fun r => by
    simp only [compl_compl, prod_singleton]
    exact gibbsKernel_isReversible _

theorem decentralized_mem_rowStochastic (hF : ∀ i w, 0 ≤ (F i).val w)
    (hQ : ∀ r, Q r ∈ rowStochastic K _) :
    decentralized F owner A t Q ∈ rowStochastic K (Cell → S) :=
  localKernel_mem_rowStochastic fun r =>
    factorizedMH_mem_rowStochastic (fun _ _ => prod_nonneg fun i _ => hF i _) (hQ r)

/-- **Decentralized local updates leave the global weight invariant.** -/
theorem decentralized_isStationary (hF : ∀ i w, 0 ≤ (F i).val w)
    (hQ : ∀ r, Q r ∈ rowStochastic K _)
    (hrev : ∀ r, IsReversible (fun f => ∏ j ∈ tᶜ, agentFiberWeight F owner A r j f) (Q r)) :
    IsStationary (weight F) (decentralized F owner A t Q) :=
  (decentralized_isReversible hF hrev).isStationary (decentralized_mem_rowStochastic hF hQ)

/-- With positive factors and a proposal that can reach every configuration of the
region, the decentralized update can reach every field that agrees with the current one
off the region. -/
theorem decentralized_pos (hF : ∀ i w, 0 < (F i).val w) (hQ : ∀ r, Q r ∈ rowStochastic K _)
    (hQpos : ∀ r f f', 0 < Q r f f') {w w' : Cell → S} (hw : ∀ c, c ∉ A → w c = w' c) :
    0 < decentralized F owner A t Q w w' := by
  unfold decentralized
  refine localKernel_pos (fun r f f' => ?_) hw
  exact proposeAccept_pos (fun _ _ => nonneg_of_mem_rowStochastic (hQ r))
    (factorizedAccept_le_one fun _ _ => prod_nonneg fun i _ => (hF i _).le) (hQpos r f f')
    (factorizedAccept_pos (fun _ _ => prod_pos fun i _ => hF i _) f f')

section Proposer

variable [Nonempty S] (hF : ∀ i w, 0 < (F i).val w) (p : Ag)
include hF

omit [Fintype Cell] [Fintype S] [DecidableEq S] [Nonempty S] [Fintype Ag] in
lemma agentFiberWeight_pos (r : {c // c ∉ A} → S) (j : Ag) (f : {c // c ∈ A} → S) :
    0 < agentFiberWeight F owner A r j f := prod_pos fun i _ => hF i _

theorem decentralized_proposer_mem_rowStochastic :
    decentralized F owner A {p}ᶜ (fun r => gibbsKernel (agentFiberWeight F owner A r p)) ∈
      rowStochastic K (Cell → S) :=
  decentralized_mem_rowStochastic (fun i w => (hF i w).le) fun r =>
    gibbsKernel_mem_rowStochastic (fun f => (agentFiberWeight_pos hF r p f).le)
      (mass_pos_of_pos (agentFiberWeight_pos hF r p))

/-- **The speaker–listener update of a region leaves the global weight invariant.** -/
theorem decentralized_proposer_isStationary :
    IsStationary (weight F)
      (decentralized F owner A {p}ᶜ fun r => gibbsKernel (agentFiberWeight F owner A r p)) :=
  (decentralized_proposer_isReversible (fun i w => (hF i w).le) p).isStationary
    (decentralized_proposer_mem_rowStochastic hF p)

theorem decentralized_proposer_pos {w w' : Cell → S} (hw : ∀ c, c ∉ A → w c = w' c) :
    0 < decentralized F owner A {p}ᶜ
      (fun r => gibbsKernel (agentFiberWeight F owner A r p)) w w' :=
  decentralized_pos hF (fun r =>
    gibbsKernel_mem_rowStochastic (fun f => (agentFiberWeight_pos hF r p f).le)
      (mass_pos_of_pos (agentFiberWeight_pos hF r p)))
    (fun r _ f' => by
      simp only [gibbsKernel, indepKernel_apply]
      exact normalize_pos (fun f => (agentFiberWeight_pos hF r p f).le)
        (agentFiberWeight_pos hF r p f')) hw

end Proposer

end Decentralized

/-! ### Sweeps and convergence -/

/-- Apply the updates of the regions in the list `l`, in order. -/
def sweep (P : Finset Cell → Matrix (Cell → S) (Cell → S) K) (l : List (Finset Cell)) :
    Matrix (Cell → S) (Cell → S) K :=
  (l.map P).prod

variable {P : Finset Cell → Matrix (Cell → S) (Cell → S) K}

@[simp] lemma sweep_nil : sweep P [] = 1 := rfl

@[simp] lemma sweep_cons (A : Finset Cell) (l : List (Finset Cell)) :
    sweep P (A :: l) = P A * sweep P l := by
  simp [sweep]

theorem sweep_mem_rowStochastic {l : List (Finset Cell)}
    (h : ∀ A ∈ l, P A ∈ rowStochastic K (Cell → S)) :
    sweep P l ∈ rowStochastic K (Cell → S) :=
  Submonoid.list_prod_mem _ fun M hM => by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hM
    exact h A hA

/-- A sweep of updates that each leave `π` invariant leaves `π` invariant. -/
theorem sweep_isStationary {π : (Cell → S) → K} {l : List (Finset Cell)}
    (h : ∀ A ∈ l, IsStationary π (P A)) : IsStationary π (sweep P l) := by
  induction l with
  | nil => exact isStationary_one π
  | cons A l ih =>
    rw [sweep_cons]
    exact (h A List.mem_cons_self).mul (ih fun B hB => h B (List.mem_cons_of_mem _ hB))

/-- **A sweep reaches every field it is allowed to reach.**  If each update can reach
every field that agrees with the current one off its region, then the sweep moves with
positive probability between any two fields that agree on the cells no region of the
sweep contains. -/
theorem sweep_pos {l : List (Finset Cell)} (hnn : ∀ A ∈ l, ∀ w w', 0 ≤ P A w w')
    (hpos : ∀ A ∈ l, ∀ w w', (∀ c, c ∉ A → w c = w' c) → 0 < P A w w') :
    ∀ w w' : Cell → S, (∀ c, (∀ A ∈ l, c ∉ A) → w c = w' c) → 0 < sweep P l w w' := by
  induction l with
  | nil =>
    intro w w' h
    have : w = w' := funext fun c => h c (by simp)
    simp [this]
  | cons A l ih =>
    intro w w' h
    have hnn' : ∀ B ∈ l, ∀ w w', 0 ≤ P B w w' := fun B hB => hnn B (List.mem_cons_of_mem _ hB)
    have ih' := ih hnn' fun B hB => hpos B (List.mem_cons_of_mem _ hB)
    have hsweep : ∀ x y, 0 ≤ sweep P l x y := by
      clear ih ih' h
      induction l with
      | nil => intro x y; simp only [sweep_nil, Matrix.one_apply]; split_ifs <;> simp
      | cons B l ih2 =>
        intro x y
        rw [sweep_cons, Matrix.mul_apply]
        exact sum_nonneg fun z _ => mul_nonneg
          (hnn B (List.mem_cons_of_mem _ List.mem_cons_self) x z)
          (ih2 (fun C hC => hnn C (by
              rcases List.mem_cons.1 hC with rfl | hC
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC)))
            (fun C hC => hpos C (by
              rcases List.mem_cons.1 hC with rfl | hC
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC)))
            (fun C hC => hnn' C (List.mem_cons_of_mem _ hC)) z y)
    let z : Cell → S := fun c => if c ∈ A then w' c else w c
    have h1 : 0 < P A w z := hpos A List.mem_cons_self w z fun c hc => by simp [z, hc]
    have h2 : 0 < sweep P l z w' := ih' z w' fun c hc => by
      by_cases hA : c ∈ A
      · simp [z, hA]
      · simp only [z, hA, ↓reduceIte]
        exact h c fun B hB => by
          rcases List.mem_cons.1 hB with rfl | hB
          · exact hA
          · exact hc B hB
    rw [sweep_cons, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos h1 h2)
      (single_le_sum (f := fun x => P A w x * sweep P l x w')
        (fun x _ => mul_nonneg (hnn A List.mem_cons_self w x) (hsweep x w')) (mem_univ z))

/-- **The stationary distribution of a covering sweep is unique.**  Over any ordered
field: if the regions of the sweep cover all cells and each update can reach every field
that agrees with the current one off its region, two stationary distributions of the
sweep are equal. -/
theorem sweep_stationary_unique {l : List (Finset Cell)} (hcover : ∀ c, ∃ A ∈ l, c ∈ A)
    (hP : ∀ A ∈ l, P A ∈ rowStochastic K (Cell → S))
    (hpos : ∀ A ∈ l, ∀ w w', (∀ c, c ∉ A → w c = w' c) → 0 < P A w w')
    {π π' : (Cell → S) → K} (hπ : IsPMF π) (hπ' : IsPMF π') (hstat : IsStationary π (sweep P l))
    (hstat' : IsStationary π' (sweep P l)) : π = π' :=
  IsStationary.unique_of_pos (sweep_mem_rowStochastic hP)
    (fun w w' => sweep_pos (fun A hA _ _ => nonneg_of_mem_rowStochastic (hP A hA)) hpos w w'
      fun c hc => by
        obtain ⟨A, hA, hcA⟩ := hcover c
        exact absurd hcA (hc A hA))
    hπ hπ' hstat hstat'

/-- **Convergence of a covering sweep of local updates.**  Let every update of the sweep
be a stochastic kernel that leaves the distribution `π` invariant and can reach every
field that agrees with the current one off its region.  If the regions of the sweep
cover all cells, the law of the field after `n` sweeps converges in total variation to
`π`, from every initial distribution. -/
theorem tendsto_tvDist_sweep {P : Finset Cell → Matrix (Cell → S) (Cell → S) ℝ}
    {l : List (Finset Cell)} (hcover : ∀ c, ∃ A ∈ l, c ∈ A)
    (hP : ∀ A ∈ l, P A ∈ rowStochastic ℝ (Cell → S))
    (hpos : ∀ A ∈ l, ∀ w w', (∀ c, c ∉ A → w c = w' c) → 0 < P A w w')
    {π μ : (Cell → S) → ℝ} (hπ : IsPMF π) (hμ : IsPMF μ) (hstat : ∀ A ∈ l, IsStationary π (P A)) :
    Tendsto (fun n => tvDist (μ ᵥ* sweep P l ^ n) π) atTop (𝓝 0) :=
  tendsto_tvDist_of_pos (sweep_mem_rowStochastic hP)
    (fun w w' => sweep_pos (fun A hA _ _ => nonneg_of_mem_rowStochastic (hP A hA)) hpos w w'
      fun c hc => by
        obtain ⟨A, hA, hcA⟩ := hcover c
        exact absurd hcA (hc A hA))
    hμ hπ (sweep_isStationary hstat)

/-- **Local Gibbs sweeps converge to the global posterior.**  For a model with positive
factors, sweeping local Gibbs updates over regions that cover all cells converges to the
normalized product of all factors. -/
theorem tendsto_tvDist_gibbsSweep [Nonempty S] {F : ι → Factor ℝ Cell S}
    (hF : ∀ i w, 0 < (F i).val w) {l : List (Finset Cell)} (hcover : ∀ c, ∃ A ∈ l, c ∈ A)
    {μ : (Cell → S) → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist (μ ᵥ* sweep (localGibbs F) l ^ n) (normalize (weight F)))
      atTop (𝓝 0) :=
  tendsto_tvDist_sweep hcover (fun _ _ => localGibbs_mem_rowStochastic hF)
    (fun _ _ _ _ hw => localGibbs_pos hF hw)
    (isPMF_normalize (fun w => (weight_pos hF w).le) (mass_pos_of_pos (weight_pos hF)))
    hμ fun _ _ => (localGibbs_isStationary hF).normalize

/-- **Decentralized local sweeps converge to the centralized posterior.**  Factors are
positive and owned by agents; each region of the sweep is updated by a symmetric
proposal that can reach every configuration of the region, judged by every agent from
its own factors.  If the regions cover all cells, the field converges in total variation
to the normalized product of all factors, which is the posterior a central observer
holding every factor would compute. -/
theorem tendsto_tvDist_decentralizedSweep [Nonempty S] {Ag : Type*} [Fintype Ag]
    [DecidableEq Ag] {F : ι → Factor ℝ Cell S} (hF : ∀ i w, 0 < (F i).val w) (owner : ι → Ag)
    (Q : (A : Finset Cell) → ({c // c ∉ A} → S) →
      Matrix ({c // c ∈ A} → S) ({c // c ∈ A} → S) ℝ)
    (hQ : ∀ A r, Q A r ∈ rowStochastic ℝ _) (hQsymm : ∀ A r f f', Q A r f f' = Q A r f' f)
    (hQpos : ∀ A r f f', 0 < Q A r f f') {l : List (Finset Cell)}
    (hcover : ∀ c, ∃ A ∈ l, c ∈ A) {μ : (Cell → S) → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist
      (μ ᵥ* sweep (fun A => decentralized F owner A univ (Q A)) l ^ n)
      (normalize (weight F))) atTop (𝓝 0) :=
  have hF0 : ∀ i w, 0 ≤ (F i).val w := fun i w => (hF i w).le
  tendsto_tvDist_sweep hcover (fun A _ => decentralized_mem_rowStochastic hF0 (hQ A))
    (fun A _ _ _ hw => decentralized_pos hF (hQ A) (hQpos A) hw)
    (isPMF_normalize (fun w => (weight_pos hF w).le) (mass_pos_of_pos (weight_pos hF)))
    hμ fun A _ => ((decentralized_symmetric_isReversible hF0 (hQsymm A)).isStationary
      (decentralized_mem_rowStochastic hF0 (hQ A))).normalize

end Kernels

end SymbolEmergence.Spatial
