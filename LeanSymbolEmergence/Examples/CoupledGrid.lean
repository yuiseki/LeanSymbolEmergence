/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Spatial.Marginal
import LeanSymbolEmergence.Examples.Grid

/-!
# A spatially correlated field observed by several agents

A `2 × 2` grid of binary cells.  Unlike `Examples/Grid.lean`, the cells are *coupled*:
the four edges of the grid carry a factor that gives weight `2` to equal neighbours and
`1` to different ones.  Three agents hold the factors:

* `C` holds the four coupling factors (the "physics" of the field);
* `A` observes the cells `(0,0)` and `(0,1)`, and reads `true` on both;
* `B` observes the cells `(0,1)` and `(1,0)`, and reads `true` and `false`.

Readings are correct with probability `3/4`.  The cell `(0,1)` is observed by both
agents, by independent readings; the cell `(1,1)` is observed by nobody.

Exact posterior probabilities that a cell is `true` (over `ℚ`, checked by the kernel):

| cell | coupled, with observations | coupled, no observations | uncoupled, with observations |
|---|---|---|---|
| `(0,0)` | 1257/1586 | 1/2 | 3/4 |
| `(0,1)` | 1449/1586 | 1/2 | 9/10 |
| `(1,0)` | 617/1586 | 1/2 | 1/4 |
| `(1,1)` | 937/1586 | 1/2 | 1/2 |

The unobserved cell `(1,1)` moves from `1/2` to `937/1586` only because of the coupling
(`unobserved_cell_informed`); without it the cell stays at `1/2`
(`uncoupled_11`, and in general `Spatial.marginal_sum_elim_of_disjoint`).

Local updates: each agent judges a proposed change of one cell using only its own
factors that touch that cell.  A change of `(1,1)` is judged by `C` alone
(`participants_11`), a change of `(0,1)` by all three.  The sweep of these decentralized
single-cell updates has the centralized posterior as its unique stationary distribution
(`decentralized_stationary`, `decentralized_stationary_unique`) and converges to it
(`decentralized_tendsto`).
-/

namespace SymbolEmergence.Examples.CoupledGrid

open SymbolEmergence.Spatial Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The three agents. -/
inductive Agent
  | A | B | C
  deriving DecidableEq

instance : Fintype Agent := ⟨{Agent.A, Agent.B, Agent.C}, fun x => by cases x <;> simp⟩

/-- Factor names: four couplings, two readings of `A`, two readings of `B`. -/
abbrev FactorId := Fin 4 ⊕ (Bool ⊕ Bool)

/-- Equal neighbours are twice as likely as different ones. -/
def coupling (s s' : Bool) : K := if s = s' then 2 else 1

/-- The four edges of the grid, as a cycle. -/
def edge : Fin 4 → Grid × Grid :=
  ![((0, 0), (0, 1)), ((0, 1), (1, 1)), ((1, 1), (1, 0)), ((1, 0), (0, 0))]

/-- The coupling factors: the spatial prior. -/
def prior : Fin 4 → Factor K Grid Bool := fun e => Factor.pair (edge e).1 (edge e).2 coupling

/-- `A` reads `true` on `(0,0)` and on `(0,1)`. -/
def obsA : Bool → Factor K Grid Bool :=
  fun b => Factor.site (if b then (0, 1) else (0, 0)) fun s => noisy s true

/-- `B` reads `true` on `(0,1)` and `false` on `(1,0)`. -/
def obsB : Bool → Factor K Grid Bool :=
  fun b => Factor.site (if b then (1, 0) else (0, 1)) fun s => noisy s (!b)

/-- All observation factors. -/
def obs : Bool ⊕ Bool → Factor K Grid Bool := Sum.elim obsA obsB

/-- The model: couplings and observations. -/
def model : FactorId → Factor K Grid Bool := Sum.elim prior obs

/-- Who holds which factor. -/
def owner : FactorId → Agent :=
  Sum.elim (fun _ => Agent.C) (Sum.elim (fun _ => Agent.A) fun _ => Agent.B)

/-! ### Exact posterior over `ℚ` -/

theorem coupled_00 : cellProb (normalize (weight (model (K := ℚ)))) (0, 0) = 1257 / 1586 := by
  decide +kernel

theorem coupled_01 : cellProb (normalize (weight (model (K := ℚ)))) (0, 1) = 1449 / 1586 := by
  decide +kernel

theorem coupled_10 : cellProb (normalize (weight (model (K := ℚ)))) (1, 0) = 617 / 1586 := by
  decide +kernel

/-- The cell nobody observes has posterior probability `937/1586` of being `true`. -/
theorem coupled_11 : cellProb (normalize (weight (model (K := ℚ)))) (1, 1) = 937 / 1586 := by
  decide +kernel

/-- Before any observation every cell is `true` with probability `1/2`. -/
theorem prior_11 : cellProb (normalize (weight (prior (K := ℚ)))) (1, 1) = 1 / 2 := by
  decide +kernel

/-- Without the couplings, the observations say nothing about the unobserved cell. -/
theorem uncoupled_11 : cellProb (normalize (weight (obs (K := ℚ)))) (1, 1) = 1 / 2 := by
  decide +kernel

/-- **Information reaches an unobserved cell through spatial correlation.**  The
posterior of the cell `(1,1)`, which no agent observes, differs from its prior. -/
theorem unobserved_cell_informed :
    cellProb (normalize (weight (model (K := ℚ)))) (1, 1) ≠
      cellProb (normalize (weight (prior (K := ℚ)))) (1, 1) := by
  rw [coupled_11, prior_11]
  norm_num

/-! ### Graph structure -/

/-- The Markov blanket of the unobserved cell is its two neighbours. -/
theorem markovBlanket_11 :
    markovBlanket (model (K := ℚ)) {(1, 1)} = {(0, 1), (1, 0)} := by
  decide +kernel

/-- A change of the unobserved cell is judged by the holder of the couplings alone. -/
theorem participants_11 : participants (model (K := ℚ)) owner {(1, 1)} = {Agent.C} := by
  decide +kernel

/-- A change of the doubly observed cell is judged by all three agents. -/
theorem participants_01 :
    participants (model (K := ℚ)) owner {(0, 1)} = {Agent.A, Agent.B, Agent.C} := by
  decide +kernel

/-! ### Local and decentralized updates -/

lemma coupling_pos (s s' : Bool) : (0 : K) < coupling s s' := by
  unfold coupling; split_ifs <;> norm_num

lemma model_pos (i : FactorId) (w : Grid → Bool) : (0 : K) < (model i).val w := by
  rcases i with e | b | b
  · exact coupling_pos _ _
  · exact noisy_pos _ _
  · exact noisy_pos _ _

/-- One sweep: the four cells, one at a time. -/
def cells : List (Finset Grid) := [{(0, 0)}, {(0, 1)}, {(1, 0)}, {(1, 1)}]

lemma cells_cover (c : Grid) : ∃ A ∈ cells, c ∈ A := by
  refine ⟨{c}, ?_, mem_singleton_self c⟩
  fin_cases c <;> simp [cells]

/-- The decentralized update of one cell: a uniformly drawn new state of the cell is
judged by every agent from its own factors that touch the cell. -/
def step (A : Finset Grid) : Matrix (Grid → Bool) (Grid → Bool) K :=
  decentralized model owner A univ fun _ => uniformKernel K _

lemma step_mem_rowStochastic (A : Finset Grid) :
    step (K := K) A ∈ rowStochastic K (Grid → Bool) :=
  decentralized_mem_rowStochastic (fun i w => (model_pos i w).le)
    fun _ => uniformKernel_mem_rowStochastic

lemma step_isStationary (A : Finset Grid) :
    IsStationary (normalize (weight (model (K := K)))) (step A) :=
  ((decentralized_symmetric_isReversible (fun i w => (model_pos i w).le)
    fun _ _ _ => rfl).isStationary (step_mem_rowStochastic A)).normalize

lemma step_pos (A : Finset Grid) {w w' : Grid → Bool} (hw : ∀ c, c ∉ A → w c = w' c) :
    0 < step (K := K) A w w' :=
  decentralized_pos model_pos (fun _ => uniformKernel_mem_rowStochastic)
    (fun _ => uniformKernel_pos) hw

lemma isPMF_posterior : IsPMF (normalize (weight (model (K := K)))) :=
  isPMF_normalize (fun w => (weight_pos model_pos w).le) (mass_pos_of_pos (weight_pos model_pos))

/-- **The centralized posterior is stationary for the decentralized sweep.** -/
theorem decentralized_stationary :
    IsStationary (normalize (weight (model (K := K)))) (sweep step cells) :=
  sweep_isStationary fun A _ => step_isStationary A

/-- **It is the only stationary distribution.**  Whatever distribution the sweep of
local decentralized updates leaves invariant is the centralized posterior. -/
theorem decentralized_stationary_unique {π : (Grid → Bool) → K} (hπ : IsPMF π)
    (hstat : IsStationary π (sweep step cells)) : π = normalize (weight model) :=
  sweep_stationary_unique cells_cover (fun A _ => step_mem_rowStochastic A)
    (fun A _ _ _ hw => step_pos A hw) hπ isPMF_posterior hstat decentralized_stationary

/-- **The decentralized sweep converges to the centralized posterior.** -/
theorem decentralized_tendsto {μ : (Grid → Bool) → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist (μ ᵥ* sweep step cells ^ n) (normalize (weight model)))
      atTop (𝓝 0) :=
  tendsto_tvDist_sweep cells_cover (fun A _ => step_mem_rowStochastic A)
    (fun A _ _ _ hw => step_pos A hw) isPMF_posterior hμ fun A _ => step_isStationary A

/-- **The local Gibbs sweep converges to the same posterior.** -/
theorem gibbs_tendsto {μ : (Grid → Bool) → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist (μ ᵥ* sweep (localGibbs model) cells ^ n)
      (normalize (weight model))) atTop (𝓝 0) :=
  tendsto_tvDist_gibbsSweep model_pos cells_cover hμ

end SymbolEmergence.Examples.CoupledGrid
