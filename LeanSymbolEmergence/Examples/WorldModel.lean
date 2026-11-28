/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Examples.Networks
import LeanSymbolEmergence.Temporal.SpatialDynamics
import LeanSymbolEmergence.Bayesian.Evidence

/-!
# An integrated world model: space, time, three agents, provenance, a cyclic network

One small model on which the results of the library are used together.

* **Space.**  The `2 × 2` binary grid of `Examples/CoupledGrid.lean`, with couplings
  along its four edges.
* **Time.**  Two times.  Between them every cell keeps its state with probability `3/4`.
  A world is a field over space–time, `Bool × Grid → Bool` (`false` is time 0, `true` is
  time 1).
* **Agents.**  `C` holds the couplings and the dynamics.  At time 0, `A` reads `true` on
  `(0,0)` and `(0,1)`, and `B` reads `true` on `(0,1)` and `false` on `(1,0)`.  At time 1,
  `A` reads `false` on `(0,0)`.  The cell `(1,1)` is never observed.
* **Provenance.**  The five readings are primitive observations with identifiers.  `C`
  also relays a copy of `A`'s reading of `(0,1)`; that copy is derived data.
* **Communication.**  The three agents form a triangle, which has a cycle.

What is shown, with the centralized exact posterior as the reference:

1. `isPMF_posterior`: the centralized posterior is a probability distribution.
2. `provenance_fusion_centralized`: fusing the agents' provenance sets, including the
   relayed copy, gives the centralized posterior.
3. `round_isStationary`: every decentralized update of one space–time cell, collected
   over a spanning tree of the triangle, keeps the posterior invariant.
4. `sweep_tendsto`: the sweep of those updates converges to the posterior.
5. `time1_with_reading`, `time1_without_reading`: the new reading at time 1 moves the
   posterior of the cell `(0,0)` at time 1 from `1025/1586` to `1025/2708`.
6. `post1_eq_filter`, `predicted_time2`, `isPMF_predicted`: the time-1 marginal of the
   space–time posterior is the sequential Bayes filter, and the predicted probability
   that `(0,0)` is `true` at time 2 is `2379/5416`.
7. `unobserved_time1`: the cell nobody observes has probability `5839/10832` of being
   `true` at time 1: informed by its neighbours, far from certain.
8. `double_counting_wrong`: using the relayed copy as an independent reading changes the
   posterior of `(0,1)` at time 1 from `7577/10832` to `5546/7577`.

All exact numbers are evaluated over `ℚ` by the kernel.  The model has positive factors
only; hard constraints are treated separately in `Counterexamples/HardConstraints.lean`.
The symbols exchanged here are states of cells whose meaning is fixed; learning the
meaning of signs is `Emergence/JointLearning.lean` and is not part of this model.
-/

namespace SymbolEmergence.Examples.WorldModel

open SymbolEmergence.Spatial SymbolEmergence.Examples.CoupledGrid Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Space–time cells: (time, cell). -/
abbrev ST := Bool × Grid

/-- A cell keeps its state with probability `3/4`. -/
def persist (s s' : Bool) : K := if s = s' then 3 / 4 else 1 / 4

lemma persist_pos (s s' : Bool) : (0 : K) < persist s s' := by
  unfold persist; split_ifs <;> norm_num

/-- A factor of the spatial model, placed in the time slice `t`. -/
def atTime (t : Bool) (f : Factor K Grid Bool) : Factor K ST Bool where
  scope := f.scope.map ⟨fun c => (t, c), fun _ _ h => (Prod.mk.inj h).2⟩
  val w := f.val fun c => w (t, c)
  congr' _ _ h := f.congr' _ _ fun c hc => h (t, c) (mem_map.2 ⟨c, hc, rfl⟩)

/-- The dynamics: one factor per cell, linking its states at the two times. -/
def dyn : Grid → Factor K ST Bool := fun c => Factor.pair (false, c) (true, c) persist

/-- `A`'s reading at time 1: `false` on the cell `(0,0)`. -/
def obs1 : Unit → Factor K ST Bool :=
  fun _ => Factor.site (true, (0, 0)) fun s => noisy s false

/-- Names of the factors: those of the grid at time 0, the dynamics, the reading at
time 1. -/
abbrev FactorId := CoupledGrid.FactorId ⊕ (Grid ⊕ Unit)

/-- The space–time model. -/
def model : FactorId → Factor K ST Bool :=
  Sum.elim (fun i => atTime false (CoupledGrid.model i)) (Sum.elim dyn obs1)

/-- The same without the reading at time 1. -/
def modelBefore : CoupledGrid.FactorId ⊕ Grid → Factor K ST Bool :=
  Sum.elim (fun i => atTime false (CoupledGrid.model i)) dyn

/-- `C` holds the dynamics, `A` its new reading. -/
def owner : FactorId → Agent :=
  Sum.elim CoupledGrid.owner (Sum.elim (fun _ => Agent.C) fun _ => Agent.A)

/-- The space–time field with `w₀` at time 0 and `w₁` at time 1. -/
def joint (w₀ w₁ : Grid → Bool) : ST → Bool := fun p => if p.1 then w₁ p.2 else w₀ p.2

lemma model_pos (i : FactorId) (w : ST → Bool) : (0 : K) < (model i).val w := by
  rcases i with i | c | u
  · exact CoupledGrid.model_pos i _
  · exact persist_pos _ _
  · exact noisy_pos _ _

/-- **1. The centralized posterior is a probability distribution.** -/
theorem isPMF_posterior : IsPMF (normalize (weight (model (K := K)))) :=
  isPMF_normalize (fun w => (weight_pos model_pos w).le) (mass_pos_of_pos (weight_pos model_pos))

/-! ### Space–time and the sequential filter -/

/-- The dynamics as a kernel on fields. -/
def stepKernel : Matrix (Grid → Bool) (Grid → Bool) K := siteKernel fun _ => Matrix.of persist

/-- The time step from time 0 to time 1: the dynamics and `A`'s reading. -/
def step1 : Step K (Grid → Bool) := ⟨stepKernel, fun w => noisy (w (0, 0)) false⟩

/-- The weight of a space–time field is (weight at time 0) × (transition) × (likelihood
of the reading at time 1). -/
theorem weight_joint (w₀ w₁ : Grid → Bool) :
    weight (model (K := K)) (joint w₀ w₁) =
      weight CoupledGrid.model w₀ * stepKernel w₀ w₁ * noisy (w₁ (0, 0)) false := by
  have h1 : weight (fun i => atTime false (CoupledGrid.model (K := K) i)) (joint w₀ w₁) =
      weight CoupledGrid.model w₀ := rfl
  have h2 : weight (dyn (K := K)) (joint w₀ w₁) = stepKernel w₀ w₁ := rfl
  have h3 : weight (obs1 (K := K)) (joint w₀ w₁) = noisy (w₁ (0, 0)) false := by
    simp [weight, obs1, joint]
  unfold model
  rw [weight_sum_elim', weight_sum_elim', ← mul_assoc, h1, h2, h3]

/-- Fields over space–time are pairs of fields over space. -/
def jointEquiv : (Grid → Bool) × (Grid → Bool) ≃ (ST → Bool) where
  toFun p := joint p.1 p.2
  invFun w := (fun c => w (false, c), fun c => w (true, c))
  left_inv _ := rfl
  right_inv w := by
    funext ⟨t, c⟩
    cases t <;> rfl

/-- The marginal at time 1 of the space–time posterior. -/
def post1 : (Grid → Bool) → K := fun w₁ => ∑ w₀, normalize (weight model) (joint w₀ w₁)

lemma persist_mem_rowStochastic : (Matrix.of persist : Matrix Bool Bool K) ∈ rowStochastic K Bool := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun s s' => (persist_pos s s').le, fun s => ?_⟩
  cases s <;> simp [persist] <;> norm_num

lemma stepKernel_mem_rowStochastic :
    (stepKernel : Matrix (Grid → Bool) (Grid → Bool) K) ∈ rowStochastic K (Grid → Bool) :=
  siteKernel_mem_rowStochastic fun _ => persist_mem_rowStochastic

/-- **6a. The space–time posterior agrees with the sequential filter.**  Its marginal at
time 1 is the normalized forward variable: start from the weight at time 0, apply the
dynamics, multiply by the likelihood of the reading at time 1. -/
theorem post1_eq_normalize_fwd :
    (post1 : (Grid → Bool) → K) = normalize (fwd (weight CoupledGrid.model) [step1]) := by
  have hnum : ∀ w₁ : Grid → Bool, ∑ w₀, weight (model (K := K)) (joint w₀ w₁) =
      fwd (weight CoupledGrid.model) [step1] w₁ := by
    intro w₁
    simp only [fwd, step1, weight_joint, sum_mul]
  have hmass : mass (weight (model (K := K))) = mass (fwd (weight CoupledGrid.model) [step1]) := by
    simp only [mass]
    rw [← Equiv.sum_comp jointEquiv, Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun w₁ _ => hnum w₁
  funext w₁
  simp only [post1, normalize_apply, ← sum_div, hmass]
  rw [← hnum w₁]

/-- **6b. It is the Bayes filter started from the posterior at time 0.** -/
theorem post1_eq_filter :
    (post1 : (Grid → Bool) → K) = filterS (normalize (weight CoupledGrid.model)) [step1] := by
  have hW : ∀ w, (0 : K) < weight CoupledGrid.model w := weight_pos CoupledGrid.model_pos
  have hZ : (0 : K) < mass (weight CoupledGrid.model) := mass_pos_of_pos hW
  have hpmf : IsPMF (normalize (weight (CoupledGrid.model (K := K)))) :=
    isPMF_normalize (fun w => (hW w).le) hZ
  have hev : EvidS (normalize (weight (CoupledGrid.model (K := K)))) [step1] := by
    refine ⟨?_, trivial⟩
    have hpred : IsPMF (normalize (weight (CoupledGrid.model (K := K))) ᵥ* step1.trans) :=
      isPMF_vecMul hpmf (stepKernel_mem_rowStochastic (K := K))
    refine ((evidence_pos_iff hpred.1 fun w => (noisy_pos _ _).le).2 ?_).ne'
    obtain ⟨w, hw⟩ : ∃ w, 0 < (normalize (weight (CoupledGrid.model (K := K))) ᵥ* step1.trans) w := by
      by_contra hne
      simp only [not_exists, not_lt] at hne
      have h0 : ∑ w, (normalize (weight (CoupledGrid.model (K := K))) ᵥ* step1.trans) w ≤ 0 :=
        sum_nonpos fun w _ => hne w
      rw [hpred.2] at h0
      exact absurd h0 (by norm_num)
    exact ⟨w, hw, noisy_pos _ _⟩
  rw [filterS_eq_normalize_fwd hpmf.2 hev, post1_eq_normalize_fwd]
  have hc : normalize (weight (CoupledGrid.model (K := K))) =
      fun w => (mass (weight CoupledGrid.model))⁻¹ * weight CoupledGrid.model w := by
    funext w; rw [normalize_apply, div_eq_inv_mul]
  rw [hc, fwd_const_mul, normalize_const_mul (inv_ne_zero hZ.ne')]

/-! ### Provenance -/

/-- Evidence identifiers: `A`'s two readings and `B`'s two readings at time 0, and `A`'s
reading at time 1. -/
abbrev Evidence := (Bool ⊕ Bool) ⊕ Unit

/-- The spatial prior and the dynamics: everything that is not an observation. -/
def priorST : Fin 4 ⊕ Grid → Factor K ST Bool :=
  Sum.elim (fun e => atTime false (CoupledGrid.prior e)) dyn

/-- The likelihoods of the primitive observations. -/
def evid : Evidence → Factor K ST Bool :=
  Sum.elim (fun b => atTime false (CoupledGrid.obs b)) obs1

/-- What `A` has observed. -/
def knowA : Finset Evidence := {Sum.inl (Sum.inl false), Sum.inl (Sum.inl true), Sum.inr ()}

/-- What `B` has observed. -/
def knowB : Finset Evidence := {Sum.inl (Sum.inr false), Sum.inl (Sum.inr true)}

/-- The copy of `A`'s reading of `(0,1)` that `C` relays: derived data. -/
def relayed : Datum Evidence := .derived (.prim (Sum.inl (Sum.inl true)))

/-- The model is its prior part times the likelihoods of all primitive observations. -/
theorem weight_model_eq (w : ST → Bool) :
    weight (model (K := K)) w = weight priorST w * evLik (fun e => (evid e).val) univ w := by
  have h1 : weight (model (K := K)) w =
      weight (fun i => atTime false (CoupledGrid.model (K := K) i)) w *
        (weight dyn w * weight obs1 w) := by
    unfold model
    rw [weight_sum_elim', weight_sum_elim']
  have h2 : weight (fun i => atTime false (CoupledGrid.model (K := K) i)) w =
      weight (fun e => atTime false (CoupledGrid.prior (K := K) e)) w *
        weight (fun b => atTime false (CoupledGrid.obs (K := K) b)) w := by
    rw [← weight_sum_elim']
    congr 1
    funext i
    rcases i with e | b <;> rfl
  have h3 : weight (priorST (K := K)) w =
      weight (fun e => atTime false (CoupledGrid.prior (K := K) e)) w * weight dyn w := by
    unfold priorST
    rw [weight_sum_elim']
  have h4 : evLik (fun e => (evid (K := K) e).val) univ w =
      weight (fun b => atTime false (CoupledGrid.obs (K := K) b)) w * weight obs1 w := by
    rw [← weight_sum_elim']
    rfl
  rw [h1, h2, h3, h4]
  ring

/-- **2. Provenance-aware fusion gives the centralized posterior.**  The agents' sets of
evidence identifiers, together with the provenance of the relayed copy, fuse to the set
of all primitive observations, and the posterior for that set is the centralized
posterior of the space–time model. -/
theorem provenance_fusion_centralized :
    evPosterior (weight priorST) (fun e => (evid (K := K) e).val)
        (fuseAll [knowA, knowB, relayed.support]) =
      normalize (weight model) := by
  have hfuse : fuseAll [knowA, knowB, relayed.support] = (univ : Finset Evidence) := by decide
  rw [hfuse]
  unfold evPosterior posterior
  congr 1
  funext w
  rw [Pi.mul_apply, weight_model_eq]

/-! ### Exact values over `ℚ` -/

/-- The probability, under the normalization of the weight `J`, that the space–time cell
`p` is `true`. -/
def probTrue (J : (ST → Bool) → K) (p : ST) : K := (∑ w, if w p then J w else 0) / ∑ w, J w

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `probTrue` is the probability of the event under the normalized weight. -/
theorem probTrue_eq (J : (ST → Bool) → K) (p : ST) :
    probTrue J p = ∑ w, if w p then normalize J w else 0 := by
  simp only [probTrue, normalize_apply, mass, sum_div]
  exact sum_congr rfl fun w _ => by split_ifs <;> simp

/-- **5a. Before the reading at time 1**, the cell `(0,0)` is `true` at time 1 with
probability `1025/1586`. -/
theorem time1_without_reading :
    probTrue (weight (modelBefore (K := ℚ))) (true, (0, 0)) = 1025 / 1586 := by
  decide +kernel

/-- **5b. After `A` reads `false` there**, the probability is `1025/2708`. -/
theorem time1_with_reading :
    probTrue (weight (model (K := ℚ))) (true, (0, 0)) = 1025 / 2708 := by
  decide +kernel

/-- **7. The cell nobody observes** is `true` at time 1 with probability `5839/10832`:
informed through the couplings and the dynamics, and uncertain. -/
theorem unobserved_time1 :
    probTrue (weight (model (K := ℚ))) (true, (1, 1)) = 5839 / 10832 := by
  decide +kernel

/-- The posterior of the doubly observed cell at time 1. -/
theorem time1_cell01 :
    probTrue (weight (model (K := ℚ))) (true, (0, 1)) = 7577 / 10832 := by
  decide +kernel

/-- The relayed copy used as an independent reading. -/
theorem time1_cell01_naive :
    probTrue (fun w => weight (model (K := ℚ)) w * relayed.naiveLik (fun e => (evid e).val) w)
      (true, (0, 1)) = 5546 / 7577 := by
  decide +kernel

/-- **8. Counting the shared information twice gives a wrong posterior.** -/
theorem double_counting_wrong :
    probTrue (fun w => weight (model (K := ℚ)) w * relayed.naiveLik (fun e => (evid e).val) w)
        (true, (0, 1)) ≠
      probTrue (weight (model (K := ℚ))) (true, (0, 1)) := by
  rw [time1_cell01, time1_cell01_naive]
  norm_num

/-- The prediction step: the dynamics, with no observation. -/
def stepPredict : Step K (Grid → Bool) := ⟨stepKernel, fun _ => 1⟩

/-- The predicted law of the field at time 2. -/
def predicted : (Grid → Bool) → K := predict stepKernel post1

/-- **6c. The prediction is a probability distribution.** -/
theorem isPMF_predicted : IsPMF (predicted : (Grid → Bool) → K) := by
  have hpost : IsPMF (post1 : (Grid → Bool) → K) := by
    refine ⟨fun w₁ => sum_nonneg fun w₀ _ => (isPMF_posterior (K := K)).1 _, ?_⟩
    have := (isPMF_posterior (K := K)).2
    rw [← Equiv.sum_comp jointEquiv, Fintype.sum_prod_type, sum_comm] at this
    exact this
  exact isPMF_predict stepKernel_mem_rowStochastic hpost

/-- The prediction is the normalized forward variable with one more step. -/
theorem predicted_eq :
    (predicted : (Grid → Bool) → K) =
      normalize (fwd (weight CoupledGrid.model) ([step1] ++ [stepPredict])) := by
  rw [predicted, post1_eq_normalize_fwd]
  exact (normalize_fwd_predict stepKernel_mem_rowStochastic _ _).symm

/-- **6d. The predicted probability that the cell `(0,0)` is `true` at time 2.** -/
theorem predicted_time2 :
    cellProb (normalize (fwd (weight (CoupledGrid.model (K := ℚ))) ([step1] ++ [stepPredict])))
      (0, 0) = 2379 / 5416 := by
  decide +kernel

/-! ### Decentralized updates over a network with a cycle -/

/-- A spanning tree of the triangle of agents, rooted at `C`. -/
def star : RTree Agent := .graft (.graft (.leaf Agent.C) (.leaf Agent.A)) (.leaf Agent.B)

theorem star_respects : star.Respects (⊤ : SimpleGraph Agent) := by
  decide

/-- The triangle has a cycle: a proposal flooded by `C` comes back to `C`. -/
theorem triangle_flood_returns : 2 ≤ floodCount (⊤ : SimpleGraph Agent) Agent.C Agent.C :=
  two_le_floodCount_self (k := Agent.A) (by decide)

lemma star_covers (j : Agent) : j ∈ star.nodes := by
  cases j <;> simp [star, RTree.nodes]

/-- One round: a uniformly drawn new configuration of the region `A` is sent along the
tree, every agent judges it from its own factors, and the decisions are collected. -/
def round (A : Finset ST) : Matrix (ST → Bool) (ST → Bool) K :=
  networkUpdate model owner A star fun _ => uniformKernel K _

theorem round_eq (A : Finset ST) :
    round (K := K) A = decentralized model owner A univ fun _ => uniformKernel K _ :=
  networkUpdate_eq_decentralized (fun j _ => star_covers j) _

lemma round_mem_rowStochastic (A : Finset ST) :
    round (K := K) A ∈ rowStochastic K (ST → Bool) := by
  rw [round_eq]
  exact decentralized_mem_rowStochastic (fun i w => (model_pos i w).le)
    fun _ => uniformKernel_mem_rowStochastic

/-- **3. Every round keeps the centralized posterior invariant.** -/
theorem round_isStationary (A : Finset ST) :
    IsStationary (normalize (weight (model (K := K)))) (round A) := by
  rw [round_eq]
  exact ((decentralized_symmetric_isReversible (fun i w => (model_pos i w).le)
    fun _ _ _ => rfl).isStationary (by rw [← round_eq]; exact round_mem_rowStochastic A)).normalize

lemma round_pos (A : Finset ST) {w w' : ST → Bool} (hw : ∀ c, c ∉ A → w c = w' c) :
    0 < round (K := K) A w w' := by
  rw [round_eq]
  exact decentralized_pos model_pos (fun _ => uniformKernel_mem_rowStochastic)
    (fun _ => uniformKernel_pos) hw

/-- One space–time cell at a time, all eight of them. -/
noncomputable def cellsST : List (Finset ST) := (univ : Finset ST).toList.map fun p => {p}

lemma cellsST_cover (c : ST) : ∃ A ∈ cellsST, c ∈ A :=
  ⟨{c}, List.mem_map.2 ⟨c, by simp, rfl⟩, mem_singleton_self c⟩

/-- **4. The decentralized sweep converges to the centralized posterior** of the whole
space–time field, from every initial distribution. -/
theorem sweep_tendsto {μ : (ST → Bool) → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist (μ ᵥ* sweep round cellsST ^ n) (normalize (weight model)))
      atTop (𝓝 0) :=
  tendsto_tvDist_sweep cellsST_cover (fun A _ => round_mem_rowStochastic A)
    (fun A _ _ _ hw => round_pos A hw) isPMF_posterior hμ fun A _ => round_isStationary A

end SymbolEmergence.Examples.WorldModel
