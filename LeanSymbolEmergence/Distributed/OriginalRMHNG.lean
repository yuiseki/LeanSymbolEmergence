/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Distributed.Recursive

/-!
# Faithful formalization of the original Recursive MHNG (Inukai et al., 2023)

This module formalizes Algorithms 1–3 of Inukai, Taniguchi, Taniguchi, and Hagiwara (2023),
*Recursive Metropolis–Hastings naming game: symbol emergence in a multi-agent system based
on probabilistic generative models* (arXiv:2305.19761v1), directly on the product state
space `Fin N → W` where each agent `i : Fin N` holds its own sign `s i : W`.

No simplifying assumptions are made on the original algorithm:
* **Algorithm 1 (`mhReceiveProb`)**: a listener updates only its own coordinate with
  probability `min 1 (lik w_prop / lik w)` and otherwise keeps its current sign.
* **Algorithm 2 (`rmhOrig2Step`)**: agent `0` (`A¹`) samples a fresh proposal
  `w★ ~ P(w | x¹)` without updating `A¹.w`, and agent `1` (`A²`) runs Algorithm 1.
* **Algorithm 3 (`rmhOrig2Kernel`, `rmhOrig3Step`, `rmhOrig3Kernel`)**:
  - internal states of all agents are **retained** across outer iterations;
  - at the end of `T` iterations, `j ← rand({1 : N})` is drawn uniformly and `Aʲ.w` is
    returned (`uniformReturn`).

## Findings for the original Algorithm 3

### `N = 2`
* `rmhOrig2Step_mem_rowStochastic`, `rmhOrig2Kernel_mem_rowStochastic`: the transition
  kernel on `Fin 2 → W` is row-stochastic.
* `rmhOrig2_isStationary_prod`: for *every* PMF `ν` on `W`, `ν ⊗ π₀₁` is stationary
  (non-unique stationary distributions whenever `|W| ≥ 2`).
* `rmhOrig2_marginal0_eq`: agent `0`'s marginal is permanently frozen at its initial law
  `marginal 0 μ` for every `T`.
* `rmhOrig2_marginal1_eq`, `rmhOrig2_marginal1_tendsto`: agent `1`'s marginal evolves by
  `K₀→₁ ^ T` and converges to `π₀₁` as `T → ∞`.
* `rmhOrig2_returnLaw_eq`, `rmhOrig2_returnLaw_tendsto`: because lines 10–11 return `A¹.w`
  or `A².w` uniformly, the returned sign distribution converges as `T → ∞` to
  `(marginal 0 μ + π₀₁) / 2`, **not** to `π₀₁` (unless `marginal 0 μ = π₀₁`).

### `N = 3` (with retained internal state)
* `rmhOrig3Step_mem_rowStochastic`, `rmhOrig3Kernel_mem_rowStochastic`: row-stochastic on
  `Fin 3 → W`.
* `rmhOrig3_marginal0_eq`: agent `0` remains permanently frozen at `marginal 0 μ`.
* `rmhOrig3_marginal1_eq`: agent `1` evolves by `K₀→₁ ^ (T * T)`, converging to the
  *2-agent* posterior `π₀₁`, not `π₀₁₂`.
* `rmhOrig3_marginal2_tendsto_corrupted`, `rmhOrig3_returnLaw_tendsto_corrupted`: when
  agent `0` starts at a fixed sign `w₀`, the inner call feeds agent `2` the corrupted
  proposal `(δ_{w₀} + π₀₁) / 2` in the `T → ∞` limit, so *even agent `2` alone* converges
  to `normalize (((δ_{w₀} + π₀₁) / 2) * lik 2)` rather than `π₀₁₂`.

## Minimal fix (`rmhFix2`, `rmhFix3`)

Replacing **only** lines 10–11 of Algorithm 3 (`j ← rand({1 : n + 1}); return Aʲ.w`) with
the deterministic listener return `return A^{n+1}.w` — while still keeping the product
state space `Fin N → W` and **retaining internal states** between outer iterations —
repairs Theorem 1:
* `rmhFix2_returnLaw_tendsto`: for `N = 2`, the returned sign converges to `π₀₁` as `T → ∞`.
* `rmhFix3_error_le`, `rmhFix3_returnLaw_tendsto`: for `N = 3` on the retained-state
  product space `Fin 3 → W`, there exist `δ₁, δ₂ ∈ (0, 1]` such that
    `tvDist (rmhFix3ReturnLaw … μ T) (levelTarget … 2) ≤ (1 - δ₂) ^ T + (1 - δ₁) ^ T / δ₂`,
  hence the returned sign converges in total variation to `π₀₁₂` as `T → ∞` from any
  initial distribution `μ`.
-/

namespace SymbolEmergence

open Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ### Marginals and uniform return selection on `Fin N → W` -/

/-- Marginal distribution of agent `j`'s sign from a joint distribution `μ` on `Fin N → W`. -/
def agentMarginal {N : ℕ} (j : Fin N) (μ : (Fin N → W) → K) : W → K :=
  fun w => ∑ s : Fin N → W, if s j = w then μ s else 0

lemma agentMarginal_nonneg {N : ℕ} (j : Fin N) {μ : (Fin N → W) → K}
    (hμ : ∀ s, 0 ≤ μ s) (w : W) : 0 ≤ agentMarginal j μ w :=
  sum_nonneg fun s _ => by split_ifs; exacts [hμ s, le_rfl]

lemma sum_agentMarginal {N : ℕ} (j : Fin N) (μ : (Fin N → W) → K) :
    ∑ w : W, agentMarginal j μ w = ∑ s : Fin N → W, μ s := by
  simp only [agentMarginal]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  simp

lemma agentMarginal_isPMF {N : ℕ} (j : Fin N) {μ : (Fin N → W) → K} (hμ : IsPMF μ) :
    IsPMF (agentMarginal j μ) :=
  ⟨agentMarginal_nonneg j hμ.1, by rw [sum_agentMarginal, hμ.2]⟩

/-- Marginalization is a contraction in total variation distance. -/
theorem tvDist_agentMarginal_le {N : ℕ} (j : Fin N) (μ ν : (Fin N → W) → K) :
    tvDist (agentMarginal j μ) (agentMarginal j ν) ≤ tvDist μ ν := by
  unfold tvDist
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  calc ∑ w : W, |agentMarginal j μ w - agentMarginal j ν w|
      = ∑ w : W, |∑ s : Fin N → W, if s j = w then μ s - ν s else 0| := by
        refine sum_congr rfl fun w _ => ?_
        simp only [agentMarginal, ← sum_sub_distrib]
        congr 1; refine sum_congr rfl fun s _ => by split_ifs <;> ring
    _ ≤ ∑ w : W, ∑ s : Fin N → W, |if s j = w then μ s - ν s else 0| :=
        sum_le_sum fun w _ => abs_sum_le_sum_abs _ _
    _ = ∑ s : Fin N → W, ∑ w : W, if s j = w then |μ s - ν s| else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun s _ => sum_congr rfl fun w _ => by
          split_ifs <;> simp
    _ = ∑ s : Fin N → W, |μ s - ν s| := by
        refine sum_congr rfl fun s _ => by simp

/-- Distribution of `j ← rand({1 : N}); return Aʲ.w` (lines 10–11 of Algorithm 3). -/
def uniformReturn {N : ℕ} (μ : (Fin N → W) → K) : W → K :=
  fun w => (∑ j : Fin N, agentMarginal j μ w) / (N : K)

lemma uniformReturn_isPMF {N : ℕ} (hN : 0 < N) {μ : (Fin N → W) → K} (hμ : IsPMF μ) :
    IsPMF (uniformReturn μ) := by
  have hNpos : (0 : K) < (N : K) := Nat.cast_pos.2 hN
  refine ⟨fun w => div_nonneg (sum_nonneg fun j _ => agentMarginal_nonneg j hμ.1 w) hNpos.le, ?_⟩
  simp only [uniformReturn, ← sum_div]
  rw [sum_comm]
  have hsum : ∑ j : Fin N, ∑ w : W, agentMarginal j μ w = (N : K) := by
    simp only [sum_agentMarginal, hμ.2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  rw [hsum, div_self hNpos.ne']

/-- Point-mass distribution at `w₀` (defined via `if` for kernel reduction over `ℚ`). -/
def pointMass (w₀ : W) : W → K :=
  fun w => if w = w₀ then 1 else 0

lemma pointMass_isPMF (w₀ : W) : IsPMF (pointMass (K := K) w₀) :=
  ⟨fun w => by unfold pointMass; split_ifs <;> norm_num, by simp [pointMass]⟩

/-! ### Algorithm 1: MH-receiving -/

/-- Exact transition probability of Algorithm 1 (`MH-RECEIVING`): given current sign `w`
and proposed sign `w_prop`, probability that the listener's new sign is `w'`. -/
def mhReceiveProb (lik : W → K) (w w_prop w' : W) : K :=
  min 1 (lik w_prop / lik w) * (if w' = w_prop then 1 else 0) +
    (1 - min 1 (lik w_prop / lik w)) * (if w' = w then 1 else 0)

lemma mhReceiveProb_nonneg {lik : W → K} (hl : ∀ w, 0 < lik w) (w w_prop w' : W) :
    0 ≤ mhReceiveProb lik w w_prop w' := by
  unfold mhReceiveProb
  have ha0 : 0 ≤ min 1 (lik w_prop / lik w) :=
    le_min zero_le_one (div_pos (hl w_prop) (hl w)).le
  have ha1 : min 1 (lik w_prop / lik w) ≤ 1 := min_le_left _ _
  refine add_nonneg (mul_nonneg ha0 ?_) (mul_nonneg (sub_nonneg.2 ha1) ?_) <;>
    · split_ifs <;> norm_num

lemma sum_mhReceiveProb (lik : W → K) (w w_prop : W) :
    ∑ w' : W, mhReceiveProb lik w w_prop w' = 1 := by
  simp only [mhReceiveProb, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ↓reduceIte]
  ring

/-- Averaging Algorithm 1 over a proposal distribution `q` yields the exact propose–accept
kernel with `listenerOf lik`. -/
lemma sum_mul_mhReceiveProb_eq_proposeAccept (q lik : W → K) (w w' : W) :
    ∑ w_prop : W, q w_prop * mhReceiveProb lik w w_prop w' =
      proposeAccept (indepKernel q) (listenerOf lik).accept w w' := by
  simp only [mhReceiveProb, proposeAccept_apply, indepKernel_apply, listenerOf, mul_add,
    sum_add_distrib]
  congr 1
  · calc ∑ w_prop : W, q w_prop * (min 1 (lik w_prop / lik w) * if w' = w_prop then 1 else 0)
        = ∑ w_prop : W, if w' = w_prop then q w_prop * min 1 (lik w_prop / lik w) else 0 := by
          refine sum_congr rfl fun w_prop _ => by split_ifs <;> ring
      _ = q w' * min 1 (lik w' / lik w) := by simp
  · by_cases hww' : w = w'
    · subst hww'
      simp only [↓reduceIte, mul_one]
    · have hne : w' ≠ w := Ne.symm hww'
      simp only [hww', hne, ↓reduceIte, mul_zero, sum_const_zero]

/-! ### Helper for splitting `Fin (n + 1) → W` into prefix and last coordinate -/

/-- Equivalence between `Fin 2 → W` and `W × W`. -/
def fin2Equiv : (Fin 2 → W) ≃ W × W where
  toFun s := (s 0, s 1)
  invFun p i := Fin.cases p.1 (fun _ => p.2) i
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv p := by rfl

/-- Equivalence between `Fin 3 → W` and `(Fin 2 → W) × W`. -/
def fin3Equiv : (Fin 3 → W) ≃ (Fin 2 → W) × W where
  toFun s := (fun i => s i.castSucc, s 2)
  invFun p i := Fin.lastCases p.2 p.1 i
  left_inv s := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    ext i
    · fin_cases i <;> rfl
    · rfl

@[simp] lemma fin2Equiv_symm_zero (w₀ w₁ : W) : fin2Equiv.symm (w₀, w₁) 0 = w₀ := rfl
@[simp] lemma fin2Equiv_symm_one (w₀ w₁ : W) : fin2Equiv.symm (w₀, w₁) 1 = w₁ := rfl
@[simp] lemma fin3Equiv_symm_castSucc (p : Fin 2 → W) (w₂ : W) (i : Fin 2) :
    fin3Equiv.symm (p, w₂) i.castSucc = p i := by
  fin_cases i <;> rfl
lemma fin3Equiv_symm_fun_castSucc (p : Fin 2 → W) (w₂ : W) :
    (fun i : Fin 2 => fin3Equiv.symm (p, w₂) i.castSucc) = p :=
  funext fun i => fin3Equiv_symm_castSucc p w₂ i
@[simp] lemma fin3Equiv_symm_zero (p : Fin 2 → W) (w₂ : W) :
    fin3Equiv.symm (p, w₂) 0 = p 0 := rfl
@[simp] lemma fin3Equiv_symm_one (p : Fin 2 → W) (w₂ : W) :
    fin3Equiv.symm (p, w₂) 1 = p 1 := rfl
@[simp] lemma fin3Equiv_symm_two (p : Fin 2 → W) (w₂ : W) :
    fin3Equiv.symm (p, w₂) 2 = w₂ := rfl

lemma levelTarget_eq_normalize_groupWeight (prior : W → K) (lik : ℕ → W → K) (k : ℕ) :
    levelTarget prior lik k = normalize (groupWeight prior lik (range (k + 1))) := rfl

lemma sum_fin2 (f : (Fin 2 → W) → K) :
    ∑ s : Fin 2 → W, f s = ∑ w₀ : W, ∑ w₁ : W, f (fin2Equiv.symm (w₀, w₁)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv fin2Equiv _ (fun p => f (fin2Equiv.symm p)) fun s => by simp

lemma sum_fin3 (f : (Fin 3 → W) → K) :
    ∑ s : Fin 3 → W, f s =
      ∑ p : Fin 2 → W, ∑ w₂ : W, f (fin3Equiv.symm (p, w₂)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv fin3Equiv _ (fun p => f (fin3Equiv.symm p)) fun s => by simp

/-! ### Algorithm 3 for `N = 2` (Original and Minimal Fix) -/

/-- One internal iteration (`t`) of Algorithm 3 for `N = 2` (`n = 1`), calling Algorithm 2
`A².w ← MH-communication(A¹, A², d)` on the product state space `Fin 2 → W`.
Agent `0` (`A¹`) is never updated. -/
def rmhOrig2Step (prior : W → K) (lik : ℕ → W → K) :
    Matrix (Fin 2 → W) (Fin 2 → W) K :=
  Matrix.of fun s s' =>
    (if s' 0 = s 0 then 1 else 0) *
      ∑ w_prop : W, posterior prior (lik 0) w_prop * mhReceiveProb (lik 1) (s 1) w_prop (s' 1)

/-- The `T`-iteration state transition kernel of Algorithm 3 for `N = 2` on `Fin 2 → W`. -/
def rmhOrig2Kernel (prior : W → K) (lik : ℕ → W → K) (T : ℕ) :
    Matrix (Fin 2 → W) (Fin 2 → W) K :=
  rmhOrig2Step prior lik ^ T

/-- The returned sign distribution of original Algorithm 3 for `N = 2` (lines 10–11:
`j ← rand({1, 2}); return Aʲ.w`). -/
def rmhOrig2ReturnLaw (prior : W → K) (lik : ℕ → W → K) (μ : (Fin 2 → W) → K) (T : ℕ) : W → K :=
  uniformReturn (μ ᵥ* rmhOrig2Kernel prior lik T)

/-- Minimal fix for `N = 2`: return the listener's sign `A².w` instead of a uniform random
participant. -/
def rmhFix2ReturnLaw (prior : W → K) (lik : ℕ → W → K) (μ : (Fin 2 → W) → K) (T : ℕ) : W → K :=
  agentMarginal 1 (μ ᵥ* rmhOrig2Kernel prior lik T)

/-- One step of `rmhOrig2Step` factors into keeping `s 0` fixed and applying the 2-agent
MH kernel `groupExchange prior lik {0} {1}` to `s 1`. -/
lemma rmhOrig2Step_apply (prior : W → K) (lik : ℕ → W → K) (s s' : Fin 2 → W) :
    rmhOrig2Step prior lik s s' =
      (if s' 0 = s 0 then 1 else 0) * groupExchange prior lik {0} {1} (s 1) (s' 1) := by
  simp only [rmhOrig2Step, Matrix.of_apply, sum_mul_mhReceiveProb_eq_proposeAccept]
  congr 1
  rw [groupExchange_singleton, exchangeKernel_eq_proposeAccept]
  rfl

/-- Stochastic soundness of one step of Algorithm 3 for `N = 2`. -/
theorem rmhOrig2Step_mem_rowStochastic [Nonempty W] {prior : W → K} {lik : ℕ → W → K}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w) :
    rmhOrig2Step prior lik ∈ rowStochastic K (Fin 2 → W) := by
  have hK := groupExchange_mem_rowStochastic hp hl ({0} : Finset ℕ) ({1} : Finset ℕ)
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun s s' => ?_, fun s => ?_⟩
  · rw [rmhOrig2Step_apply]
    refine mul_nonneg (by split_ifs <;> norm_num) (nonneg_of_mem_rowStochastic hK)
  · rw [sum_fin2]
    have hinner : ∀ w₀ : W,
        ∑ w₁ : W, rmhOrig2Step prior lik s (fin2Equiv.symm (w₀, w₁)) =
          if w₀ = s 0 then 1 else 0 := fun w₀ => by
      have hterm : ∀ w₁ : W,
          rmhOrig2Step prior lik s (fin2Equiv.symm (w₀, w₁)) =
            (if w₀ = s 0 then 1 else 0) * groupExchange prior lik {0} {1} (s 1) w₁ := fun _ => by
        rw [rmhOrig2Step_apply]; rfl
      simp_rw [hterm]
      rw [← mul_sum, sum_row_of_mem_rowStochastic hK (s 1), mul_one]
    simp only [hinner, sum_ite_eq', mem_univ, ↓reduceIte]

/-- Stochastic soundness of the `T`-step kernel of Algorithm 3 for `N = 2`. -/
theorem rmhOrig2Kernel_mem_rowStochastic [Nonempty W] {prior : W → K} {lik : ℕ → W → K}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w) (T : ℕ) :
    rmhOrig2Kernel prior lik T ∈ rowStochastic K (Fin 2 → W) :=
  pow_mem (rmhOrig2Step_mem_rowStochastic hp hl) T

/-- Exact closed form of the `T`-step kernel of Algorithm 3 for `N = 2`: agent `0` is
unchanged and agent `1` evolves by `groupExchange prior lik {0} {1} ^ T`. -/
theorem rmhOrig2Kernel_apply (prior : W → K) (lik : ℕ → W → K) (T : ℕ) (s s' : Fin 2 → W) :
    rmhOrig2Kernel prior lik T s s' =
      (if s' 0 = s 0 then 1 else 0) * (groupExchange prior lik {0} {1} ^ T) (s 1) (s' 1) := by
  induction T generalizing s s' with
  | zero =>
    simp only [rmhOrig2Kernel, pow_zero, Matrix.one_apply]
    by_cases h : s = s'
    · subst h; simp
    · have hneq : ¬ (s' 0 = s 0 ∧ s 1 = s' 1) := by
        rintro ⟨h0, h1⟩
        apply h; funext i; fin_cases i
        · exact h0.symm
        · exact h1
      simp only [h, ↓reduceIte]
      by_cases h0 : s' 0 = s 0
      · have h1 : s 1 ≠ s' 1 := fun h1 => hneq ⟨h0, h1⟩
        simp [h0, h1]
      · simp [h0]
  | succ T ih =>
    rw [rmhOrig2Kernel, pow_succ, Matrix.mul_apply, sum_fin2]
    have hstep : ∀ w₀ : W,
        ∑ w₁ : W, rmhOrig2Kernel prior lik T s (fin2Equiv.symm (w₀, w₁)) *
            rmhOrig2Step prior lik (fin2Equiv.symm (w₀, w₁)) s' =
          (if w₀ = s 0 then 1 else 0) * (if s' 0 = w₀ then 1 else 0) *
            ((groupExchange prior lik {0} {1} ^ (T + 1)) (s 1) (s' 1)) := fun w₀ => by
      have hterm : ∀ w₁ : W,
          rmhOrig2Kernel prior lik T s (fin2Equiv.symm (w₀, w₁)) *
              rmhOrig2Step prior lik (fin2Equiv.symm (w₀, w₁)) s' =
            (if w₀ = s 0 then 1 else 0) * (if s' 0 = w₀ then 1 else 0) *
              ((groupExchange prior lik {0} {1} ^ T) (s 1) w₁ *
                groupExchange prior lik {0} {1} w₁ (s' 1)) := fun w₁ => by
        rw [ih, rmhOrig2Step_apply]
        change ((if w₀ = s 0 then 1 else 0) * (groupExchange prior lik {0} {1} ^ T) (s 1) w₁) *
            ((if s' 0 = w₀ then 1 else 0) * groupExchange prior lik {0} {1} w₁ (s' 1)) = _
        ring
      simp_rw [hterm]
      rw [pow_succ, Matrix.mul_apply, mul_sum]
    change ∑ w₀ : W, ∑ w₁ : W, rmhOrig2Kernel prior lik T s (fin2Equiv.symm (w₀, w₁)) *
        rmhOrig2Step prior lik (fin2Equiv.symm (w₀, w₁)) s' = _
    simp_rw [hstep]
    calc ∑ w₀ : W, (if w₀ = s 0 then 1 else 0) * (if s' 0 = w₀ then 1 else 0) *
            (groupExchange prior lik {0} {1} ^ (T + 1)) (s 1) (s' 1)
        = ∑ w₀ : W, if w₀ = s 0 then
            (if s' 0 = w₀ then 1 else 0) *
              (groupExchange prior lik {0} {1} ^ (T + 1)) (s 1) (s' 1) else 0 := by
          refine sum_congr rfl fun w₀ _ => by split_ifs <;> ring
      _ = (if s' 0 = s 0 then 1 else 0) *
            (groupExchange prior lik {0} {1} ^ (T + 1)) (s 1) (s' 1) := by
          simp

/-- **Non-unique stationary distributions for `N = 2`.**  For *every* function `ν : W → K`,
the product `s ↦ ν (s 0) * levelTarget prior lik 1 (s 1)` is stationary for
`rmhOrig2Step`. -/
theorem rmhOrig2_isStationary_prod [Nonempty W] {prior : W → K} {lik : ℕ → W → K}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w) (ν : W → K) :
    IsStationary (fun s : Fin 2 → W => ν (s 0) * levelTarget prior lik 1 (s 1))
      (rmhOrig2Step prior lik) := by
  have hstat : IsStationary (levelTarget prior lik 1) (groupExchange prior lik {0} {1}) := by
    have h1 : ({0} : Finset ℕ) ∪ {1} = range 2 := by decide
    have hdisj : Disjoint ({0} : Finset ℕ) {1} := by decide
    have hs := groupExchange_isStationary hp hl hdisj
    rw [h1] at hs
    exact hs
  funext s'
  rw [vecMul_apply', sum_fin2]
  have hinner : ∀ w₀ : W,
      ∑ w₁ : W, ν w₀ * levelTarget prior lik 1 w₁ *
          ((if s' 0 = w₀ then 1 else 0) * groupExchange prior lik {0} {1} w₁ (s' 1)) =
        if s' 0 = w₀ then ν w₀ * levelTarget prior lik 1 (s' 1) else 0 := fun w₀ => by
    by_cases h : s' 0 = w₀
    · simp only [h, ↓reduceIte, one_mul]
      calc ∑ w₁ : W, ν w₀ * levelTarget prior lik 1 w₁ * groupExchange prior lik {0} {1} w₁ (s' 1)
          = ν w₀ * ∑ w₁ : W, levelTarget prior lik 1 w₁ *
              groupExchange prior lik {0} {1} w₁ (s' 1) := by
            rw [mul_sum]; refine sum_congr rfl fun w₁ _ => by ring
        _ = ν w₀ * (levelTarget prior lik 1 ᵥ* groupExchange prior lik {0} {1}) (s' 1) := by
            rw [vecMul_apply']
        _ = ν w₀ * levelTarget prior lik 1 (s' 1) := by rw [hstat]
    · simp [h]
  have hinner' : ∀ w₀ : W,
      ∑ w₁ : W, ν (fin2Equiv.symm (w₀, w₁) 0) * levelTarget prior lik 1 (fin2Equiv.symm (w₀, w₁) 1) *
          rmhOrig2Step prior lik (fin2Equiv.symm (w₀, w₁)) s' =
        if s' 0 = w₀ then ν w₀ * levelTarget prior lik 1 (s' 1) else 0 := fun w₀ => by
    have hEq : ∀ w₁ : W,
        ν (fin2Equiv.symm (w₀, w₁) 0) * levelTarget prior lik 1 (fin2Equiv.symm (w₀, w₁) 1) *
            rmhOrig2Step prior lik (fin2Equiv.symm (w₀, w₁)) s' =
          ν w₀ * levelTarget prior lik 1 w₁ *
            ((if s' 0 = w₀ then 1 else 0) * groupExchange prior lik {0} {1} w₁ (s' 1)) := fun _ => by
      rw [rmhOrig2Step_apply]; rfl
    simp_rw [hEq]
    exact hinner w₀
  simp_rw [hinner']
  simp

/-- **Agent 0 is permanently frozen for `N = 2`.**  For every initial distribution `μ` and
every `T`, agent `0`'s marginal after `T` iterations equals its initial marginal. -/
theorem rmhOrig2_marginal0_eq [Nonempty W] {prior : W → K} {lik : ℕ → W → K}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w) (μ : (Fin 2 → W) → K) (T : ℕ) :
    agentMarginal 0 (μ ᵥ* rmhOrig2Kernel prior lik T) = agentMarginal 0 μ := by
  have hKT : groupExchange prior lik {0} {1} ^ T ∈ rowStochastic K W :=
    pow_mem (groupExchange_mem_rowStochastic hp hl {0} {1}) T
  funext w₀
  simp only [agentMarginal, vecMul_apply']
  rw [sum_fin2]
  have hinner : ∀ x₀ : W,
      ∑ x₁ : W, (if x₀ = w₀ then ∑ s, μ s * rmhOrig2Kernel prior lik T s (fin2Equiv.symm (x₀, x₁))
        else 0) = if x₀ = w₀ then ∑ s, if s 0 = w₀ then μ s else 0 else 0 := fun x₀ => by
    by_cases h : x₀ = w₀
    · subst h
      simp only [↓reduceIte]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      simp only [rmhOrig2Kernel_apply, fin2Equiv_symm_zero, fin2Equiv_symm_one]
      by_cases hs0 : s 0 = x₀
      · simp only [hs0, ↓reduceIte, one_mul, ← mul_sum,
          sum_row_of_mem_rowStochastic hKT (s 1), mul_one]
      · have hne : x₀ ≠ s 0 := Ne.symm hs0
        simp [hs0, hne]
    · simp [h]
  have hrew : ∀ x₀ x₁ : W,
      (if (fin2Equiv.symm (x₀, x₁)) 0 = w₀ then
        ∑ s, μ s * rmhOrig2Kernel prior lik T s (fin2Equiv.symm (x₀, x₁)) else 0) =
      (if x₀ = w₀ then
        ∑ s, μ s * rmhOrig2Kernel prior lik T s (fin2Equiv.symm (x₀, x₁)) else 0) :=
    fun _ _ => rfl
  simp only [hrew, hinner, sum_ite_eq', mem_univ, ↓reduceIte]

/-- **Agent 1's marginal for `N = 2`** evolves by the exact 2-agent MH kernel
`groupExchange prior lik {0} {1} ^ T`. -/
theorem rmhOrig2_marginal1_eq (prior : W → K) (lik : ℕ → W → K) (μ : (Fin 2 → W) → K) (T : ℕ) :
    agentMarginal 1 (μ ᵥ* rmhOrig2Kernel prior lik T) =
      agentMarginal 1 μ ᵥ* groupExchange prior lik {0} {1} ^ T := by
  funext w₁
  simp only [agentMarginal, vecMul_apply']
  rw [sum_fin2]
  have hrew : ∀ x₀ x₁ : W,
      (if (fin2Equiv.symm (x₀, x₁)) 1 = w₁ then
        ∑ s, μ s * rmhOrig2Kernel prior lik T s (fin2Equiv.symm (x₀, x₁)) else 0) =
      (if x₁ = w₁ then
        ∑ s, μ s * rmhOrig2Kernel prior lik T s (fin2Equiv.symm (x₀, x₁)) else 0) :=
    fun _ _ => rfl
  simp only [hrew, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [sum_comm]
  calc ∑ s : Fin 2 → W, ∑ x₀ : W, μ s * rmhOrig2Kernel prior lik T s (fin2Equiv.symm (x₀, w₁))
      = ∑ s : Fin 2 → W, μ s * (groupExchange prior lik {0} {1} ^ T) (s 1) w₁ := by
        refine sum_congr rfl fun s _ => ?_
        simp only [rmhOrig2Kernel_apply, fin2Equiv_symm_zero, fin2Equiv_symm_one]
        calc ∑ x₀ : W, μ s * ((if x₀ = s 0 then 1 else 0) *
                (groupExchange prior lik {0} {1} ^ T) (s 1) w₁)
            = ∑ x₀ : W, if x₀ = s 0 then
                μ s * (groupExchange prior lik {0} {1} ^ T) (s 1) w₁ else 0 := by
              refine sum_congr rfl fun x₀ _ => by split_ifs <;> ring
          _ = μ s * (groupExchange prior lik {0} {1} ^ T) (s 1) w₁ := by simp
    _ = ∑ y : W, (∑ s : Fin 2 → W, if s 1 = y then μ s else 0) *
          (groupExchange prior lik {0} {1} ^ T) y w₁ := by
        simp only [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        calc μ s * (groupExchange prior lik {0} {1} ^ T) (s 1) w₁
            = ∑ y : W, if s 1 = y then μ s * (groupExchange prior lik {0} {1} ^ T) y w₁ else 0 := by
              simp
          _ = ∑ y : W, (if s 1 = y then μ s else 0) *
                (groupExchange prior lik {0} {1} ^ T) y w₁ := by
              refine sum_congr rfl fun y _ => by split_ifs <;> ring

/-- **Exact returned sign distribution of original Algorithm 3 for `N = 2`.**  It is the
exact 50/50 mixture of agent `0`'s frozen initial marginal and agent `1`'s evolved marginal. -/
theorem rmhOrig2_returnLaw_eq [Nonempty W] {prior : W → K} {lik : ℕ → W → K}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w) (μ : (Fin 2 → W) → K) (T : ℕ) (w : W) :
    rmhOrig2ReturnLaw prior lik μ T w =
      (agentMarginal 0 μ w + (agentMarginal 1 μ ᵥ* groupExchange prior lik {0} {1} ^ T) w) / 2 := by
  simp only [rmhOrig2ReturnLaw, uniformReturn, Fin.sum_univ_two, Nat.cast_ofNat]
  rw [rmhOrig2_marginal0_eq hp hl, rmhOrig2_marginal1_eq]

/-- **Exact returned sign distribution of the minimal fix for `N = 2`.** -/
theorem rmhFix2_returnLaw_eq (prior : W → K) (lik : ℕ → W → K) (μ : (Fin 2 → W) → K) (T : ℕ) :
    rmhFix2ReturnLaw prior lik μ T =
      agentMarginal 1 μ ᵥ* groupExchange prior lik {0} {1} ^ T :=
  rmhOrig2_marginal1_eq prior lik μ T

section RealN2

variable {prior : W → ℝ} {lik : ℕ → W → ℝ}

/-- **Agent 1 converges to the 2-agent posterior as `T → ∞`.** -/
theorem rmhOrig2_marginal1_tendsto (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w)
    {μ : (Fin 2 → W) → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun T : ℕ => tvDist (agentMarginal 1 (μ ᵥ* rmhOrig2Kernel prior lik T))
      (levelTarget prior lik 1)) atTop (𝓝 0) := by
  have h1 : ({0} : Finset ℕ) ∪ {1} = range 2 := by decide
  have hdisj : Disjoint ({0} : Finset ℕ) {1} := by decide
  have ht := tendsto_tvDist_groupExchange hp hl hdisj (agentMarginal_isPMF 1 hμ)
  rw [h1] at ht
  simpa only [rmhOrig2_marginal1_eq, levelTarget_eq_normalize_groupWeight] using ht

/-- **Limit of original Algorithm 3's returned sign for `N = 2`.**  As `T → ∞`, the
returned sign distribution converges to `(marginal 0 μ + levelTarget prior lik 1) / 2`,
retaining a permanent `1/2` weight on agent `0`'s initial distribution. -/
theorem rmhOrig2_returnLaw_tendsto (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w)
    {μ : (Fin 2 → W) → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun T : ℕ => tvDist (rmhOrig2ReturnLaw prior lik μ T)
      (fun w => (agentMarginal 0 μ w + levelTarget prior lik 1 w) / 2)) atTop (𝓝 0) := by
  have := hμ.nonempty
  have hW : Nonempty W := ⟨Classical.arbitrary (Fin 2 → W) 0⟩
  have hdist : ∀ T : ℕ,
      tvDist (rmhOrig2ReturnLaw prior lik μ T)
        (fun w => (agentMarginal 0 μ w + levelTarget prior lik 1 w) / 2) =
      (1 / 2 : ℝ) * tvDist (agentMarginal 1 (μ ᵥ* rmhOrig2Kernel prior lik T))
        (levelTarget prior lik 1) := fun T => by
    unfold tvDist
    have hterm : ∀ w,
        |rmhOrig2ReturnLaw prior lik μ T w -
            (agentMarginal 0 μ w + levelTarget prior lik 1 w) / 2| =
        (1 / 2 : ℝ) * |agentMarginal 1 (μ ᵥ* rmhOrig2Kernel prior lik T) w -
            levelTarget prior lik 1 w| := fun w => by
      rw [rmhOrig2_returnLaw_eq hp hl, rmhOrig2_marginal1_eq]
      have hsub :
          (agentMarginal 0 μ w + (agentMarginal 1 μ ᵥ* groupExchange prior lik {0} {1} ^ T) w) / 2 -
            (agentMarginal 0 μ w + levelTarget prior lik 1 w) / 2 =
          (1 / 2 : ℝ) * ((agentMarginal 1 μ ᵥ* groupExchange prior lik {0} {1} ^ T) w -
            levelTarget prior lik 1 w) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp only [hterm, ← mul_sum, mul_div_assoc]
  simp only [hdist]
  simpa using (rmhOrig2_marginal1_tendsto hp hl hμ).const_mul (1 / 2 : ℝ)

/-- **Minimal fix converges to the 2-agent posterior for `N = 2`.** -/
theorem rmhFix2_returnLaw_tendsto (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w)
    {μ : (Fin 2 → W) → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun T : ℕ => tvDist (rmhFix2ReturnLaw prior lik μ T)
      (levelTarget prior lik 1)) atTop (𝓝 0) :=
  rmhOrig2_marginal1_tendsto hp hl hμ

end RealN2

/-! ### Algorithm 3 for `N = 3` (Retained Internal State: Original vs. Minimal Fix) -/

/-- One outer iteration (`t`) of **original** Algorithm 3 for `N = 3` (`n = 2`) on the
product state space `Fin 3 → W`:
1. the inner call `RMH-communication(A^{1:1}, A², d)` runs `T` steps on `(s 0, s 1)`,
   retaining their internal state across outer iterations;
2. a uniform random `j ∈ {0, 1}` selects `w̄ = s' j`;
3. agent `2` (`A³`) updates `s 2` via Algorithm 1 (`mhReceiveProb`). -/
def rmhOrig3Step (prior : W → K) (lik : ℕ → W → K) (T : ℕ) :
    Matrix (Fin 3 → W) (Fin 3 → W) K :=
  Matrix.of fun s s' =>
    rmhOrig2Kernel prior lik T (fun i : Fin 2 => s i.castSucc) (fun i : Fin 2 => s' i.castSucc) *
      ((mhReceiveProb (lik 2) (s 2) (s' 0) (s' 2) +
        mhReceiveProb (lik 2) (s 2) (s' 1) (s' 2)) / 2)

/-- The `T`-iteration state transition kernel of original Algorithm 3 for `N = 3`. -/
def rmhOrig3Kernel (prior : W → K) (lik : ℕ → W → K) (T : ℕ) :
    Matrix (Fin 3 → W) (Fin 3 → W) K :=
  rmhOrig3Step prior lik T ^ T

/-- Returned sign distribution of original Algorithm 3 for `N = 3` (`j ← rand({1, 2, 3})`). -/
def rmhOrig3ReturnLaw (prior : W → K) (lik : ℕ → W → K) (μ : (Fin 3 → W) → K) (T : ℕ) : W → K :=
  uniformReturn (μ ᵥ* rmhOrig3Kernel prior lik T)

/-- One outer iteration (`t`) of the **minimally fixed** Algorithm 3 for `N = 3` on `Fin 3 → W`:
internal states are still retained, but the inner call returns `A².w` (`s' 1`) instead of
a uniform random participant. -/
def rmhFix3Step (prior : W → K) (lik : ℕ → W → K) (T : ℕ) :
    Matrix (Fin 3 → W) (Fin 3 → W) K :=
  Matrix.of fun s s' =>
    rmhOrig2Kernel prior lik T (fun i : Fin 2 => s i.castSucc) (fun i : Fin 2 => s' i.castSucc) *
      mhReceiveProb (lik 2) (s 2) (s' 1) (s' 2)

/-- The `T`-iteration state transition kernel of the minimal fix for `N = 3`. -/
def rmhFix3Kernel (prior : W → K) (lik : ℕ → W → K) (T : ℕ) :
    Matrix (Fin 3 → W) (Fin 3 → W) K :=
  rmhFix3Step prior lik T ^ T

/-- Returned sign distribution of the minimal fix for `N = 3` (`return A³.w`). -/
def rmhFix3ReturnLaw (prior : W → K) (lik : ℕ → W → K) (μ : (Fin 3 → W) → K) (T : ℕ) : W → K :=
  agentMarginal 2 (μ ᵥ* rmhFix3Kernel prior lik T)

/-- Stochastic soundness of `rmhOrig3Step`. -/
theorem rmhOrig3Step_mem_rowStochastic [Nonempty W] {prior : W → K} {lik : ℕ → W → K}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w) (T : ℕ) :
    rmhOrig3Step prior lik T ∈ rowStochastic K (Fin 3 → W) := by
  have h2 := rmhOrig2Kernel_mem_rowStochastic hp hl T
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun s s' => ?_, fun s => ?_⟩
  · simp only [rmhOrig3Step, Matrix.of_apply]
    exact mul_nonneg (nonneg_of_mem_rowStochastic h2)
      (div_nonneg (add_nonneg (mhReceiveProb_nonneg (hl 2) _ _ _)
        (mhReceiveProb_nonneg (hl 2) _ _ _)) zero_le_two)
  · rw [sum_fin3]
    have hinner : ∀ p : Fin 2 → W,
        ∑ w₂ : W, rmhOrig3Step prior lik T s (fin3Equiv.symm (p, w₂)) =
          rmhOrig2Kernel prior lik T (fun i => s i.castSucc) p := fun p => by
      have hcast : ∀ w₂ : W,
          rmhOrig3Step prior lik T s (fin3Equiv.symm (p, w₂)) =
            rmhOrig2Kernel prior lik T (fun i => s i.castSucc) p *
              ((mhReceiveProb (lik 2) (s 2) (p 0) w₂ +
                mhReceiveProb (lik 2) (s 2) (p 1) w₂) / 2) := fun _ => by
        simp [rmhOrig3Step]
      simp only [hcast, ← mul_sum, ← sum_div, sum_add_distrib, sum_mhReceiveProb]
      ring
    simp only [hinner]
    exact sum_row_of_mem_rowStochastic h2 (fun i => s i.castSucc)

theorem rmhOrig3Kernel_mem_rowStochastic [Nonempty W] {prior : W → K} {lik : ℕ → W → K}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w) (T : ℕ) :
    rmhOrig3Kernel prior lik T ∈ rowStochastic K (Fin 3 → W) :=
  pow_mem (rmhOrig3Step_mem_rowStochastic hp hl T) T

/-- Stochastic soundness of `rmhFix3Step`. -/
theorem rmhFix3Step_mem_rowStochastic [Nonempty W] {prior : W → K} {lik : ℕ → W → K}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w) (T : ℕ) :
    rmhFix3Step prior lik T ∈ rowStochastic K (Fin 3 → W) := by
  have h2 := rmhOrig2Kernel_mem_rowStochastic hp hl T
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun s s' => ?_, fun s => ?_⟩
  · simp only [rmhFix3Step, Matrix.of_apply]
    exact mul_nonneg (nonneg_of_mem_rowStochastic h2) (mhReceiveProb_nonneg (hl 2) _ _ _)
  · rw [sum_fin3]
    have hinner : ∀ p : Fin 2 → W,
        ∑ w₂ : W, rmhFix3Step prior lik T s (fin3Equiv.symm (p, w₂)) =
          rmhOrig2Kernel prior lik T (fun i => s i.castSucc) p := fun p => by
      have hcast : ∀ w₂ : W,
          rmhFix3Step prior lik T s (fin3Equiv.symm (p, w₂)) =
            rmhOrig2Kernel prior lik T (fun i => s i.castSucc) p *
              mhReceiveProb (lik 2) (s 2) (p 1) w₂ := fun _ => by
        simp [rmhFix3Step]
      simp only [hcast, ← mul_sum, sum_mhReceiveProb, mul_one]
    simp only [hinner]
    exact sum_row_of_mem_rowStochastic h2 (fun i => s i.castSucc)

theorem rmhFix3Kernel_mem_rowStochastic [Nonempty W] {prior : W → K} {lik : ℕ → W → K}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w) (T : ℕ) :
    rmhFix3Kernel prior lik T ∈ rowStochastic K (Fin 3 → W) :=
  pow_mem (rmhFix3Step_mem_rowStochastic hp hl T) T

/-- The prefix `(s 0, s 1)` marginal of `μ` on `Fin 3 → W`. -/
def prefix2Marginal (μ : (Fin 3 → W) → K) : (Fin 2 → W) → K :=
  fun p => ∑ w₂ : W, μ (fin3Equiv.symm (p, w₂))

lemma prefix2Marginal_rmhOrig3Step (prior : W → K) (lik : ℕ → W → K) (T : ℕ)
    (μ : (Fin 3 → W) → K) :
    prefix2Marginal (μ ᵥ* rmhOrig3Step prior lik T) =
      prefix2Marginal μ ᵥ* rmhOrig2Kernel prior lik T := by
  funext p'
  simp only [prefix2Marginal, vecMul_apply']
  rw [sum_comm]
  calc ∑ s : Fin 3 → W, ∑ w₂' : W, μ s * rmhOrig3Step prior lik T s (fin3Equiv.symm (p', w₂'))
      = ∑ s : Fin 3 → W, μ s * rmhOrig2Kernel prior lik T (fun i => s i.castSucc) p' := by
        refine sum_congr rfl fun s _ => ?_
        have hcast : ∀ w₂' : W,
            μ s * rmhOrig3Step prior lik T s (fin3Equiv.symm (p', w₂')) =
              (μ s * rmhOrig2Kernel prior lik T (fun i => s i.castSucc) p') *
                ((mhReceiveProb (lik 2) (s 2) (p' 0) w₂' +
                  mhReceiveProb (lik 2) (s 2) (p' 1) w₂') / 2) := fun _ => by
          simp [rmhOrig3Step]; ring
        simp only [hcast, ← mul_sum, ← sum_div, sum_add_distrib, sum_mhReceiveProb]
        ring
    _ = ∑ p : Fin 2 → W, (∑ w₂ : W, μ (fin3Equiv.symm (p, w₂))) *
          rmhOrig2Kernel prior lik T p p' := by
        rw [sum_fin3]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun w₂ _ => by simp

lemma prefix2Marginal_rmhOrig3Step_pow (prior : W → K) (lik : ℕ → W → K) (T t : ℕ)
    (μ : (Fin 3 → W) → K) :
    prefix2Marginal (μ ᵥ* rmhOrig3Step prior lik T ^ t) =
      prefix2Marginal μ ᵥ* rmhOrig2Kernel prior lik (T * t) := by
  induction t with
  | zero => simp [rmhOrig2Kernel]
  | succ t ih =>
    rw [pow_succ, ← vecMul_vecMul, prefix2Marginal_rmhOrig3Step, ih, vecMul_vecMul]
    simp only [rmhOrig2Kernel, ← pow_add, Nat.mul_succ]

lemma agentMarginal_fin3_castSucc (i : Fin 2) (μ : (Fin 3 → W) → K) :
    agentMarginal i.castSucc μ = agentMarginal i (prefix2Marginal μ) := by
  funext w
  simp only [agentMarginal, prefix2Marginal]
  rw [sum_fin3]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p i = w
  · simp [h]
  · simp [h]

/-- **Agent 0 is permanently frozen for `N = 3` in original Algorithm 3.** -/
theorem rmhOrig3_marginal0_eq [Nonempty W] {prior : W → K} {lik : ℕ → W → K}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w) (μ : (Fin 3 → W) → K) (T : ℕ) :
    agentMarginal 0 (μ ᵥ* rmhOrig3Kernel prior lik T) = agentMarginal 0 μ := by
  change agentMarginal (0 : Fin 2).castSucc _ = agentMarginal (0 : Fin 2).castSucc _
  rw [agentMarginal_fin3_castSucc, agentMarginal_fin3_castSucc, rmhOrig3Kernel,
    prefix2Marginal_rmhOrig3Step_pow, rmhOrig2_marginal0_eq hp hl]

/-- **Agent 1 evolves by `K₀→₁ ^ (T * T)` for `N = 3` in original Algorithm 3**
(converging to the 2-agent posterior `π₀₁`, not the 3-agent posterior `π₀₁₂`). -/
theorem rmhOrig3_marginal1_eq (prior : W → K) (lik : ℕ → W → K) (μ : (Fin 3 → W) → K) (T : ℕ) :
    agentMarginal 1 (μ ᵥ* rmhOrig3Kernel prior lik T) =
      agentMarginal 1 μ ᵥ* groupExchange prior lik {0} {1} ^ (T * T) := by
  change agentMarginal (1 : Fin 2).castSucc _ = agentMarginal (1 : Fin 2).castSucc _ ᵥ* _
  rw [agentMarginal_fin3_castSucc, agentMarginal_fin3_castSucc, rmhOrig3Kernel,
    prefix2Marginal_rmhOrig3Step_pow, rmhOrig2_marginal1_eq]

/-! ### Exact convergence of the minimal fix at `N = 3` (retained internal state) -/

/-- Idealized outer step for `N = 3` where the inner game draws `s' 1` directly from the
exact 2-agent posterior `levelTarget prior lik 1`. -/
def rmhFix3IdealStep (prior : W → K) (lik : ℕ → W → K) :
    Matrix (Fin 3 → W) (Fin 3 → W) K :=
  Matrix.of fun s s' =>
    (if s' 0 = s 0 then 1 else 0) * levelTarget prior lik 1 (s' 1) *
      mhReceiveProb (lik 2) (s 2) (s' 1) (s' 2)

/-- Under the idealized outer step, agent `2`'s marginal evolves by the exact 3-agent
exchange kernel `groupExchange prior lik (range 2) {2}`. -/
lemma agentMarginal2_rmhFix3IdealStep (prior : W → K) (lik : ℕ → W → K) (μ : (Fin 3 → W) → K) :
    agentMarginal 2 (μ ᵥ* rmhFix3IdealStep prior lik) =
      agentMarginal 2 μ ᵥ* groupExchange prior lik (range 2) {2} := by
  funext w₂'
  simp only [agentMarginal, vecMul_apply']
  rw [sum_fin3]
  have hrew : ∀ p w₂,
      (if (fin3Equiv.symm (p, w₂)) 2 = w₂' then
        ∑ s, μ s * rmhFix3IdealStep prior lik s (fin3Equiv.symm (p, w₂)) else 0) =
      (if w₂ = w₂' then
        ∑ s, μ s * rmhFix3IdealStep prior lik s (fin3Equiv.symm (p, w₂)) else 0) :=
    fun _ _ => rfl
  simp only [hrew, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [sum_comm]
  have hinner : ∀ s : Fin 3 → W,
      ∑ p : Fin 2 → W, μ s * rmhFix3IdealStep prior lik s (fin3Equiv.symm (p, w₂')) =
        μ s * groupExchange prior lik (range 2) {2} (s 2) w₂' := fun s => by
    rw [sum_fin2]
    have hstep : ∀ x₀ : W,
        ∑ x₁ : W, μ s * rmhFix3IdealStep prior lik s
            (fin3Equiv.symm (fin2Equiv.symm (x₀, x₁), w₂')) =
          if x₀ = s 0 then μ s * groupExchange prior lik (range 2) {2} (s 2) w₂' else 0 :=
      fun x₀ => by
        by_cases hx : x₀ = s 0
        · simp only [hx, ↓reduceIte, rmhFix3IdealStep, Matrix.of_apply, fin3Equiv_symm_zero,
            fin3Equiv_symm_one, fin3Equiv_symm_two, fin2Equiv_symm_zero, fin2Equiv_symm_one,
            one_mul]
          calc ∑ x₁ : W, μ s * (levelTarget prior lik 1 x₁ *
                  mhReceiveProb (lik 2) (s 2) x₁ w₂')
              = μ s * ∑ x₁ : W, levelTarget prior lik 1 x₁ *
                  mhReceiveProb (lik 2) (s 2) x₁ w₂' := by
                rw [mul_sum]
            _ = μ s * proposeAccept (indepKernel (levelTarget prior lik 1))
                  (listenerOf (lik 2)).accept (s 2) w₂' := by
                rw [sum_mul_mhReceiveProb_eq_proposeAccept]
            _ = μ s * groupExchange prior lik (range 2) {2} (s 2) w₂' := by
                rw [← unanimousListener_singleton]; rfl
        · simp [hx, rmhFix3IdealStep]
    simp only [hstep, sum_ite_eq', mem_univ, ↓reduceIte]
  simp only [hinner]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  calc μ s * groupExchange prior lik (range 2) {2} (s 2) w₂'
      = ∑ y : W, if s 2 = y then μ s * groupExchange prior lik (range 2) {2} y w₂' else 0 := by
        simp
    _ = ∑ y : W, (if s 2 = y then μ s else 0) *
          groupExchange prior lik (range 2) {2} y w₂' := by
        refine sum_congr rfl fun y _ => by split_ifs <;> ring

/-- Row-wise TV distance between the retained-state `rmhFix3Step T` and `rmhFix3IdealStep`
is at most the TV distance between the `T`-step inner chain and `levelTarget prior lik 1`. -/
lemma tvDist_rmhFix3Step_ideal_le {prior : W → K} {lik : ℕ → W → K}
    (hl : ∀ i w, 0 < lik i w) (T : ℕ) (s : Fin 3 → W) :
    tvDist (rmhFix3Step prior lik T s) (rmhFix3IdealStep prior lik s) ≤
      tvDist ((groupExchange prior lik {0} {1} ^ T) (s 1)) (levelTarget prior lik 1) := by
  unfold tvDist
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  rw [sum_fin3]
  have hinner : ∀ p : Fin 2 → W,
      ∑ w₂' : W, |rmhFix3Step prior lik T s (fin3Equiv.symm (p, w₂')) -
          rmhFix3IdealStep prior lik s (fin3Equiv.symm (p, w₂'))| =
        if p 0 = s 0 then
          |(groupExchange prior lik {0} {1} ^ T) (s 1) (p 1) - levelTarget prior lik 1 (p 1)|
        else 0 := fun p => by
    have hterm : ∀ w₂' : W,
        |rmhFix3Step prior lik T s (fin3Equiv.symm (p, w₂')) -
            rmhFix3IdealStep prior lik s (fin3Equiv.symm (p, w₂'))| =
          (if p 0 = s 0 then
            |(groupExchange prior lik {0} {1} ^ T) (s 1) (p 1) - levelTarget prior lik 1 (p 1)|
          else 0) * mhReceiveProb (lik 2) (s 2) (p 1) w₂' := fun w₂' => by
      simp only [rmhFix3Step, rmhFix3IdealStep, Matrix.of_apply, rmhOrig2Kernel_apply,
        fin3Equiv_symm_zero, fin3Equiv_symm_one, fin3Equiv_symm_two, fin3Equiv_symm_castSucc]
      change |(if p 0 = s 0 then 1 else 0) * (groupExchange prior lik {0} {1} ^ T) (s 1) (p 1) *
            mhReceiveProb (lik 2) (s 2) (p 1) w₂' -
          (if p 0 = s 0 then 1 else 0) * levelTarget prior lik 1 (p 1) *
            mhReceiveProb (lik 2) (s 2) (p 1) w₂'| = _
      by_cases hp0 : p 0 = s 0
      · simp only [hp0, ↓reduceIte, one_mul]
        rw [← sub_mul, abs_mul, abs_of_nonneg (mhReceiveProb_nonneg (hl 2) _ _ _)]
      · simp [hp0]
    simp only [hterm, ← mul_sum, sum_mhReceiveProb, mul_one]
  simp only [hinner]
  rw [sum_fin2]
  have hcol : ∀ x₀ : W,
      ∑ x₁ : W, (if (fin2Equiv.symm (x₀, x₁)) 0 = s 0 then
        |(groupExchange prior lik {0} {1} ^ T) (s 1) ((fin2Equiv.symm (x₀, x₁)) 1) -
          levelTarget prior lik 1 ((fin2Equiv.symm (x₀, x₁)) 1)| else 0) =
      if x₀ = s 0 then
        ∑ x₁ : W, |(groupExchange prior lik {0} {1} ^ T) (s 1) x₁ - levelTarget prior lik 1 x₁|
      else 0 := fun x₀ => by
    by_cases hx : x₀ = s 0 <;> simp [hx]
  simp only [hcol, sum_ite_eq', mem_univ, ↓reduceIte, le_rfl]

/-- **Quantitative finite-`T` error bound for the minimally fixed retained-state RMHNG at
`N = 3`.**  Over any ordered field `K`, if `K₀→₁` has Doeblin minorization mass `δ₁ > 0`
and `K_{0,1}→₂` has Doeblin minorization mass `δ₂ > 0`, then for every initial distribution
`μ` on `Fin 3 → W` and every `T`:

  `tvDist (rmhFix3ReturnLaw prior lik μ T) (levelTarget prior lik 2) ≤`
    `(1 - δ₂) ^ T + (1 - δ₁) ^ T / δ₂`.

Internal states of all three agents are retained throughout; no restarting is assumed. -/
theorem rmhFix3_error_le {prior : W → K} {lik : ℕ → W → K}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w)
    {m₁ m₂ : W → K}
    (hm₁ : ∀ x y, m₁ y ≤ groupExchange prior lik {0} {1} x y)
    (hm₂ : ∀ x y, m₂ y ≤ groupExchange prior lik (range 2) {2} x y)
    (_hδ₁ : 0 < ∑ y, m₁ y) (hδ₂ : 0 < ∑ y, m₂ y)
    {μ : (Fin 3 → W) → K} (hμ : IsPMF μ) (T : ℕ) :
    tvDist (rmhFix3ReturnLaw prior lik μ T) (levelTarget prior lik 2) ≤
      (1 - ∑ y, m₂ y) ^ T + (1 - ∑ y, m₁ y) ^ T / ∑ y, m₂ y := by
  have hNonempty : Nonempty (Fin 3 → W) := hμ.nonempty
  have : Nonempty (Fin 3 → W) := hμ.nonempty
  have hW : Nonempty W := ⟨Classical.arbitrary (Fin 3 → W) 0⟩
  set K₁ := groupExchange prior lik {0} {1}
  set K₂ := groupExchange prior lik (range 2) {2}
  set π₁ := levelTarget prior lik 1
  set π₂ := levelTarget prior lik 2
  have hK₁ : K₁ ∈ rowStochastic K W := groupExchange_mem_rowStochastic hp hl {0} {1}
  have hK₂ : K₂ ∈ rowStochastic K W := groupExchange_mem_rowStochastic hp hl (range 2) {2}
  have hπ₁_pmf : IsPMF π₁ :=
    isPMF_posterior (fun w => (hp w).le) (fun w => (groupLik_pos hp hl _ w).le)
      (evidence_pos_of_pos hp (groupLik_pos hp hl _))
  have hπ₂_pmf : IsPMF π₂ :=
    isPMF_posterior (fun w => (hp w).le) (fun w => (groupLik_pos hp hl _ w).le)
      (evidence_pos_of_pos hp (groupLik_pos hp hl _))
  have hπ₁_stat : IsStationary π₁ K₁ := by
    have h1 : ({0} : Finset ℕ) ∪ {1} = range 2 := by decide
    have hs := groupExchange_isStationary hp hl (by decide : Disjoint ({0} : Finset ℕ) {1})
    rw [h1] at hs; exact hs
  have hπ₂_stat : IsStationary π₂ K₂ := by
    have h2 : range 2 ∪ ({2} : Finset ℕ) = range 3 := by decide
    have hs := groupExchange_isStationary hp hl (by decide : Disjoint (range 2) {2})
    rw [h2] at hs; exact hs
  have hρ₁ : 0 ≤ 1 - ∑ y, m₁ y := sub_nonneg.2 (sum_minorization_le_one hK₁ hm₁)
  have hρ₂ : 0 ≤ 1 - ∑ y, m₂ y := sub_nonneg.2 (sum_minorization_le_one hK₂ hm₂)
  set η : K := (1 - ∑ y, m₁ y) ^ T
  have hη0 : 0 ≤ η := pow_nonneg hρ₁ T
  -- Row-wise bound between `rmhFix3Step T` and `rmhFix3IdealStep` is at most `η`.
  have hrow : ∀ s : Fin 3 → W,
      tvDist (rmhFix3Step prior lik T s) (rmhFix3IdealStep prior lik s) ≤ η := fun s => by
    have h1 := tvDist_rmhFix3Step_ideal_le (prior := prior) hl T s
    have hpt : IsPMF (pointMass (K := K) (s 1)) := pointMass_isPMF (s 1)
    have hpow : (pointMass (K := K) (s 1) ᵥ* K₁ ^ T) = (K₁ ^ T) (s 1) := by
      funext y
      simp only [vecMul_apply', pointMass]
      calc ∑ x, (if x = s 1 then 1 else 0) * (K₁ ^ T) x y
          = ∑ x, if x = s 1 then (K₁ ^ T) x y else 0 := by
            refine sum_congr rfl fun x _ => by split_ifs <;> ring
        _ = (K₁ ^ T) (s 1) y := by simp
    have hcontr := tvDist_vecMul_pow_le hK₁ hm₁ hpt hπ₁_pmf hπ₁_stat T
    rw [hpow] at hcontr
    exact h1.trans hcontr
  -- One outer step contraction on `agentMarginal 2`:
  have hstep : ∀ (ν : (Fin 3 → W) → K), IsPMF ν →
      tvDist (agentMarginal 2 (ν ᵥ* rmhFix3Step prior lik T)) π₂ ≤
        η + (1 - ∑ y, m₂ y) * tvDist (agentMarginal 2 ν) π₂ := fun ν hν => by
    have hA : tvDist (agentMarginal 2 (ν ᵥ* rmhFix3Step prior lik T))
        (agentMarginal 2 (ν ᵥ* rmhFix3IdealStep prior lik)) ≤ η :=
      (tvDist_agentMarginal_le 2 _ _).trans (tvDist_vecMul_kernel_le hrow hν)
    have hB : tvDist (agentMarginal 2 (ν ᵥ* rmhFix3IdealStep prior lik)) π₂ ≤
        (1 - ∑ y, m₂ y) * tvDist (agentMarginal 2 ν) π₂ := by
      rw [agentMarginal2_rmhFix3IdealStep]
      have hc := tvDist_vecMul_le hK₂ hm₂ (agentMarginal_isPMF 2 hν) hπ₂_pmf
      rwa [hπ₂_stat] at hc
    exact (tvDist_triangle _ _ _).trans (add_le_add hA hB)
  -- Induction over `t` outer steps:
  have hpow_le : ∀ t : ℕ,
      tvDist (agentMarginal 2 (μ ᵥ* rmhFix3Step prior lik T ^ t)) π₂ ≤
        (1 - ∑ y, m₂ y) ^ t * tvDist (agentMarginal 2 μ) π₂ +
          η * ∑ i ∈ range t, (1 - ∑ y, m₂ y) ^ i := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      have hνt : IsPMF (μ ᵥ* rmhFix3Step prior lik T ^ t) :=
        isPMF_vecMul_pow hμ (rmhFix3Step_mem_rowStochastic hp hl T) t
      have hs := hstep _ hνt
      rw [vecMul_vecMul, ← pow_succ] at hs
      calc tvDist (agentMarginal 2 (μ ᵥ* rmhFix3Step prior lik T ^ (t + 1))) π₂
          ≤ η + (1 - ∑ y, m₂ y) * tvDist (agentMarginal 2 (μ ᵥ* rmhFix3Step prior lik T ^ t)) π₂ := hs
        _ ≤ η + (1 - ∑ y, m₂ y) * ((1 - ∑ y, m₂ y) ^ t * tvDist (agentMarginal 2 μ) π₂ +
              η * ∑ i ∈ range t, (1 - ∑ y, m₂ y) ^ i) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hρ₂)
        _ = (1 - ∑ y, m₂ y) ^ (t + 1) * tvDist (agentMarginal 2 μ) π₂ +
              η * ∑ i ∈ range (t + 1), (1 - ∑ y, m₂ y) ^ i := by
            rw [sum_range_succ', mul_sum]
            simp only [pow_succ, pow_zero]
            rw [mul_add, mul_sum, mul_add, mul_sum]
            have : ∀ i, (1 - ∑ y, m₂ y) * (η * (1 - ∑ y, m₂ y) ^ i) =
                η * ((1 - ∑ y, m₂ y) ^ i * (1 - ∑ y, m₂ y)) := fun i => by ring
            simp only [this]
            ring
  have hT := hpow_le T
  have h1 : (1 - ∑ y, m₂ y) ^ T * tvDist (agentMarginal 2 μ) π₂ ≤ (1 - ∑ y, m₂ y) ^ T :=
    mul_le_of_le_one_right (pow_nonneg hρ₂ T) (tvDist_le_one (agentMarginal_isPMF 2 hμ) hπ₂_pmf)
  have h2 : η * ∑ i ∈ range T, (1 - ∑ y, m₂ y) ^ i ≤ η / ∑ y, m₂ y := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (geom_sum_le_inv hK₂ hm₂ hδ₂ T) hη0
  show tvDist (agentMarginal 2 (μ ᵥ* rmhFix3Step prior lik T ^ T)) π₂ ≤ _
  linarith

/-- **Minimal fix converges to the 3-agent posterior for `N = 3` (with retained internal
state).**  Over `ℝ`, under positivity, replacing only lines 10–11 of Algorithm 3 with
`return A^{n+1}.w` guarantees convergence of the returned sign to `levelTarget prior lik 2`
as `T → ∞`, from any initial distribution `μ` on `Fin 3 → W`. -/
theorem rmhFix3_returnLaw_tendsto {prior : W → ℝ} {lik : ℕ → W → ℝ}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w)
    {μ : (Fin 3 → W) → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun T : ℕ => tvDist (rmhFix3ReturnLaw prior lik μ T)
      (levelTarget prior lik 2)) atTop (𝓝 0) := by
  have : Nonempty (Fin 3 → W) := hμ.nonempty
  have hW : Nonempty W := ⟨Classical.arbitrary (Fin 3 → W) 0⟩
  obtain ⟨m₁, hm₁, hδ₁⟩ := exists_minorization_of_pos (groupExchange_pos hp hl {0} {1})
  obtain ⟨m₂, hm₂, hδ₂⟩ := exists_minorization_of_pos (groupExchange_pos hp hl (range 2) {2})
  have hK₁ := groupExchange_mem_rowStochastic hp hl ({0} : Finset ℕ) ({1} : Finset ℕ)
  have hK₂ := groupExchange_mem_rowStochastic hp hl (range 2) ({2} : Finset ℕ)
  have hbound : ∀ T : ℕ,
      tvDist (rmhFix3ReturnLaw prior lik μ T) (levelTarget prior lik 2) ≤
        (1 - ∑ y, m₂ y) ^ T + (1 - ∑ y, m₁ y) ^ T / ∑ y, m₂ y :=
    fun T => rmhFix3_error_le hp hl hm₁ hm₂ hδ₁ hδ₂ hμ T
  have hlim1 : Tendsto (fun T : ℕ => (1 - ∑ y, m₂ y) ^ T) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 (sum_minorization_le_one hK₂ hm₂))
      (by linarith)
  have hlim2 : Tendsto (fun T : ℕ => (1 - ∑ y, m₁ y) ^ T / ∑ y, m₂ y) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.2 (sum_minorization_le_one hK₁ hm₁)) (by linarith)).div_const (∑ y, m₂ y)
    simpa using h
  have hlim : Tendsto (fun T : ℕ => (1 - ∑ y, m₂ y) ^ T + (1 - ∑ y, m₁ y) ^ T / ∑ y, m₂ y)
      atTop (𝓝 0) := by
    simpa using hlim1.add hlim2
  exact squeeze_zero (fun T => tvDist_nonneg _ _) hbound hlim

/-! ### Corrupted `T → ∞` limit of original Algorithm 3 at `N = 3` when agent `0` is fixed -/

/-- When agent `0` is frozen at `w₀`, the limiting inner proposal fed to agent `2` in
original Algorithm 3 is the 50/50 mixture `(pointMass w₀ + levelTarget prior lik 1) / 2`. -/
def rmhOrig3CorruptedProposal (prior : W → K) (lik : ℕ → W → K) (w₀ : W) : W → K :=
  fun w => (pointMass w₀ w + levelTarget prior lik 1 w) / 2

/-- The corrupted limiting distribution of agent `2` in original Algorithm 3 when agent `0`
starts at `w₀`. -/
def rmhOrig3CorruptedAgent2 (prior : W → K) (lik : ℕ → W → K) (w₀ : W) : W → K :=
  normalize fun w => rmhOrig3CorruptedProposal prior lik w₀ w * lik 2 w

/-- The corrupted limiting returned sign distribution of original Algorithm 3 at `N = 3`
when agent `0` starts at `w₀`: uniform average of `pointMass w₀`, `levelTarget prior lik 1`,
and `rmhOrig3CorruptedAgent2 prior lik w₀`. -/
def rmhOrig3CorruptedReturn (prior : W → K) (lik : ℕ → W → K) (w₀ : W) : W → K :=
  fun w => (pointMass w₀ w + levelTarget prior lik 1 w +
    rmhOrig3CorruptedAgent2 prior lik w₀ w) / 3

/-- Idealized outer step of original Algorithm 3 at `N = 3` where the inner game draws
`s' 1` from `levelTarget prior lik 1`, keeping `s 0` frozen and selecting `s' 0` or `s' 1`
uniformly. -/
def rmhOrig3IdealStep (prior : W → K) (lik : ℕ → W → K) :
    Matrix (Fin 3 → W) (Fin 3 → W) K :=
  Matrix.of fun s s' =>
    (if s' 0 = s 0 then 1 else 0) * levelTarget prior lik 1 (s' 1) *
      ((mhReceiveProb (lik 2) (s 2) (s' 0) (s' 2) +
        mhReceiveProb (lik 2) (s 2) (s' 1) (s' 2)) / 2)

lemma rmhOrig3CorruptedProposal_isPMF [Nonempty W] {prior : W → K} {lik : ℕ → W → K}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w) (w₀ : W) :
    IsPMF (rmhOrig3CorruptedProposal prior lik w₀) := by
  have hpt : IsPMF (pointMass (K := K) w₀) := pointMass_isPMF w₀
  have hπ₁ : IsPMF (levelTarget prior lik 1) :=
    isPMF_posterior (fun w => (hp w).le) (fun w => (groupLik_pos hp hl _ w).le)
      (evidence_pos_of_pos hp (groupLik_pos hp hl _))
  refine ⟨fun w => div_nonneg (add_nonneg (hpt.1 w) (hπ₁.1 w)) zero_le_two, ?_⟩
  simp only [rmhOrig3CorruptedProposal, ← sum_div, sum_add_distrib, hpt.2, hπ₁.2]
  norm_num

/-- When `μ` is supported on states with `s 0 = w₀`, applying `rmhOrig3IdealStep` evolves
agent `2`'s marginal by `proposeAccept (indepKernel (rmhOrig3CorruptedProposal w₀)) (listenerOf (lik 2)).accept`. -/
lemma agentMarginal2_rmhOrig3IdealStep_of_frozen [Nonempty W] {prior : W → K} {lik : ℕ → W → K}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w)
    (w₀ : W) {μ : (Fin 3 → W) → K} (hfrozen : ∀ s, s 0 ≠ w₀ → μ s = 0) :
    agentMarginal 2 (μ ᵥ* rmhOrig3IdealStep prior lik) =
      agentMarginal 2 μ ᵥ*
        proposeAccept (indepKernel (rmhOrig3CorruptedProposal prior lik w₀))
          (listenerOf (lik 2)).accept := by
  have hπ₁ : IsPMF (levelTarget prior lik 1) :=
    isPMF_posterior (fun w => (hp w).le) (fun w => (groupLik_pos hp hl _ w).le)
      (evidence_pos_of_pos hp (groupLik_pos hp hl _))
  funext w₂'
  simp only [agentMarginal, vecMul_apply']
  rw [sum_fin3]
  have hrew : ∀ p w₂,
      (if (fin3Equiv.symm (p, w₂)) 2 = w₂' then
        ∑ s, μ s * rmhOrig3IdealStep prior lik s (fin3Equiv.symm (p, w₂)) else 0) =
      (if w₂ = w₂' then
        ∑ s, μ s * rmhOrig3IdealStep prior lik s (fin3Equiv.symm (p, w₂)) else 0) :=
    fun _ _ => rfl
  simp only [hrew, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [sum_comm]
  have hinner : ∀ s : Fin 3 → W,
      ∑ p : Fin 2 → W, μ s * rmhOrig3IdealStep prior lik s (fin3Equiv.symm (p, w₂')) =
        μ s * proposeAccept (indepKernel (rmhOrig3CorruptedProposal prior lik w₀))
          (listenerOf (lik 2)).accept (s 2) w₂' := fun s => by
    by_cases hs0 : s 0 = w₀
    · rw [sum_fin2]
      have hcol : ∀ x₀ : W,
          ∑ x₁ : W, μ s * rmhOrig3IdealStep prior lik s
              (fin3Equiv.symm (fin2Equiv.symm (x₀, x₁), w₂')) =
            if x₀ = w₀ then
              μ s * proposeAccept (indepKernel (rmhOrig3CorruptedProposal prior lik w₀))
                (listenerOf (lik 2)).accept (s 2) w₂'
            else 0 := fun x₀ => by
        by_cases hx : x₀ = w₀
        · rw [hx]
          simp only [↓reduceIte, rmhOrig3IdealStep, Matrix.of_apply, fin3Equiv_symm_zero,
            fin3Equiv_symm_one, fin3Equiv_symm_two, fin2Equiv_symm_zero, fin2Equiv_symm_one,
            hs0, one_mul]
          rw [← sum_mul_mhReceiveProb_eq_proposeAccept]
          calc ∑ x₁ : W, μ s * (levelTarget prior lik 1 x₁ *
                  ((mhReceiveProb (lik 2) (s 2) w₀ w₂' +
                    mhReceiveProb (lik 2) (s 2) x₁ w₂') / 2))
              = μ s * ((∑ x₁ : W, levelTarget prior lik 1 x₁ *
                    mhReceiveProb (lik 2) (s 2) w₀ w₂' +
                  ∑ x₁ : W, levelTarget prior lik 1 x₁ *
                    mhReceiveProb (lik 2) (s 2) x₁ w₂') / 2) := by
                rw [← sum_add_distrib, sum_div, mul_sum]
                refine sum_congr rfl fun x₁ _ => by ring
            _ = μ s * ((mhReceiveProb (lik 2) (s 2) w₀ w₂' +
                  ∑ x₁ : W, levelTarget prior lik 1 x₁ *
                    mhReceiveProb (lik 2) (s 2) x₁ w₂') / 2) := by
                rw [← sum_mul, hπ₁.2, one_mul]
            _ = μ s * ∑ x₁ : W, rmhOrig3CorruptedProposal prior lik w₀ x₁ *
                  mhReceiveProb (lik 2) (s 2) x₁ w₂' := by
                congr 1
                simp only [rmhOrig3CorruptedProposal, pointMass, add_div, add_mul, sum_add_distrib]
                have hpt_sum : ∑ x₁ : W, (if x₁ = w₀ then (1 : K) else 0) / 2 *
                    mhReceiveProb (lik 2) (s 2) x₁ w₂' =
                    mhReceiveProb (lik 2) (s 2) w₀ w₂' / 2 := by
                  calc ∑ x₁ : W, (if x₁ = w₀ then (1 : K) else 0) / 2 *
                          mhReceiveProb (lik 2) (s 2) x₁ w₂'
                      = ∑ x₁ : W, if x₁ = w₀ then
                          mhReceiveProb (lik 2) (s 2) x₁ w₂' / 2 else 0 := by
                        refine sum_congr rfl fun x₁ _ => by split_ifs <;> ring
                    _ = mhReceiveProb (lik 2) (s 2) w₀ w₂' / 2 := by simp
                rw [hpt_sum]
                have hdiv : ∑ x₁ : W, levelTarget prior lik 1 x₁ / 2 *
                    mhReceiveProb (lik 2) (s 2) x₁ w₂' =
                    (∑ x₁ : W, levelTarget prior lik 1 x₁ *
                      mhReceiveProb (lik 2) (s 2) x₁ w₂') / 2 := by
                  rw [sum_div]
                  refine sum_congr rfl fun x₁ _ => by ring
                rw [hdiv, ← add_div]
        · simp [hx, hs0, rmhOrig3IdealStep]
      simp only [hcol, sum_ite_eq', mem_univ, ↓reduceIte]
    · rw [hfrozen s hs0]
      simp
  simp only [hinner]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  calc μ s * proposeAccept (indepKernel (rmhOrig3CorruptedProposal prior lik w₀))
          (listenerOf (lik 2)).accept (s 2) w₂'
      = ∑ y : W, if s 2 = y then
          μ s * proposeAccept (indepKernel (rmhOrig3CorruptedProposal prior lik w₀))
            (listenerOf (lik 2)).accept y w₂' else 0 := by simp
    _ = ∑ y : W, (if s 2 = y then μ s else 0) *
          proposeAccept (indepKernel (rmhOrig3CorruptedProposal prior lik w₀))
            (listenerOf (lik 2)).accept y w₂' := by
        refine sum_congr rfl fun y _ => by split_ifs <;> ring

lemma tvDist_rmhOrig3Step_ideal_le {prior : W → K} {lik : ℕ → W → K}
    (hl : ∀ i w, 0 < lik i w) (T : ℕ) (s : Fin 3 → W) :
    tvDist (rmhOrig3Step prior lik T s) (rmhOrig3IdealStep prior lik s) ≤
      tvDist ((groupExchange prior lik {0} {1} ^ T) (s 1)) (levelTarget prior lik 1) := by
  unfold tvDist
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  rw [sum_fin3]
  have hinner : ∀ p : Fin 2 → W,
      ∑ w₂' : W, |rmhOrig3Step prior lik T s (fin3Equiv.symm (p, w₂')) -
          rmhOrig3IdealStep prior lik s (fin3Equiv.symm (p, w₂'))| =
        if p 0 = s 0 then
          |(groupExchange prior lik {0} {1} ^ T) (s 1) (p 1) - levelTarget prior lik 1 (p 1)|
        else 0 := fun p => by
    have hterm : ∀ w₂' : W,
        |rmhOrig3Step prior lik T s (fin3Equiv.symm (p, w₂')) -
            rmhOrig3IdealStep prior lik s (fin3Equiv.symm (p, w₂'))| =
          (if p 0 = s 0 then
            |(groupExchange prior lik {0} {1} ^ T) (s 1) (p 1) - levelTarget prior lik 1 (p 1)|
          else 0) * ((mhReceiveProb (lik 2) (s 2) (p 0) w₂' +
            mhReceiveProb (lik 2) (s 2) (p 1) w₂') / 2) := fun w₂' => by
      simp only [rmhOrig3Step, rmhOrig3IdealStep, Matrix.of_apply, rmhOrig2Kernel_apply,
        fin3Equiv_symm_zero, fin3Equiv_symm_one, fin3Equiv_symm_two, fin3Equiv_symm_castSucc]
      change |(if p 0 = s 0 then 1 else 0) * (groupExchange prior lik {0} {1} ^ T) (s 1) (p 1) *
            ((mhReceiveProb (lik 2) (s 2) (p 0) w₂' +
              mhReceiveProb (lik 2) (s 2) (p 1) w₂') / 2) -
          (if p 0 = s 0 then 1 else 0) * levelTarget prior lik 1 (p 1) *
            ((mhReceiveProb (lik 2) (s 2) (p 0) w₂' +
              mhReceiveProb (lik 2) (s 2) (p 1) w₂') / 2)| = _
      by_cases hp0 : p 0 = s 0
      · simp only [hp0, ↓reduceIte, one_mul]
        rw [← sub_mul, abs_mul,
          abs_of_nonneg (div_nonneg (add_nonneg (mhReceiveProb_nonneg (hl 2) _ _ _)
            (mhReceiveProb_nonneg (hl 2) _ _ _)) zero_le_two)]
      · simp [hp0]
    simp only [hterm, ← mul_sum, ← sum_div, sum_add_distrib, sum_mhReceiveProb]
    ring
  simp only [hinner]
  rw [sum_fin2]
  have hcol : ∀ x₀ : W,
      ∑ x₁ : W, (if (fin2Equiv.symm (x₀, x₁)) 0 = s 0 then
        |(groupExchange prior lik {0} {1} ^ T) (s 1) ((fin2Equiv.symm (x₀, x₁)) 1) -
          levelTarget prior lik 1 ((fin2Equiv.symm (x₀, x₁)) 1)| else 0) =
      if x₀ = s 0 then
        ∑ x₁ : W, |(groupExchange prior lik {0} {1} ^ T) (s 1) x₁ - levelTarget prior lik 1 x₁|
      else 0 := fun x₀ => by
    by_cases hx : x₀ = s 0 <;> simp [hx]
  simp only [hcol, sum_ite_eq', mem_univ, ↓reduceIte, le_rfl]

/-- If `μ` is supported on `s 0 = w₀`, then so is `μ ᵥ* rmhOrig3Step T ^ t`. -/
lemma rmhOrig3Step_preserves_frozen (prior : W → K) (lik : ℕ → W → K) (T t : ℕ) (w₀ : W)
    {μ : (Fin 3 → W) → K} (hfrozen : ∀ s, s 0 ≠ w₀ → μ s = 0) :
    ∀ s', s' 0 ≠ w₀ → (μ ᵥ* rmhOrig3Step prior lik T ^ t) s' = 0 := by
  induction t with
  | zero => simpa using hfrozen
  | succ t ih =>
    intro s' hs'
    rw [pow_succ, ← vecMul_vecMul, vecMul_apply']
    refine sum_eq_zero fun s _ => ?_
    by_cases hs0 : s 0 = w₀
    · simp only [rmhOrig3Step, Matrix.of_apply, rmhOrig2Kernel_apply]
      have hne : s' 0 ≠ s 0 := by rw [hs0]; exact hs'
      change _ * ((if s' 0 = s 0 then 1 else 0) * _ * _) = 0
      simp [hne]
    · rw [ih s hs0, zero_mul]

/-- **Original Algorithm 3 at `N = 3`: agent `2` converges to the corrupted distribution.**
When agent `0` starts at `w₀`, even agent `2`'s marginal converges as `T → ∞` to
`rmhOrig3CorruptedAgent2 prior lik w₀`, not `levelTarget prior lik 2`. -/
theorem rmhOrig3_marginal2_tendsto_corrupted {prior : W → ℝ} {lik : ℕ → W → ℝ}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w) (w₀ : W)
    {μ : (Fin 3 → W) → ℝ} (hμ : IsPMF μ) (hfrozen : ∀ s, s 0 ≠ w₀ → μ s = 0) :
    Tendsto (fun T : ℕ => tvDist (agentMarginal 2 (μ ᵥ* rmhOrig3Kernel prior lik T))
      (rmhOrig3CorruptedAgent2 prior lik w₀)) atTop (𝓝 0) := by
  have hW : Nonempty W := ⟨w₀⟩
  set K₁ := groupExchange prior lik {0} {1}
  set q := rmhOrig3CorruptedProposal prior lik w₀
  set Kq := proposeAccept (indepKernel q) (listenerOf (lik 2)).accept
  set π₁ := levelTarget prior lik 1
  set πq := rmhOrig3CorruptedAgent2 prior lik w₀
  have hq_pmf : IsPMF q := rmhOrig3CorruptedProposal_isPMF hp hl w₀
  have hπ₁_pos : ∀ w, 0 < π₁ w := fun w =>
    posterior_pos (fun x => (hp x).le) (fun x => (groupLik_pos hp hl _ x).le) (hp w)
      (groupLik_pos hp hl _ w)
  have hq_pos : ∀ w, 0 < q w := fun w =>
    div_pos (add_pos_of_nonneg_of_pos ((pointMass_isPMF w₀).1 w) (hπ₁_pos w)) zero_lt_two
  have hK₁ : K₁ ∈ rowStochastic ℝ W := groupExchange_mem_rowStochastic hp hl {0} {1}
  have hKq : Kq ∈ rowStochastic ℝ W :=
    proposeAccept_mem_rowStochastic (indepKernel_mem_rowStochastic hq_pmf)
      (fun x y => (lt_min zero_lt_one (div_pos (hl 2 y) (hl 2 x))).le)
      (fun x y => min_le_left _ _)
  have hKq_pos : ∀ x y, 0 < Kq x y := fun x y =>
    proposeAccept_pos (fun _ z => (hq_pos z).le) (fun _ _ => min_le_left _ _)
      (hq_pos y) (lt_min zero_lt_one (div_pos (hl 2 y) (hl 2 x)))
  have hπq_pmf : IsPMF πq :=
    isPMF_normalize (fun w => mul_nonneg (hq_pos w).le (hl 2 w).le)
      (mass_pos_of_pos fun w => mul_pos (hq_pos w) (hl 2 w))
  have hπq_stat : IsStationary πq Kq := by
    have hrev : IsReversible (fun w => q w * lik 2 w) Kq := by
      refine proposeAccept_isReversible_of_flow fun x y => ?_
      simp only [indepKernel_apply, listenerOf]
      have hx := mul_min_one_div (hl 2 x).le (hl 2 y).le
      have hy := mul_min_one_div (hl 2 y).le (hl 2 x).le
      calc q x * lik 2 x * (q y * min 1 (lik 2 y / lik 2 x))
          = q x * q y * (lik 2 x * min 1 (lik 2 y / lik 2 x)) := by ring
        _ = q y * q x * (lik 2 y * min 1 (lik 2 x / lik 2 y)) := by
            rw [hx, hy, min_comm]; ring
        _ = q y * lik 2 y * (q x * min 1 (lik 2 x / lik 2 y)) := by ring
    exact (hrev.isStationary hKq).normalize
  obtain ⟨m₁, hm₁, hδ₁⟩ := exists_minorization_of_pos (groupExchange_pos hp hl {0} {1})
  obtain ⟨m₂, hm₂, hδ₂⟩ := exists_minorization_of_pos hKq_pos
  have hρ₁ : 0 ≤ 1 - ∑ y, m₁ y := sub_nonneg.2 (sum_minorization_le_one hK₁ hm₁)
  have hρ₂ : 0 ≤ 1 - ∑ y, m₂ y := sub_nonneg.2 (sum_minorization_le_one hKq hm₂)
  have hπ₁_pmf : IsPMF π₁ :=
    isPMF_posterior (fun w => (hp w).le) (fun w => (groupLik_pos hp hl _ w).le)
      (evidence_pos_of_pos hp (groupLik_pos hp hl _))
  have hπ₁_stat : IsStationary π₁ K₁ := by
    have h1 : ({0} : Finset ℕ) ∪ {1} = range 2 := by decide
    have hs := groupExchange_isStationary hp hl (by decide : Disjoint ({0} : Finset ℕ) {1})
    rw [h1] at hs; exact hs
  have hbound : ∀ T : ℕ,
      tvDist (agentMarginal 2 (μ ᵥ* rmhOrig3Kernel prior lik T)) πq ≤
        (1 - ∑ y, m₂ y) ^ T + (1 - ∑ y, m₁ y) ^ T / ∑ y, m₂ y := fun T => by
    set η : ℝ := (1 - ∑ y, m₁ y) ^ T
    have hη0 : 0 ≤ η := pow_nonneg hρ₁ T
    have hrow : ∀ s : Fin 3 → W,
        tvDist (rmhOrig3Step prior lik T s) (rmhOrig3IdealStep prior lik s) ≤ η := fun s => by
      have h1 := tvDist_rmhOrig3Step_ideal_le (prior := prior) hl T s
      have hpt : IsPMF (pointMass (K := ℝ) (s 1)) := pointMass_isPMF (s 1)
      have hpow : (pointMass (K := ℝ) (s 1) ᵥ* K₁ ^ T) = (K₁ ^ T) (s 1) := by
        funext y
        simp only [vecMul_apply', pointMass]
        calc ∑ x, (if x = s 1 then 1 else 0) * (K₁ ^ T) x y
            = ∑ x, if x = s 1 then (K₁ ^ T) x y else 0 := by
              refine sum_congr rfl fun x _ => by split_ifs <;> ring
          _ = (K₁ ^ T) (s 1) y := by simp
      have hcontr := tvDist_vecMul_pow_le hK₁ hm₁ hpt hπ₁_pmf hπ₁_stat T
      rw [hpow] at hcontr
      exact h1.trans hcontr
    have hpow_le : ∀ t : ℕ,
        tvDist (agentMarginal 2 (μ ᵥ* rmhOrig3Step prior lik T ^ t)) πq ≤
          (1 - ∑ y, m₂ y) ^ t * tvDist (agentMarginal 2 μ) πq +
            η * ∑ i ∈ range t, (1 - ∑ y, m₂ y) ^ i := fun t => by
      induction t with
      | zero => simp
      | succ t ih =>
        have hνt : IsPMF (μ ᵥ* rmhOrig3Step prior lik T ^ t) :=
          isPMF_vecMul_pow hμ (rmhOrig3Step_mem_rowStochastic hp hl T) t
        have hfzt := rmhOrig3Step_preserves_frozen prior lik T t w₀ hfrozen
        have hA : tvDist (agentMarginal 2 ((μ ᵥ* rmhOrig3Step prior lik T ^ t) ᵥ*
            rmhOrig3Step prior lik T))
            (agentMarginal 2 ((μ ᵥ* rmhOrig3Step prior lik T ^ t) ᵥ*
              rmhOrig3IdealStep prior lik)) ≤ η :=
          (tvDist_agentMarginal_le 2 _ _).trans (tvDist_vecMul_kernel_le hrow hνt)
        have hB : tvDist (agentMarginal 2 ((μ ᵥ* rmhOrig3Step prior lik T ^ t) ᵥ*
            rmhOrig3IdealStep prior lik)) πq ≤
            (1 - ∑ y, m₂ y) * tvDist (agentMarginal 2 (μ ᵥ* rmhOrig3Step prior lik T ^ t)) πq := by
          rw [agentMarginal2_rmhOrig3IdealStep_of_frozen hp hl w₀ hfzt]
          have hc := tvDist_vecMul_le hKq hm₂ (agentMarginal_isPMF 2 hνt) hπq_pmf
          rwa [hπq_stat] at hc
        have hs : tvDist (agentMarginal 2 (μ ᵥ* rmhOrig3Step prior lik T ^ (t + 1))) πq ≤
            η + (1 - ∑ y, m₂ y) *
              tvDist (agentMarginal 2 (μ ᵥ* rmhOrig3Step prior lik T ^ t)) πq := by
          rw [pow_succ, ← vecMul_vecMul]
          exact (tvDist_triangle _ _ _).trans (add_le_add hA hB)
        calc tvDist (agentMarginal 2 (μ ᵥ* rmhOrig3Step prior lik T ^ (t + 1))) πq
            ≤ η + (1 - ∑ y, m₂ y) * ((1 - ∑ y, m₂ y) ^ t * tvDist (agentMarginal 2 μ) πq +
                η * ∑ i ∈ range t, (1 - ∑ y, m₂ y) ^ i) :=
              hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hρ₂))
          _ = (1 - ∑ y, m₂ y) ^ (t + 1) * tvDist (agentMarginal 2 μ) πq +
                η * ∑ i ∈ range (t + 1), (1 - ∑ y, m₂ y) ^ i := by
              rw [sum_range_succ', mul_sum]
              simp only [pow_succ, pow_zero]
              rw [mul_add, mul_sum, mul_add, mul_sum]
              have : ∀ i, (1 - ∑ y, m₂ y) * (η * (1 - ∑ y, m₂ y) ^ i) =
                  η * ((1 - ∑ y, m₂ y) ^ i * (1 - ∑ y, m₂ y)) := fun i => by ring
              simp only [this]
              ring
    have hT := hpow_le T
    have h1 : (1 - ∑ y, m₂ y) ^ T * tvDist (agentMarginal 2 μ) πq ≤ (1 - ∑ y, m₂ y) ^ T :=
      mul_le_of_le_one_right (pow_nonneg hρ₂ T) (tvDist_le_one (agentMarginal_isPMF 2 hμ) hπq_pmf)
    have h2 : η * ∑ i ∈ range T, (1 - ∑ y, m₂ y) ^ i ≤ η / ∑ y, m₂ y := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (geom_sum_le_inv hKq hm₂ hδ₂ T) hη0
    show tvDist (agentMarginal 2 (μ ᵥ* rmhOrig3Step prior lik T ^ T)) πq ≤ _
    linarith
  have hlim1 : Tendsto (fun T : ℕ => (1 - ∑ y, m₂ y) ^ T) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ₂ (by linarith)
  have hlim2 : Tendsto (fun T : ℕ => (1 - ∑ y, m₁ y) ^ T / ∑ y, m₂ y) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₁ (by linarith)).div_const (∑ y, m₂ y)
  exact squeeze_zero (fun T => tvDist_nonneg _ _) hbound (by simpa using hlim1.add hlim2)

/-- **Original Algorithm 3 at `N = 3`: returned sign converges to the corrupted 3-way
mixture.**  When agent `0` starts at `w₀`, `rmhOrig3ReturnLaw` converges in total variation
as `T → ∞` to `(pointMass w₀ + levelTarget prior lik 1 + rmhOrig3CorruptedAgent2 w₀) / 3`. -/
theorem rmhOrig3_returnLaw_tendsto_corrupted {prior : W → ℝ} {lik : ℕ → W → ℝ}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w) (w₀ : W)
    {μ : (Fin 3 → W) → ℝ} (hμ : IsPMF μ) (hfrozen : ∀ s, s 0 ≠ w₀ → μ s = 0) :
    Tendsto (fun T : ℕ => tvDist (rmhOrig3ReturnLaw prior lik μ T)
      (rmhOrig3CorruptedReturn prior lik w₀)) atTop (𝓝 0) := by
  have hW : Nonempty W := ⟨w₀⟩
  have hm0 : agentMarginal 0 μ = pointMass w₀ := by
    funext w
    simp only [agentMarginal, pointMass]
    by_cases hw : w = w₀
    · subst hw
      have heq : ∑ s : Fin 3 → W, (if s 0 = w then μ s else 0) = ∑ s : Fin 3 → W, μ s := by
        refine sum_congr rfl fun s _ => ?_
        by_cases hs : s 0 = w
        · simp [hs]
        · simp [hs, hfrozen s hs]
      rw [heq, hμ.2]; simp
    · simp only [hw, ↓reduceIte]
      refine sum_eq_zero fun s _ => ?_
      by_cases hs : s 0 = w
      · simp only [hs, ↓reduceIte]
        exact hfrozen s (by rwa [hs])
      · simp [hs]
  have hbound : ∀ T : ℕ,
      tvDist (rmhOrig3ReturnLaw prior lik μ T) (rmhOrig3CorruptedReturn prior lik w₀) ≤
        (1 / 3 : ℝ) * tvDist (agentMarginal 1 (μ ᵥ* rmhOrig3Kernel prior lik T))
            (levelTarget prior lik 1) +
        (1 / 3 : ℝ) * tvDist (agentMarginal 2 (μ ᵥ* rmhOrig3Kernel prior lik T))
            (rmhOrig3CorruptedAgent2 prior lik w₀) := fun T => by
    unfold tvDist
    have hdiff : ∀ w,
        |rmhOrig3ReturnLaw prior lik μ T w - rmhOrig3CorruptedReturn prior lik w₀ w| ≤
          (1 / 3 : ℝ) * |agentMarginal 1 (μ ᵥ* rmhOrig3Kernel prior lik T) w -
              levelTarget prior lik 1 w| +
          (1 / 3 : ℝ) * |agentMarginal 2 (μ ᵥ* rmhOrig3Kernel prior lik T) w -
              rmhOrig3CorruptedAgent2 prior lik w₀ w| := fun w => by
      simp only [rmhOrig3ReturnLaw, uniformReturn, rmhOrig3CorruptedReturn, Fin.sum_univ_three,
        Nat.cast_ofNat]
      rw [rmhOrig3_marginal0_eq hp hl, hm0]
      have hsub :
          (pointMass w₀ w + agentMarginal 1 (μ ᵥ* rmhOrig3Kernel prior lik T) w +
              agentMarginal 2 (μ ᵥ* rmhOrig3Kernel prior lik T) w) / 3 -
            (pointMass w₀ w + levelTarget prior lik 1 w +
              rmhOrig3CorruptedAgent2 prior lik w₀ w) / 3 =
          (1 / 3 : ℝ) * (agentMarginal 1 (μ ᵥ* rmhOrig3Kernel prior lik T) w -
              levelTarget prior lik 1 w) +
          (1 / 3 : ℝ) * (agentMarginal 2 (μ ᵥ* rmhOrig3Kernel prior lik T) w -
              rmhOrig3CorruptedAgent2 prior lik w₀ w) := by ring
      rw [hsub]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hsum := sum_le_sum fun w (_ : w ∈ univ) => hdiff w
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
    linarith
  have h1 : Tendsto (fun T : ℕ => tvDist (agentMarginal 1 (μ ᵥ* rmhOrig3Kernel prior lik T))
      (levelTarget prior lik 1)) atTop (𝓝 0) := by
    have h1eq : ({0} : Finset ℕ) ∪ {1} = range 2 := by decide
    have hdisj : Disjoint ({0} : Finset ℕ) {1} := by decide
    have ht := tendsto_tvDist_groupExchange hp hl hdisj (agentMarginal_isPMF 1 hμ)
    rw [h1eq] at ht
    have hsq : Tendsto (fun T : ℕ => T * T) atTop atTop :=
      tendsto_atTop_mono (fun T => Nat.le_mul_self T) tendsto_id
    simpa only [rmhOrig3_marginal1_eq, levelTarget_eq_normalize_groupWeight, Function.comp_def] using ht.comp hsq
  have h2 := rmhOrig3_marginal2_tendsto_corrupted hp hl w₀ hμ hfrozen
  have hlim : Tendsto (fun T : ℕ =>
      (1 / 3 : ℝ) * tvDist (agentMarginal 1 (μ ᵥ* rmhOrig3Kernel prior lik T))
          (levelTarget prior lik 1) +
      (1 / 3 : ℝ) * tvDist (agentMarginal 2 (μ ᵥ* rmhOrig3Kernel prior lik T))
          (rmhOrig3CorruptedAgent2 prior lik w₀)) atTop (𝓝 0) := by
    simpa using (h1.const_mul (1 / 3 : ℝ)).add (h2.const_mul (1 / 3 : ℝ))
  exact squeeze_zero (fun T => tvDist_nonneg _ _) hbound hlim

end SymbolEmergence
