/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Distributed.Recursive

/-!
# Deceptive Recursive Metropolis–Hastings Naming Game (Deceptive RMHNG)

In the honest recursive naming game (`Distributed/Recursive.lean`), every speaking agent
or group utters an exact (or finite-`T` approximate) sample from its own posterior, and
every listener applies its true likelihood ratio.  That honesty assumption is implicit in
the standard MHNG and RMHNG literature.

This module formalizes what happens when agents can **deceive** by distorting the uttered
proposal distribution, and analyzes a **trust-weighted** (damped) MH acceptance defense:

1. **Single deceptive exchange** (`deceptiveExchange`): a speaker utters from an
   arbitrary distribution `q` instead of the honest group posterior, while a listening
   group `t` applies its honest unanimous MH rule.
   * `deceptiveExchange_isReversible`, `deceptiveExchange_isStationary`: the chain is
     reversible and stationary for the *distorted* target `normalize (fun w => q w * groupLik lik t w)`.
   * `deceptiveExchange_stationary_eq_true_iff`: under positivity, the true collective
     posterior `normalize (groupWeight prior lik (s ∪ t))` is stationary for the deceptive
     exchange *if and only if* `q` equals the honest speaker posterior
     `normalize (groupWeight prior lik s)`.  Any non-trivial lie strictly corrupts the
     stationary law.

2. **Deceptive recursive naming game** (`deceptiveRecursiveLaw`): at each level `k`, a
   deception operator `corrupt k : (W → K) → (W → K)` (for instance, `mixDeception`, which
   mixes the honest output with a fabricated distribution `fake` at rate `ε ∈ [0, 1]`)
   distorts the uttered distribution before passing it up to level `k + 1`.
   * `deceptiveRecursive_honest_eq`: with `corrupt k = id`, this reduces identically to
     `recursiveLaw`.
   * `deceptiveRecursive_error_le`: if each level's deception perturbs the distribution by
     at most `ε k` in total variation distance and the exact chains have Doeblin
     minorization mass `≥ δ ∈ (0, 1]`, then at depth `d` with `T` inner steps per level:
       `tvDist (deceptiveRecursiveLaw … T d) (levelTarget … d) ≤`
       `(1 - δ) ^ T * ∑ j < d, (1 / δ) ^ j + ∑ j ≤ d, ε j * (1 / δ) ^ (d - j)`.
     Deception injected at lower levels is amplified geometrically by `(1 / δ) ^ (d - j)`
     and does *not* vanish as `T → ∞`.

3. **Trust-weighted MH acceptance** (`trustAccept`): scaling a listener's acceptance
   probability by a trust weight `τ ∈ [0, 1]`.
   * `proposeAccept_trustAccept_eq_lazy`: `proposeAccept Q (trustAccept τ a)` equals the
     lazy kernel `(1 - τ) • 1 + τ • proposeAccept Q a`.
   * `trustAccept_isReversible`: scaling by `τ` preserves detailed balance for the exact
     same target (no bias against honest speakers).
   * `tvDist_proposeAccept_trustAccept_indep_le`: per-step row perturbation from a
     deceptive proposal `q'` vs honest `q` is linearly damped to at most `τ * tvDist q q'`.
   * `trustAccept_zero_immune`: at `τ = 0` (complete distrust / isolation), the listener
     retains its initial law `ν₀` identically, achieving complete immunity at the cost of
     receiving zero information.
-/

namespace SymbolEmergence

open Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {ι : Type*}

/-! ### 1. Single deceptive exchange -/

/-- A deceptive exchange: the speaker utters from an arbitrary (possibly fabricated)
distribution `q`, while the listening group `t` applies its honest unanimous MH rule. -/
def deceptiveExchange (q : W → K) (lik : ι → W → K) (t : Finset ι) : Matrix W W K :=
  proposeAccept (indepKernel q) (unanimousListener lik t).accept

/-- The deceptive exchange is stochastic whenever `q` is a PMF and the listeners'
likelihoods are positive. -/
theorem deceptiveExchange_mem_rowStochastic {q : W → K} {lik : ι → W → K}
    (hq : IsPMF q) (hl : ∀ i w, 0 < lik i w) (t : Finset ι) :
    deceptiveExchange q lik t ∈ rowStochastic K W :=
  proposeAccept_mem_rowStochastic (indepKernel_mem_rowStochastic hq)
    (fun w w' => (prod_pos fun j _ => lt_min zero_lt_one (div_pos (hl j w') (hl j w))).le)
    (unanimous_accept_le_one hl t)

/-- **Detailed balance for the distorted target.**  When a deceptive speaker utters from
`q` and listeners `t` accept honestly, the chain satisfies detailed balance for the
distorted weight `w ↦ q w * groupLik lik t w`. -/
theorem deceptiveExchange_isReversible {q : W → K} {lik : ι → W → K}
    (hl : ∀ i w, 0 ≤ lik i w) (t : Finset ι) :
    IsReversible (fun w => q w * groupLik lik t w) (deceptiveExchange q lik t) := by
  refine proposeAccept_isReversible_of_flow fun w w' => ?_
  have hw := groupLik_mul_accept (t := t) hl w w'
  have hw' := groupLik_mul_accept (t := t) hl w' w
  have hsymm : ∏ j ∈ t, min (lik j w') (lik j w) = ∏ j ∈ t, min (lik j w) (lik j w') :=
    prod_congr rfl fun j _ => min_comm _ _
  simp only [indepKernel_apply]
  calc q w * groupLik lik t w * (q w' * (unanimousListener lik t).accept w w')
      = q w * q w' * (groupLik lik t w * (unanimousListener lik t).accept w w') := by ring
    _ = q w' * q w * (groupLik lik t w' * (unanimousListener lik t).accept w' w) := by
        rw [hw, hw', hsymm]; ring
    _ = q w' * groupLik lik t w' * (q w * (unanimousListener lik t).accept w' w) := by ring

/-- **Stationary distribution under deception.**  When `q` is a positive PMF and
listeners' likelihoods are positive, the deceptive exchange has
`normalize (fun w => q w * groupLik lik t w)` as its stationary distribution. -/
theorem deceptiveExchange_isStationary {q : W → K} {lik : ι → W → K}
    (hq : IsPMF q) (hl : ∀ i w, 0 < lik i w) (t : Finset ι) :
    IsStationary (normalize fun w => q w * groupLik lik t w) (deceptiveExchange q lik t) :=
  ((deceptiveExchange_isReversible (fun i w => (hl i w).le) t).isStationary
    (deceptiveExchange_mem_rowStochastic hq hl t)).normalize

/-- Every entry of the deceptive exchange is strictly positive when `q` and `lik` are
strictly positive. -/
theorem deceptiveExchange_pos {q : W → K} {lik : ι → W → K}
    (hqpos : ∀ w, 0 < q w) (hl : ∀ i w, 0 < lik i w) (t : Finset ι) (w w' : W) :
    0 < deceptiveExchange q lik t w w' :=
  proposeAccept_pos (fun _ y => (hqpos y).le) (unanimous_accept_le_one hl t) (hqpos w')
    (prod_pos fun j _ => lt_min zero_lt_one (div_pos (hl j w') (hl j w)))

/-- Two positive PMFs that yield the same normalized product with a positive weight `g`
must be equal. -/
lemma eq_of_normalize_mul_eq {p q g : W → K} (hp : IsPMF p) (hq : IsPMF q)
    (hg : ∀ w, 0 < g w)
    (h : normalize (fun w => p w * g w) = normalize (fun w => q w * g w)) :
    p = q := by
  have hmass_p : 0 < ∑ w, p w * g w := by
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, 0 < p w₀ := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ w, p w = 0 := sum_eq_zero fun w _ => le_antisymm (hnone w) (hp.1 w)
      linarith [hp.2]
    exact sum_pos' (fun w _ => mul_nonneg (hp.1 w) (hg w).le) ⟨w₀, mem_univ _, mul_pos hw₀ (hg w₀)⟩
  have hmass_q : 0 < ∑ w, q w * g w := by
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, 0 < q w₀ := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ w, q w = 0 := sum_eq_zero fun w _ => le_antisymm (hnone w) (hq.1 w)
      linarith [hq.2]
    exact sum_pos' (fun w _ => mul_nonneg (hq.1 w) (hg w).le) ⟨w₀, mem_univ _, mul_pos hw₀ (hg w₀)⟩
  set c : K := (∑ w, p w * g w) / (∑ w, q w * g w)
  have hscale : ∀ w, p w = c * q w := fun w => by
    have hw := congr_fun h w
    simp only [normalize, mass] at hw
    have hmul : p w * g w / (∑ x, p x * g x) = q w * g w / (∑ x, q x * g x) := hw
    have h1 : p w * g w = c * (q w * g w) := by
      have := (div_eq_iff hmass_p.ne').1 hmul
      calc p w * g w = q w * g w / (∑ x, q x * g x) * (∑ x, p x * g x) := this
        _ = c * (q w * g w) := by simp only [c]; ring
    exact mul_right_cancel₀ (hg w).ne' (by linarith)
  have hc : c = 1 := by
    have hsum : ∑ w, p w = c * ∑ w, q w := by
      rw [mul_sum]
      exact sum_congr rfl fun w _ => hscale w
    rw [hp.2, hq.2, mul_one] at hsum
    exact hsum.symm
  funext w
  rw [hscale w, hc, one_mul]

/-- **Honesty is necessary and sufficient for exactness.**  Under positivity, the true
collective posterior of `s ∪ t` is stationary for `deceptiveExchange q lik t` if and only
if `q` equals the honest speaker posterior `normalize (groupWeight prior lik s)`. -/
theorem deceptiveExchange_stationary_eq_true_iff [DecidableEq ι]
    {prior q : W → K} {lik : ι → W → K} {s t : Finset ι}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w)
    (hq : IsPMF q) (hqpos : ∀ w, 0 < q w) (hst : Disjoint s t) :
    IsStationary (normalize (groupWeight prior lik (s ∪ t))) (deceptiveExchange q lik t) ↔
      q = normalize (groupWeight prior lik s) := by
  have := hq.nonempty
  constructor
  · intro hstat_true
    have hstat_dist := deceptiveExchange_isStationary hq hl t
    obtain ⟨m, hm, hmpos⟩ := exists_minorization_of_pos (deceptiveExchange_pos hqpos hl t)
    have hP := deceptiveExchange_mem_rowStochastic hq hl t
    have hpi_true : IsPMF (normalize (groupWeight prior lik (s ∪ t))) :=
      isPMF_normalize (fun w => (groupWeight_pos hp hl (s ∪ t) w).le)
        (mass_pos_of_pos (groupWeight_pos hp hl (s ∪ t)))
    have hpi_dist : IsPMF (normalize fun w => q w * groupLik lik t w) :=
      isPMF_normalize (fun w => mul_nonneg (hqpos w).le (groupLik_pos hp hl t w).le)
        (mass_pos_of_pos fun w => mul_pos (hqpos w) (groupLik_pos hp hl t w))
    have heq : normalize (fun w => q w * groupLik lik t w) =
        normalize (groupWeight prior lik (s ∪ t)) :=
      hstat_dist.unique_of_minorization hP hm hmpos hpi_dist hpi_true hstat_true
    have hhonest : IsPMF (normalize (groupWeight prior lik s)) :=
      isPMF_normalize (fun w => (groupWeight_pos hp hl s w).le)
        (mass_pos_of_pos (groupWeight_pos hp hl s))
    have hrewrite : normalize (groupWeight prior lik (s ∪ t)) =
        normalize (fun w => normalize (groupWeight prior lik s) w * groupLik lik t w) := by
      have hZ : 0 < ∑ x, groupWeight prior lik s x :=
        mass_pos_of_pos (groupWeight_pos hp hl s)
      have hfn : (fun w => normalize (groupWeight prior lik s) w * groupLik lik t w) =
          fun w => (1 / ∑ x, groupWeight prior lik s x) * groupWeight prior lik (s ∪ t) w := by
        funext w
        simp only [normalize, mass, groupWeight, groupLik, prod_union hst]
        ring
      rw [hfn, normalize_const_mul (one_div_ne_zero hZ.ne')]
    rw [hrewrite] at heq
    exact eq_of_normalize_mul_eq hq hhonest (groupLik_pos hp hl t) heq
  · rintro rfl
    have heq : deceptiveExchange (normalize (groupWeight prior lik s)) lik t =
        groupExchange prior lik s t := rfl
    rw [heq]
    exact groupExchange_isStationary hp hl hst

/-! ### 2. Deceptive Recursive MHNG -/

/-- Mixture deception: with probability `1 - ε` utter honestly from `ν`, and with
probability `ε` utter from a fabricated distribution `fake`. -/
def mixDeception (ε : K) (fake ν : W → K) : W → K :=
  fun w => (1 - ε) * ν w + ε * fake w

lemma mixDeception_isPMF {ε : K} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {fake ν : W → K}
    (hfake : IsPMF fake) (hν : IsPMF ν) : IsPMF (mixDeception ε fake ν) := by
  refine ⟨fun w => add_nonneg (mul_nonneg (sub_nonneg.2 hε1) (hν.1 w))
      (mul_nonneg hε0 (hfake.1 w)), ?_⟩
  simp only [mixDeception, sum_add_distrib, ← mul_sum, hν.2, hfake.2]
  ring

/-- Mixture deception at rate `ε ≥ 0` perturbs any distribution by at most `ε` in
total variation distance. -/
theorem tvDist_mixDeception_le {ε : K} (hε0 : 0 ≤ ε) {fake ν : W → K}
    (hfake : IsPMF fake) (hν : IsPMF ν) :
    tvDist (mixDeception ε fake ν) ν ≤ ε := by
  have hsub : ∀ w, mixDeception ε fake ν w - ν w = ε * (fake w - ν w) := fun w => by
    simp only [mixDeception]; ring
  have htv : tvDist (mixDeception ε fake ν) ν = ε * tvDist fake ν := by
    unfold tvDist
    simp only [hsub, abs_mul, abs_of_nonneg hε0, ← mul_sum, mul_div_assoc]
  rw [htv]
  exact mul_le_of_le_one_right hε0 (tvDist_le_one hfake hν)

/-- General deceptive nested sampler: at level `0` agent `0`'s output is passed through
`corrupt 0`; at level `k + 1` the inner chain runs `T` steps proposing the (possibly
deceptive) output of level `k` and its output is passed through `corrupt (k + 1)`. -/
def deceptiveNestedLaw (target : ℕ → W → K) (a : ℕ → W → W → K)
    (corrupt : ℕ → (W → K) → (W → K)) (ν₀ : W → K) (T : ℕ) : ℕ → W → K
  | 0 => corrupt 0 (target 0)
  | k + 1 =>
      corrupt (k + 1)
        (ν₀ ᵥ* proposeAccept (indepKernel (deceptiveNestedLaw target a corrupt ν₀ T k)) (a k) ^ T)

/-- Deceptive simplified recursive MHNG: `deceptiveNestedLaw` instantiated with
`levelTarget` and single-listener acceptance. -/
def deceptiveRecursiveLaw (prior : W → K) (lik : ℕ → W → K)
    (corrupt : ℕ → (W → K) → (W → K)) (ν₀ : W → K) (T : ℕ) : ℕ → W → K :=
  deceptiveNestedLaw (levelTarget prior lik)
    (fun k => (unanimousListener lik {k + 1}).accept) corrupt ν₀ T

/-- When no agent deceives (`corrupt k = id`), `deceptiveRecursiveLaw` reduces
identically to the honest `recursiveLaw`. -/
theorem deceptiveRecursive_honest_eq (prior : W → K) (lik : ℕ → W → K) (ν₀ : W → K) (T d : ℕ) :
    deceptiveRecursiveLaw prior lik (fun _ => id) ν₀ T d = recursiveLaw prior lik ν₀ T d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [deceptiveRecursiveLaw, deceptiveNestedLaw, recursiveLaw, nestedLaw, id_eq] at ih ⊢
    rw [ih]

lemma isPMF_deceptiveNestedLaw {target : ℕ → W → K} {a : ℕ → W → W → K}
    {corrupt : ℕ → (W → K) → (W → K)} {ν₀ : W → K}
    (htarget : ∀ k, IsPMF (target k)) (ha0 : ∀ k x y, 0 ≤ a k x y)
    (ha1 : ∀ k x y, a k x y ≤ 1) (hν₀ : IsPMF ν₀)
    (hcorrupt : ∀ k ν, IsPMF ν → IsPMF (corrupt k ν)) (T k : ℕ) :
    IsPMF (deceptiveNestedLaw target a corrupt ν₀ T k) := by
  induction k with
  | zero => exact hcorrupt 0 _ (htarget 0)
  | succ k ih =>
    exact hcorrupt (k + 1) _ (isPMF_vecMul_pow hν₀
      (proposeAccept_mem_rowStochastic (indepKernel_mem_rowStochastic ih) (ha0 k) (ha1 k)) T)

/-- **Recursive corruption-amplification bound.**  If each level `k` has deception
perturbation at most `ε k` in total variation distance and the exact chains have Doeblin
minorization mass at least `δ ∈ (0, 1]`, then at depth `d` with `T` inner steps:

  `tvDist (deceptiveNestedLaw … T d) (target d) ≤`
    `(1 - δ) ^ T * ∑ j < d, (1 / δ) ^ j + ∑ j ≤ d, ε j * (1 / δ) ^ (d - j)`.

The first term is the finite-`T` mixing error (vanishing as `T → ∞`); the second term is
the amplified deception error, where a lie at level `j` is multiplied by `(1 / δ) ^ (d - j)`. -/
theorem deceptiveNested_error_le {target : ℕ → W → K} {a : ℕ → W → W → K}
    {corrupt : ℕ → (W → K) → (W → K)} {ν₀ : W → K} {δ : K} {ε : ℕ → K}
    (htarget : ∀ k, IsPMF (target k)) (ha0 : ∀ k x y, 0 ≤ a k x y)
    (ha1 : ∀ k x y, a k x y ≤ 1) (hν₀ : IsPMF ν₀)
    (hcorrupt_pmf : ∀ k ν, IsPMF ν → IsPMF (corrupt k ν))
    (hcorrupt_tv : ∀ k ν, IsPMF ν → tvDist (corrupt k ν) ν ≤ ε k)
    (hε0 : ∀ k, 0 ≤ ε k)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (T d : ℕ)
    (hmin : ∀ k < d, ∃ m : W → K,
      (∀ x y, m y ≤ proposeAccept (indepKernel (target k)) (a k) x y) ∧ δ ≤ ∑ y, m y)
    (hstat : ∀ k < d, IsStationary (target (k + 1))
      (proposeAccept (indepKernel (target k)) (a k))) :
    tvDist (deceptiveNestedLaw target a corrupt ν₀ T d) (target d) ≤
      (1 - δ) ^ T * ∑ j ∈ range d, (1 / δ) ^ j +
        ∑ j ∈ range (d + 1), ε j * (1 / δ) ^ (d - j) := by
  have := hν₀.nonempty
  induction d with
  | zero =>
    simp only [deceptiveNestedLaw, range_zero, sum_empty, mul_zero, zero_add, range_one,
      sum_singleton, Nat.sub_self, pow_zero, mul_one]
    exact hcorrupt_tv 0 (target 0) (htarget 0)
  | succ d ih =>
    have ih := ih (fun k hk => hmin k (Nat.lt_succ_of_lt hk))
      (fun k hk => hstat k (Nat.lt_succ_of_lt hk))
    obtain ⟨m, hm, hmδ⟩ := hmin d (Nat.lt_succ_self d)
    have hmpos : 0 < ∑ y, m y := lt_of_lt_of_le hδ hmδ
    have hP := proposeAccept_mem_rowStochastic
      (indepKernel_mem_rowStochastic (htarget d)) (ha0 d) (ha1 d)
    have hm1 : ∑ y, m y ≤ 1 := sum_minorization_le_one hP hm
    have hlaw_pmf := isPMF_deceptiveNestedLaw htarget ha0 ha1 hν₀ hcorrupt_pmf T d
    set raw : W → K :=
      ν₀ ᵥ* proposeAccept (indepKernel (deceptiveNestedLaw target a corrupt ν₀ T d)) (a d) ^ T
    have hraw_pmf : IsPMF raw := isPMF_vecMul_pow hν₀
      (proposeAccept_mem_rowStochastic (indepKernel_mem_rowStochastic hlaw_pmf) (ha0 d) (ha1 d)) T
    have hstep : tvDist raw (target (d + 1)) ≤
        (1 - ∑ y, m y) ^ T +
          tvDist (target d) (deceptiveNestedLaw target a corrupt ν₀ T d) / ∑ y, m y :=
      tvDist_approx_proposal_le (htarget d) hlaw_pmf (ha0 d) (ha1 d) hm hmpos (htarget (d + 1))
        (hstat d (Nat.lt_succ_self d)) hν₀ T
    have h1 : (1 - ∑ y, m y) ^ T ≤ (1 - δ) ^ T :=
      pow_le_pow_left₀ (sub_nonneg.2 hm1) (by linarith) T
    have hρT : 0 ≤ (1 - δ) ^ T := pow_nonneg (sub_nonneg.2 hδ1) T
    have hinv_nonneg : 0 ≤ 1 / δ := one_div_nonneg.2 hδ.le
    have hih_nonneg : 0 ≤ (1 - δ) ^ T * ∑ j ∈ range d, (1 / δ) ^ j +
        ∑ j ∈ range (d + 1), ε j * (1 / δ) ^ (d - j) :=
      add_nonneg
        (mul_nonneg hρT (sum_nonneg fun j _ => pow_nonneg hinv_nonneg j))
        (sum_nonneg fun j _ => mul_nonneg (hε0 j) (pow_nonneg hinv_nonneg _))
    have h2 : tvDist (target d) (deceptiveNestedLaw target a corrupt ν₀ T d) / ∑ y, m y ≤
        ((1 - δ) ^ T * ∑ j ∈ range d, (1 / δ) ^ j +
          ∑ j ∈ range (d + 1), ε j * (1 / δ) ^ (d - j)) * (1 / δ) := by
      rw [tvDist_comm, div_eq_mul_one_div]
      exact mul_le_mul ih (one_div_le_one_div_of_le hδ hmδ)
        (one_div_nonneg.2 hmpos.le) hih_nonneg
    have htri : tvDist (corrupt (d + 1) raw) (target (d + 1)) ≤
        tvDist (corrupt (d + 1) raw) raw + tvDist raw (target (d + 1)) :=
      tvDist_triangle _ _ _
    have htop : tvDist (corrupt (d + 1) raw) raw ≤ ε (d + 1) :=
      hcorrupt_tv (d + 1) raw hraw_pmf
    have hsum_mix : (1 - δ) ^ T + ((1 - δ) ^ T * ∑ j ∈ range d, (1 / δ) ^ j) * (1 / δ) =
        (1 - δ) ^ T * ∑ j ∈ range (d + 1), (1 / δ) ^ j := by
      rw [sum_range_succ']
      simp only [pow_succ, pow_zero]
      rw [← sum_mul]
      ring
    have hsum_eps : ε (d + 1) + (∑ j ∈ range (d + 1), ε j * (1 / δ) ^ (d - j)) * (1 / δ) =
        ∑ j ∈ range (d + 2), ε j * (1 / δ) ^ (d + 1 - j) := by
      symm
      rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
      congr 1
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have hjle : j ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have hsub : d + 1 - j = (d - j) + 1 := Nat.sub_add_comm hjle
      rw [hsub, pow_succ]
      ring
    show tvDist (corrupt (d + 1) raw) (target (d + 1)) ≤ _
    calc tvDist (corrupt (d + 1) raw) (target (d + 1))
        ≤ ε (d + 1) + ((1 - δ) ^ T +
            ((1 - δ) ^ T * ∑ j ∈ range d, (1 / δ) ^ j +
              ∑ j ∈ range (d + 1), ε j * (1 / δ) ^ (d - j)) * (1 / δ)) := by
          linarith
      _ = ((1 - δ) ^ T + ((1 - δ) ^ T * ∑ j ∈ range d, (1 / δ) ^ j) * (1 / δ)) +
            (ε (d + 1) + (∑ j ∈ range (d + 1), ε j * (1 / δ) ^ (d - j)) * (1 / δ)) := by
          ring
      _ = (1 - δ) ^ T * ∑ j ∈ range (d + 1), (1 / δ) ^ j +
            ∑ j ∈ range (d + 2), ε j * (1 / δ) ^ (d + 1 - j) := by
          rw [hsum_mix, hsum_eps]

/-- **Deceptive RMHNG error bound over `ℝ`.**  For positive prior and likelihoods, there
exists `δ ∈ (0, 1]` such that for every `T`, the total variation distance between the
deceptive recursive naming game's output and the true collective posterior is bounded by
the mixing error plus the amplified deception error. -/
theorem deceptiveRecursiveNamingGame_error_le {prior : W → ℝ} {lik : ℕ → W → ℝ}
    {corrupt : ℕ → (W → ℝ) → (W → ℝ)} {ε : ℕ → ℝ}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w)
    {ν₀ : W → ℝ} (hν₀ : IsPMF ν₀)
    (hcorrupt_pmf : ∀ k ν, IsPMF ν → IsPMF (corrupt k ν))
    (hcorrupt_tv : ∀ k ν, IsPMF ν → tvDist (corrupt k ν) ν ≤ ε k)
    (hε0 : ∀ k, 0 ≤ ε k) (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ T : ℕ,
      tvDist (deceptiveRecursiveLaw prior lik corrupt ν₀ T d) (levelTarget prior lik d) ≤
        (1 - δ) ^ T * ∑ j ∈ range d, (1 / δ) ^ j +
          ∑ j ∈ range (d + 1), ε j * (1 / δ) ^ (d - j) := by
  have := hν₀.nonempty
  have hmin : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k < d, ∃ m : W → ℝ,
      (∀ x y, m y ≤ proposeAccept (indepKernel (levelTarget prior lik k))
        (unanimousListener lik {k + 1}).accept x y) ∧ δ ≤ ∑ y, m y := by
    induction d with
    | zero => exact ⟨1, one_pos, le_rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ d ih =>
      obtain ⟨δ, hδ, hδ1, h⟩ := ih
      obtain ⟨m, hm, hm'⟩ := exists_minorization_of_pos
        (groupExchange_pos hp hl (range (d + 1)) {d + 1})
      refine ⟨min δ (∑ y, m y), lt_min hδ hm', (min_le_left _ _).trans hδ1, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · obtain ⟨m', hm1, hm2⟩ := h k hk
        exact ⟨m', hm1, (min_le_left _ _).trans hm2⟩
      · exact ⟨m, hm, min_le_right _ _⟩
  obtain ⟨δ, hδ, hδ1, hmin⟩ := hmin
  refine ⟨δ, hδ, hδ1, fun T => ?_⟩
  refine deceptiveNested_error_le (target := levelTarget prior lik)
    (fun k => isPMF_posterior (fun w => (hp w).le) (fun w => (groupLik_pos hp hl _ w).le)
      (evidence_pos_of_pos hp (groupLik_pos hp hl _)))
    (fun k x y => (unanimous_accept_pos hp hl {k + 1} x y).le)
    (fun k => unanimous_accept_le_one hl {k + 1})
    hν₀ hcorrupt_pmf hcorrupt_tv hε0 hδ hδ1 T d hmin fun k _ => ?_
  rw [proposeAccept_level, levelTarget_succ]
  exact groupExchange_isStationary hp hl (by simp)

/-! ### 3. Trust-weighted (damped) MH acceptance -/

/-- Trust-weighted acceptance rule: scale a listener's acceptance probability by a trust
weight `τ ∈ [0, 1]`. -/
def trustAccept (τ : K) (a : W → W → K) : W → W → K :=
  fun x y => τ * a x y

/-- **Trust weighting is a lazy kernel.**  Scaling acceptance probabilities by `τ`
produces the convex combination `(1 - τ) • 1 + τ • proposeAccept Q a`. -/
theorem proposeAccept_trustAccept_eq_lazy {Q : Matrix W W K} (hQ : Q ∈ rowStochastic K W)
    (τ : K) (a : W → W → K) :
    proposeAccept Q (trustAccept τ a) = (1 - τ) • (1 : Matrix W W K) + τ • proposeAccept Q a := by
  ext x y
  simp only [proposeAccept_apply, trustAccept, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, mul_one]
    have hsumQ : ∑ z, Q x z = 1 := sum_row_of_mem_rowStochastic hQ x
    have hsplit : ∑ z, Q x z * (1 - τ * a x z) =
        (1 - τ) * ∑ z, Q x z + τ * ∑ z, Q x z * (1 - a x z) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun z _ => by ring
    rw [hsplit, hsumQ]
    ring
  · simp only [hxy, ↓reduceIte, mul_zero, add_zero, zero_add]
    ring

/-- **Trust weighting preserves detailed balance.**  If `proposeAccept Q a` is reversible
for `π`, then so is `proposeAccept Q (trustAccept τ a)` for any `τ`. -/
theorem trustAccept_isReversible {π : W → K} {Q : Matrix W W K} {a : W → W → K}
    (h : IsReversible π (proposeAccept Q a)) (τ : K) :
    IsReversible π (proposeAccept Q (trustAccept τ a)) := by
  refine proposeAccept_isReversible_of_flow fun x y => ?_
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hflow := h x y
    rw [proposeAccept_apply_of_ne Q a hxy, proposeAccept_apply_of_ne Q a (Ne.symm hxy)] at hflow
    simp only [trustAccept]
    calc π x * (Q x y * (τ * a x y)) = τ * (π x * (Q x y * a x y)) := by ring
      _ = τ * (π y * (Q y x * a y x)) := by rw [hflow]
      _ = π y * (Q y x * (τ * a y x)) := by ring

/-- **Linear damping of per-step deception.**  With trust weight `τ ∈ [0, 1]`, replacing
proposal `q` by a deceptive proposal `q'` perturbs each row of the kernel by at most
`τ * tvDist q q'`. -/
theorem tvDist_proposeAccept_trustAccept_indep_le {q q' : W → K} {a : W → W → K} {τ : K}
    (hτ0 : 0 ≤ τ) (hq : IsPMF q) (hq' : IsPMF q')
    (h0 : ∀ x y, 0 ≤ a x y) (h1 : ∀ x y, a x y ≤ 1) (x : W) :
    tvDist (proposeAccept (indepKernel q) (trustAccept τ a) x)
      (proposeAccept (indepKernel q') (trustAccept τ a) x) ≤ τ * tvDist q q' := by
  have hL := proposeAccept_trustAccept_eq_lazy (indepKernel_mem_rowStochastic hq) τ a
  have hR := proposeAccept_trustAccept_eq_lazy (indepKernel_mem_rowStochastic hq') τ a
  have hdiff : ∀ y,
      proposeAccept (indepKernel q) (trustAccept τ a) x y -
        proposeAccept (indepKernel q') (trustAccept τ a) x y =
      τ * (proposeAccept (indepKernel q) a x y - proposeAccept (indepKernel q') a x y) := fun y => by
    rw [hL, hR]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hscale :
      tvDist (proposeAccept (indepKernel q) (trustAccept τ a) x)
        (proposeAccept (indepKernel q') (trustAccept τ a) x) =
      τ * tvDist (proposeAccept (indepKernel q) a x) (proposeAccept (indepKernel q') a x) := by
    unfold tvDist
    simp only [hdiff, abs_mul, abs_of_nonneg hτ0, ← mul_sum, mul_div_assoc]
  rw [hscale]
  exact mul_le_mul_of_nonneg_left (tvDist_proposeAccept_indep_le h0 h1 x) hτ0

/-- **Complete immunity at zero trust.**  When `τ = 0`, the listener ignores every
proposal and retains its initial distribution `ν₀` identically for any number of steps `T`. -/
theorem trustAccept_zero_immune {Q : Matrix W W K} (hQ : Q ∈ rowStochastic K W)
    (a : W → W → K) (ν₀ : W → K) (T : ℕ) :
    ν₀ ᵥ* proposeAccept Q (trustAccept 0 a) ^ T = ν₀ := by
  rw [proposeAccept_trustAccept_eq_lazy hQ 0 a]
  simp only [sub_zero, one_smul, zero_smul, add_zero, one_pow, vecMul_one]

end SymbolEmergence
