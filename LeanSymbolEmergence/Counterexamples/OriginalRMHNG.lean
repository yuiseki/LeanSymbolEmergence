import LeanSymbolEmergence.Distributed.OriginalRMHNG

/-!
# Counterexamples to Theorem 1 of Original RMHNG (Inukai et al., 2023) and Non-Vacuity Witnesses

Machine-checked rational (`ℚ`) and real (`ℝ`) counterexamples showing that Algorithm 3 of
Inukai et al. (2023, arXiv:2305.19761v1), taken verbatim with
`j ← rand({1 : n + 1}); return A^j.w_d`, fails Theorem 1 already at `N = 2` and fails even
for the outermost listener `A^3` alone at `N = 3`.

All counterexample numbers are verified over `ℚ` by exact arithmetic (`norm_num`), and the
asymptotic refutations (`¬ Tendsto … (𝓝 0)`) are proved over `ℝ` from the general limit
theorems in `LeanSymbolEmergence.Distributed.OriginalRMHNG`.

We also instantiate the minimal fix (`return A^{n+1}.w_d`, replacing only lines 10–11 of
Algorithm 3 while retaining internal state on `Fin N → W`) on the exact same model and
initial state, confirming non-vacuity and convergence to the true posteriors (`4/5` at
`N = 2`, `8/9` at `N = 3`).
-/

open Finset Filter Topology
open scoped Matrix

namespace SymbolEmergence

namespace OriginalRMHNGCounterexample

/-! ### Shared Concrete Model over Any Ordered Field `K` -/

/-- Uniform prior `(1/2, 1/2)` on `Bool`. -/
def origPrior {K : Type*} [Field K] : Bool → K := fun _ => 1 / 2

/-- Every agent observes evidence favoring `true` 2:1: `lik i true = 2/3`, `lik i false = 1/3`. -/
def origLik {K : Type*} [Field K] : ℕ → Bool → K :=
  fun _ w => if w then 2 / 3 else 1 / 3

lemma origPrior_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (w : Bool) :
    (0 : K) < origPrior w := by
  simp only [origPrior]; norm_num

lemma origLik_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (i : ℕ)
    (w : Bool) : (0 : K) < origLik i w := by
  cases w <;> simp only [origLik, ↓reduceIte, Bool.false_eq_true] <;> norm_num

/-- Initial state on `Fin 2 → Bool` where both agents start at `false`. -/
def init2False {K : Type*} [Field K] : (Fin 2 → Bool) → K :=
  pointMass (fun _ : Fin 2 => false)

/-- Uniform initial distribution on `Fin 2 → Bool` (`1/4` on each of the 4 states). -/
def init2Unif {K : Type*} [Field K] : (Fin 2 → Bool) → K :=
  fun _ => 1 / 4

/-- Initial state on `Fin 3 → Bool` where all three agents start at `false`. -/
def init3False {K : Type*} [Field K] : (Fin 3 → Bool) → K :=
  pointMass (fun _ : Fin 3 => false)

lemma init2Unif_isPMF {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    IsPMF (init2Unif (K := K)) := by
  refine ⟨fun _ => by simp only [init2Unif]; norm_num, ?_⟩
  simp only [init2Unif, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Marginal of a point mass at `s₀` on coordinate `i` is `pointMass (s₀ i)`. -/
private lemma agentMarginal_pointMass {K : Type*} [Field K] {N : ℕ} (i : Fin N)
    (s₀ : Fin N → Bool) (w : Bool) :
    agentMarginal i (pointMass (K := K) s₀) w = if s₀ i = w then 1 else 0 := by
  simp only [agentMarginal, pointMass]
  have hterm : ∀ s : Fin N → Bool,
      (if s i = w then if s = s₀ then (1 : K) else 0 else 0) =
        if s = s₀ then if s₀ i = w then 1 else 0 else 0 := fun s => by
    by_cases hs : s = s₀
    · subst hs; simp
    · simp [hs]
  simp_rw [hterm]
  simp

/-! ### Exact Rational (`ℚ`) Posterior Values -/

/-- For `N = 2`, the true 2-agent posterior assigns `4/5` to `true` and `1/5` to `false`. -/
theorem levelTarget1_true_eq :
    levelTarget (origPrior (K := ℚ)) (origLik (K := ℚ)) 1 true = 4 / 5 := by
  simp only [levelTarget, posterior, normalize, mass, Pi.mul_apply, groupLik, origPrior, origLik,
    Fintype.sum_bool, Finset.prod_range_succ, Finset.prod_range_zero, ↓reduceIte,
    Bool.false_eq_true]
  norm_num

theorem levelTarget1_false_eq :
    levelTarget (origPrior (K := ℚ)) (origLik (K := ℚ)) 1 false = 1 / 5 := by
  simp only [levelTarget, posterior, normalize, mass, Pi.mul_apply, groupLik, origPrior, origLik,
    Fintype.sum_bool, Finset.prod_range_succ, Finset.prod_range_zero, ↓reduceIte,
    Bool.false_eq_true]
  norm_num

/-- For `N = 3`, the true 3-agent posterior assigns `8/9` to `true` and `1/9` to `false`. -/
theorem levelTarget2_true_eq :
    levelTarget (origPrior (K := ℚ)) (origLik (K := ℚ)) 2 true = 8 / 9 := by
  simp only [levelTarget, posterior, normalize, mass, Pi.mul_apply, groupLik, origPrior, origLik,
    Fintype.sum_bool, Finset.prod_range_succ, Finset.prod_range_zero, ↓reduceIte,
    Bool.false_eq_true]
  norm_num

theorem levelTarget2_false_eq :
    levelTarget (origPrior (K := ℚ)) (origLik (K := ℚ)) 2 false = 1 / 9 := by
  simp only [levelTarget, posterior, normalize, mass, Pi.mul_apply, groupLik, origPrior, origLik,
    Fintype.sum_bool, Finset.prod_range_succ, Finset.prod_range_zero, ↓reduceIte,
    Bool.false_eq_true]
  norm_num

/-! ### Part 1 (`N = 2`): Rational Counterexamples to Original Algorithm 3 -/

/-- Two distinct stationary PMFs on `Fin 2 → Bool` for `rmhOrig2Step`:
`δ_false ⊗ π_{0,1}` and `δ_true ⊗ π_{0,1}`. -/
def stat2False : (Fin 2 → Bool) → ℚ :=
  fun s => pointMass (K := ℚ) false (s 0) * levelTarget origPrior origLik 1 (s 1)

def stat2True : (Fin 2 → Bool) → ℚ :=
  fun s => pointMass (K := ℚ) true (s 0) * levelTarget origPrior origLik 1 (s 1)

/-- **Non-uniqueness of stationary distributions at `N = 2` (`ℚ`).** -/
theorem orig2_nonunique_stationary :
    IsStationary stat2False (rmhOrig2Step (origPrior (K := ℚ)) origLik) ∧
    IsStationary stat2True (rmhOrig2Step (origPrior (K := ℚ)) origLik) ∧
    stat2False ≠ stat2True := by
  refine ⟨rmhOrig2_isStationary_prod origPrior_pos origLik_pos _,
    rmhOrig2_isStationary_prod origPrior_pos origLik_pos _, ?_⟩
  intro h
  have h0 := congr_fun h (fun _ => false)
  simp only [stat2False, stat2True, pointMass, ↓reduceIte, Bool.false_eq_true, one_mul,
    zero_mul, levelTarget1_false_eq] at h0
  norm_num at h0

/-- Starting from `init2False`, agent 0's marginal at `true` is `0`. -/
lemma init2False_marginal0_true {K : Type*} [Field K] :
    agentMarginal 0 (init2False (K := K)) true = 0 := by
  rw [init2False, agentMarginal_pointMass]
  simp

/-- Starting from `init2Unif`, agent 0's marginal at `true` is `1/2`. -/
lemma init2Unif_marginal0_true {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    agentMarginal 0 (init2Unif (K := K)) true = 1 / 2 := by
  simp only [agentMarginal, init2Unif]
  rw [sum_fin2]
  simp only [fin2Equiv_symm_zero, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  norm_num

/-- **Rational counterexample (`N = 2`, deterministic start `A^1 = false`).**
The `T → ∞` limit of original Algorithm 3's returned sign at `true` is `2/5 ≠ 4/5`
(and `< 1/2`, reversing the MAP sign from `true` to `false`). -/
theorem orig2_limit_from_false_eq :
    (agentMarginal 0 (init2False (K := ℚ)) true +
      levelTarget (origPrior (K := ℚ)) origLik 1 true) / 2 = 2 / 5 ∧
    (2 / 5 : ℚ) ≠ levelTarget (origPrior (K := ℚ)) origLik 1 true ∧
    (2 / 5 : ℚ) < 1 / 2 := by
  rw [init2False_marginal0_true, levelTarget1_true_eq]
  norm_num

/-- **Rational counterexample (`N = 2`, uniform start).**
Even from the uniform distribution on `Fin 2 → Bool`, the `T → ∞` limit of original
Algorithm 3's returned sign at `true` is `13/20 ≠ 4/5`. -/
theorem orig2_limit_from_unif_eq :
    (agentMarginal 0 (init2Unif (K := ℚ)) true +
      levelTarget (origPrior (K := ℚ)) origLik 1 true) / 2 = 13 / 20 ∧
    (13 / 20 : ℚ) ≠ levelTarget (origPrior (K := ℚ)) origLik 1 true := by
  rw [init2Unif_marginal0_true, levelTarget1_true_eq]
  norm_num

/-! ### Part 2 (`N = 3`): Rational Counterexamples to Original Algorithm 3 -/

/-- When `A^1` starts at `false`, the `T → ∞` limit of the inner call's proposal to `A^3`
assigns `2/5` to `true` (instead of the 2-agent posterior `4/5`). -/
theorem orig3_corrupted_proposal_true_eq :
    rmhOrig3CorruptedProposal (origPrior (K := ℚ)) origLik false true = 2 / 5 := by
  simp only [rmhOrig3CorruptedProposal, pointMass, Bool.true_eq_false, ↓reduceIte,
    levelTarget1_true_eq]
  norm_num

theorem orig3_corrupted_proposal_false_eq :
    rmhOrig3CorruptedProposal (origPrior (K := ℚ)) origLik false false = 3 / 5 := by
  simp only [rmhOrig3CorruptedProposal, pointMass, ↓reduceIte, levelTarget1_false_eq]
  norm_num

/-- **Rational counterexample (`N = 3`, even `A^3` alone fails).**
Because the inner call feeds `A^3` the corrupted mixture `(δ_false + π_{0,1})/2 = (3/5, 2/5)`,
even `A^3`'s own stationary distribution assigns `4/7 ≠ 8/9` to `true`. -/
theorem orig3_corrupted_agent2_true_eq :
    rmhOrig3CorruptedAgent2 (origPrior (K := ℚ)) origLik false true = 4 / 7 ∧
    (4 / 7 : ℚ) ≠ levelTarget (origPrior (K := ℚ)) origLik 2 true := by
  have hval : rmhOrig3CorruptedAgent2 (origPrior (K := ℚ)) origLik false true = 4 / 7 := by
    simp only [rmhOrig3CorruptedAgent2, normalize, mass, Fintype.sum_bool,
      orig3_corrupted_proposal_true_eq, orig3_corrupted_proposal_false_eq, origLik,
      ↓reduceIte, Bool.false_eq_true]
    norm_num
  refine ⟨hval, ?_⟩
  rw [levelTarget2_true_eq]
  norm_num

/-- **Rational counterexample (`N = 3`, uniform returned sign flips MAP).**
The `T → ∞` limit of original Algorithm 3's uniform returned sign at `true` is
`(0 + 4/5 + 4/7) / 3 = 16/35 ≠ 8/9` (and `< 1/2`, flipping the MAP sign from `true` to
`false`). -/
theorem orig3_corrupted_return_true_eq :
    rmhOrig3CorruptedReturn (origPrior (K := ℚ)) origLik false true = 16 / 35 ∧
    (16 / 35 : ℚ) ≠ levelTarget (origPrior (K := ℚ)) origLik 2 true ∧
    (16 / 35 : ℚ) < 1 / 2 := by
  have hval : rmhOrig3CorruptedReturn (origPrior (K := ℚ)) origLik false true = 16 / 35 := by
    simp only [rmhOrig3CorruptedReturn, pointMass, Bool.true_eq_false, ↓reduceIte,
      levelTarget1_true_eq, orig3_corrupted_agent2_true_eq.1]
    norm_num
  refine ⟨hval, ?_, by norm_num⟩
  rw [levelTarget2_true_eq]
  norm_num

/-! ### Part 3: Real (`ℝ`) Asymptotic Refutations of Theorem 1 -/

private lemma levelTarget1_real_true :
    levelTarget (origPrior (K := ℝ)) (origLik (K := ℝ)) 1 true = 4 / 5 := by
  simp only [levelTarget, posterior, normalize, mass, Pi.mul_apply, groupLik, origPrior, origLik,
    Fintype.sum_bool, Finset.prod_range_succ, Finset.prod_range_zero, ↓reduceIte,
    Bool.false_eq_true]
  norm_num

private lemma levelTarget1_real_false :
    levelTarget (origPrior (K := ℝ)) (origLik (K := ℝ)) 1 false = 1 / 5 := by
  simp only [levelTarget, posterior, normalize, mass, Pi.mul_apply, groupLik, origPrior, origLik,
    Fintype.sum_bool, Finset.prod_range_succ, Finset.prod_range_zero, ↓reduceIte,
    Bool.false_eq_true]
  norm_num

private lemma levelTarget2_real_true :
    levelTarget (origPrior (K := ℝ)) (origLik (K := ℝ)) 2 true = 8 / 9 := by
  simp only [levelTarget, posterior, normalize, mass, Pi.mul_apply, groupLik, origPrior, origLik,
    Fintype.sum_bool, Finset.prod_range_succ, Finset.prod_range_zero, ↓reduceIte,
    Bool.false_eq_true]
  norm_num

/-- Helper: if `tvDist (f T) p → 0` and `p ≠ q`, then `tvDist (f T) q` cannot tend to `0`. -/
private lemma not_tendsto_tvDist_of_ne {W : Type*} [Fintype W]
    {f : ℕ → W → ℝ} {p q : W → ℝ}
    (ht : Tendsto (fun T => tvDist (f T) p) atTop (𝓝 0)) (hne : p ≠ q) :
    ¬ Tendsto (fun T => tvDist (f T) q) atTop (𝓝 0) := by
  intro htq
  have hpos : 0 < tvDist p q := by
    rcases lt_or_eq_of_le (tvDist_nonneg p q) with h | h
    · exact h
    · exfalso
      exact hne (tvDist_eq_zero_iff.mp h.symm)
  have hle : ∀ T : ℕ, tvDist p q ≤ tvDist (f T) p + tvDist (f T) q := fun T => by
    calc tvDist p q ≤ tvDist p (f T) + tvDist (f T) q := tvDist_triangle p (f T) q
      _ = tvDist (f T) p + tvDist (f T) q := by rw [tvDist_comm]
  have hsum : Tendsto (fun T => tvDist (f T) p + tvDist (f T) q) atTop (𝓝 0) := by
    simpa using ht.add htq
  have h0 : tvDist p q ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hsum (Eventually.of_forall hle)
  linarith

/-- **Asymptotic refutation of Theorem 1 at `N = 2` (from `init2False`).**
Original Algorithm 3's returned sign distribution does *not* converge in TV distance to the
2-agent posterior `levelTarget origPrior origLik 1` as `T → ∞`. -/
theorem orig2_theorem1_refuted_from_false :
    ¬ Tendsto (fun T : ℕ => tvDist
        (rmhOrig2ReturnLaw (origPrior (K := ℝ)) origLik init2False T)
        (levelTarget (origPrior (K := ℝ)) origLik 1))
      atTop (𝓝 0) := by
  have ht := rmhOrig2_returnLaw_tendsto (origPrior_pos (K := ℝ)) origLik_pos
    (pointMass_isPMF (K := ℝ) (fun _ : Fin 2 => false))
  refine not_tendsto_tvDist_of_ne ht ?_
  intro heq
  have htrue := congr_fun heq true
  change (agentMarginal 0 (init2False (K := ℝ)) true +
      levelTarget (origPrior (K := ℝ)) origLik 1 true) / 2 =
    levelTarget (origPrior (K := ℝ)) origLik 1 true at htrue
  rw [init2False_marginal0_true, levelTarget1_real_true] at htrue
  norm_num at htrue

/-- **Asymptotic refutation of Theorem 1 at `N = 2` (from uniform start).** -/
theorem orig2_theorem1_refuted_from_unif :
    ¬ Tendsto (fun T : ℕ => tvDist
        (rmhOrig2ReturnLaw (origPrior (K := ℝ)) origLik init2Unif T)
        (levelTarget (origPrior (K := ℝ)) origLik 1))
      atTop (𝓝 0) := by
  have ht := rmhOrig2_returnLaw_tendsto (origPrior_pos (K := ℝ)) origLik_pos
    (init2Unif_isPMF (K := ℝ))
  refine not_tendsto_tvDist_of_ne ht ?_
  intro heq
  have htrue := congr_fun heq true
  rw [init2Unif_marginal0_true, levelTarget1_real_true] at htrue
  norm_num at htrue

private lemma init3False_frozen (s : Fin 3 → Bool) (hs : s 0 ≠ false) :
    init3False (K := ℝ) s = 0 := by
  simp only [init3False, pointMass]
  split_ifs with h
  · exfalso; exact hs (congr_fun h 0)
  · rfl

private lemma orig3_corrupted_agent2_real_true :
    rmhOrig3CorruptedAgent2 (origPrior (K := ℝ)) origLik false true = 4 / 7 := by
  have hp1 : rmhOrig3CorruptedProposal (origPrior (K := ℝ)) origLik false true = 2 / 5 := by
    simp only [rmhOrig3CorruptedProposal, pointMass, Bool.true_eq_false, ↓reduceIte,
      levelTarget1_real_true]; norm_num
  have hp0 : rmhOrig3CorruptedProposal (origPrior (K := ℝ)) origLik false false = 3 / 5 := by
    simp only [rmhOrig3CorruptedProposal, pointMass, ↓reduceIte,
      levelTarget1_real_false]; norm_num
  simp only [rmhOrig3CorruptedAgent2, normalize, mass, Fintype.sum_bool, hp1, hp0, origLik,
    ↓reduceIte, Bool.false_eq_true]
  norm_num

/-- **Asymptotic refutation of Theorem 1 at `N = 3` (even `A^3` alone fails).**
Under original Algorithm 3, even agent `2` (`A^3`) fails to converge to the 3-agent
posterior `levelTarget origPrior origLik 2` as `T → ∞`. -/
theorem orig3_agent2_theorem1_refuted :
    ¬ Tendsto (fun T : ℕ => tvDist
        (agentMarginal 2 (init3False (K := ℝ) ᵥ*
          rmhOrig3Kernel (origPrior (K := ℝ)) origLik T))
        (levelTarget (origPrior (K := ℝ)) origLik 2))
      atTop (𝓝 0) := by
  have ht := rmhOrig3_marginal2_tendsto_corrupted (origPrior_pos (K := ℝ)) origLik_pos false
    (pointMass_isPMF (K := ℝ) (fun _ : Fin 3 => false)) init3False_frozen
  refine not_tendsto_tvDist_of_ne ht ?_
  intro heq
  have htrue := congr_fun heq true
  rw [orig3_corrupted_agent2_real_true, levelTarget2_real_true] at htrue
  norm_num at htrue

/-- **Asymptotic refutation of Theorem 1 at `N = 3` (uniform returned sign).** -/
theorem orig3_return_theorem1_refuted :
    ¬ Tendsto (fun T : ℕ => tvDist
        (rmhOrig3ReturnLaw (origPrior (K := ℝ)) origLik init3False T)
        (levelTarget (origPrior (K := ℝ)) origLik 2))
      atTop (𝓝 0) := by
  have ht := rmhOrig3_returnLaw_tendsto_corrupted (origPrior_pos (K := ℝ)) origLik_pos false
    (pointMass_isPMF (K := ℝ) (fun _ : Fin 3 => false)) init3False_frozen
  refine not_tendsto_tvDist_of_ne ht ?_
  intro heq
  have htrue := congr_fun heq true
  simp only [rmhOrig3CorruptedReturn, pointMass, Bool.true_eq_false, ↓reduceIte,
    levelTarget1_real_true, orig3_corrupted_agent2_real_true, levelTarget2_real_true] at htrue
  norm_num at htrue

/-! ### Part 4: Non-Vacuity Witnesses for the Minimal Fix (`return A^{n+1}.w_d`) -/

/-- **Non-vacuity witness (`N = 2`, minimal fix).** On the exact same model and adversarial
initial state `init2False`, replacing lines 10–11 with `return A^2.w_d` converges to
`levelTarget origPrior origLik 1` (`4/5` at `true`). -/
theorem fix2_witness_tendsto :
    Tendsto (fun T : ℕ => tvDist
        (rmhFix2ReturnLaw (origPrior (K := ℝ)) origLik init2False T)
        (levelTarget (origPrior (K := ℝ)) origLik 1))
      atTop (𝓝 0) :=
  rmhFix2_returnLaw_tendsto (origPrior_pos (K := ℝ)) origLik_pos
    (pointMass_isPMF (K := ℝ) (fun _ : Fin 2 => false))

/-- **Non-vacuity witness (`N = 3`, minimal fix with retained internal state).** On the exact
same model and adversarial initial state `init3False`, replacing lines 10–11 with
`return A^{n+1}.w_d` converges to `levelTarget origPrior origLik 2` (`8/9` at `true`). -/
theorem fix3_witness_tendsto :
    Tendsto (fun T : ℕ => tvDist
        (rmhFix3ReturnLaw (origPrior (K := ℝ)) origLik init3False T)
        (levelTarget (origPrior (K := ℝ)) origLik 2))
      atTop (𝓝 0) :=
  rmhFix3_returnLaw_tendsto (origPrior_pos (K := ℝ)) origLik_pos
    (pointMass_isPMF (K := ℝ) (fun _ : Fin 3 => false))

end OriginalRMHNGCounterexample

end SymbolEmergence
