/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Field.GeomSum
import LeanSymbolEmergence.Markov.ProposeAccept

/-!
# Approximate kernels: certified error bounds

`P` is the exact kernel, with stationary distribution `π`.  `Q` is the kernel that is
actually run.  The two are compared row by row: `η` bounds the total variation distance
between `P x ·` and `Q x ·` for every state `x`.  `P` contracts total variation with
factor `ρ = 1 - δ`, where `δ = ∑ y, m y` for a Doeblin minorization `m y ≤ P x y`.

## Main statements

* `tvDist_triangle`, `tvDist_vecMul_kernel_le`: the triangle inequality, and one step of
  two kernels from the same law differs by at most `η`.
* `tvDist_perturbed_pow_le`:
  `tvDist (μ ᵥ* Q ^ n) π ≤ ρ ^ n * tvDist μ π + η * ∑ i < n, ρ ^ i`.
* `tvDist_perturbed_pow_le'`: the same with the sum in closed form,
  `η * (1 - ρ ^ n) / (1 - ρ)`.
* `tvDist_perturbed_pow_le_uniform`: hence `≤ ρ ^ n + η / δ` for all `n`.
* `tvDist_stationary_perturbed_le`: a stationary distribution of `Q` is within `η / δ`
  of `π`.
* `tvDist_proposeAccept_indep_le`: for two propose–accept kernels with the same
  acceptance rule and state-independent proposals `q`, `q'`, every row differs by at
  most `tvDist q q'`.
* `tvDist_approx_proposal_le`: the resulting bound for a chain whose proposal
  distribution is only approximately the intended one.
* `recursive_error_le`, `tendsto_recursive_error`: `d` levels of nested samplers, each
  level proposing the output of `T` steps of the level below restarted from a fixed
  law: the error at level `d` is at most `(1 - δ) ^ T * ∑ j < d, (1 / δ) ^ j`, and tends
  to zero as `T → ∞`.

The bounds hold over any ordered field; only the last limit is over `ℝ`.  They are the
standard perturbation bounds for uniformly ergodic chains (Mitrophanov 2005; Johndrow et
al. 2015, with the same constants); see `docs/related-mathematics.md`.

## Relation to the recursive naming game

`recursive_error_le` analyses a *simplified* recursive naming game: at every level the
inner game is restarted from a fixed distribution and run for `T` steps, so that its
output is a state-independent approximate sample of the group posterior.  The algorithm
of Inukai et al. (2023) keeps the state of the inner games between outer steps; that is
a chain on a larger state space and is not analysed here.
-/

namespace SymbolEmergence

open Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type*} [Fintype α]

/-- The triangle inequality for total variation distance. -/
theorem tvDist_triangle (a b c : α → K) : tvDist a c ≤ tvDist a b + tvDist b c := by
  unfold tvDist
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  rw [← sum_add_distrib]
  exact sum_le_sum fun x _ => by
    have : a x - c x = (a x - b x) + (b x - c x) := by ring
    rw [this]
    exact abs_add_le _ _

variable [DecidableEq α] {P Q : Matrix α α K}

/-- **One step of two kernels from the same law.**  If every row of `Q` is within `η` of
the corresponding row of `P`, then for every distribution `ν` the laws `ν ᵥ* P` and
`ν ᵥ* Q` are within `η`. -/
theorem tvDist_vecMul_kernel_le {η : K} (hη : ∀ x, tvDist (P x) (Q x) ≤ η) {ν : α → K}
    (hν : IsPMF ν) : tvDist (ν ᵥ* P) (ν ᵥ* Q) ≤ η := by
  have hrow : ∀ x, ∑ y, |P x y - Q x y| ≤ 2 * η := fun x => by
    have := hη x
    unfold tvDist at this
    rwa [div_le_iff₀ zero_lt_two, mul_comm] at this
  unfold tvDist
  rw [div_le_iff₀ zero_lt_two, mul_comm]
  calc ∑ y, |(ν ᵥ* P) y - (ν ᵥ* Q) y|
      = ∑ y, |∑ x, ν x * (P x y - Q x y)| := by
        simp only [vecMul_apply', mul_sub, sum_sub_distrib]
    _ ≤ ∑ y, ∑ x, ν x * |P x y - Q x y| := sum_le_sum fun y _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by
          rw [abs_mul, abs_of_nonneg (hν.1 x)])
    _ = ∑ x, ν x * ∑ y, |P x y - Q x y| := by
        rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ x, ν x * (2 * η) := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hrow x) (hν.1 x)
    _ = 2 * η := by rw [← sum_mul, hν.2, one_mul]

section Bound

variable (hP : P ∈ rowStochastic K α) (hQ : Q ∈ rowStochastic K α) {m : α → K}
  (hm : ∀ x y, m y ≤ P x y) {η : K} (hη : ∀ x, tvDist (P x) (Q x) ≤ η) {π : α → K}
  (hπ : IsPMF π) (hstat : IsStationary π P)
include hP hQ hm hη hπ hstat

/-- One step: `d(νQ, π) ≤ η + ρ d(ν, π)`. -/
lemma tvDist_perturbed_step {ν : α → K} (hν : IsPMF ν) :
    tvDist (ν ᵥ* Q) π ≤ η + (1 - ∑ y, m y) * tvDist ν π := by
  have h1 := tvDist_vecMul_kernel_le hη hν
  have h2 := tvDist_vecMul_le hP hm hν hπ
  rw [hstat] at h2
  calc tvDist (ν ᵥ* Q) π ≤ tvDist (ν ᵥ* Q) (ν ᵥ* P) + tvDist (ν ᵥ* P) π :=
        tvDist_triangle _ _ _
    _ ≤ η + (1 - ∑ y, m y) * tvDist ν π := add_le_add (by rwa [tvDist_comm]) h2

/-- **Error of an approximate chain after `n` steps.**
`tvDist (μ ᵥ* Q ^ n) π ≤ ρ ^ n * tvDist μ π + η * ∑ i < n, ρ ^ i` with `ρ = 1 - ∑ m`. -/
theorem tvDist_perturbed_pow_le {μ : α → K} (hμ : IsPMF μ) (n : ℕ) :
    tvDist (μ ᵥ* Q ^ n) π ≤
      (1 - ∑ y, m y) ^ n * tvDist μ π + η * ∑ i ∈ range n, (1 - ∑ y, m y) ^ i := by
  have := hμ.nonempty
  have hρ : 0 ≤ 1 - ∑ y, m y := sub_nonneg.2 (sum_minorization_le_one hP hm)
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := tvDist_perturbed_step hP hQ hm hη hπ hstat (isPMF_vecMul_pow hμ hQ n)
    rw [vecMul_vecMul, ← pow_succ] at hstep
    calc tvDist (μ ᵥ* Q ^ (n + 1)) π
        ≤ η + (1 - ∑ y, m y) * tvDist (μ ᵥ* Q ^ n) π := hstep
      _ ≤ η + (1 - ∑ y, m y) * ((1 - ∑ y, m y) ^ n * tvDist μ π +
            η * ∑ i ∈ range n, (1 - ∑ y, m y) ^ i) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hρ)
      _ = (1 - ∑ y, m y) ^ (n + 1) * tvDist μ π +
            η * ∑ i ∈ range (n + 1), (1 - ∑ y, m y) ^ i := by
          rw [sum_range_succ', mul_sum]
          simp only [pow_succ, pow_zero]
          rw [mul_add, mul_sum, mul_add, mul_sum]
          have : ∀ i, (1 - ∑ y, m y) * (η * (1 - ∑ y, m y) ^ i) =
              η * ((1 - ∑ y, m y) ^ i * (1 - ∑ y, m y)) := fun i => by ring
          simp only [this]
          ring

/-- The same bound with the geometric sum in closed form:
`ρ ^ n * tvDist μ π + η * (1 - ρ ^ n) / (1 - ρ)`. -/
theorem tvDist_perturbed_pow_le' (hpos : 0 < ∑ y, m y) {μ : α → K} (hμ : IsPMF μ) (n : ℕ) :
    tvDist (μ ᵥ* Q ^ n) π ≤
      (1 - ∑ y, m y) ^ n * tvDist μ π +
        η * (1 - (1 - ∑ y, m y) ^ n) / (1 - (1 - ∑ y, m y)) := by
  have h := tvDist_perturbed_pow_le hP hQ hm hη hπ hstat hμ n
  have hne : (1 - ∑ y, m y) ≠ 1 := by intro h1; linarith
  rw [geom_sum_eq hne] at h
  have e : ((1 - ∑ y, m y) ^ n - 1) / ((1 - ∑ y, m y) - 1) =
      (1 - (1 - ∑ y, m y) ^ n) / (1 - (1 - ∑ y, m y)) := by
    rw [← neg_sub 1 ((1 - ∑ y, m y) ^ n), ← neg_sub 1 (1 - ∑ y, m y), neg_div_neg_eq]
  rw [e, ← mul_div_assoc] at h
  exact h

omit hQ hη hπ hstat in
/-- The partial geometric sums of `ρ = 1 - δ` are at most `1 / δ`. -/
lemma geom_sum_le_inv [Nonempty α] (hpos : 0 < ∑ y, m y) (n : ℕ) :
    ∑ i ∈ range n, (1 - ∑ y, m y) ^ i ≤ 1 / ∑ y, m y := by
  have hρ : 0 ≤ 1 - ∑ y, m y := sub_nonneg.2 (sum_minorization_le_one hP hm)
  have hne : (1 - ∑ y, m y) ≠ 1 := by intro h1; linarith
  rw [geom_sum_eq hne, le_div_iff₀ hpos]
  have hx : (1 - ∑ y, m y) - 1 = -∑ y, m y := by ring
  rw [hx, div_mul_eq_mul_div, div_le_iff_of_neg (neg_lt_zero.2 hpos)]
  have := pow_nonneg hρ n
  nlinarith

/-- **A bound uniform in time.**  For every `n`,
`tvDist (μ ᵥ* Q ^ n) π ≤ ρ ^ n + η / δ`. -/
theorem tvDist_perturbed_pow_le_uniform (hη0 : 0 ≤ η) (hpos : 0 < ∑ y, m y) {μ : α → K}
    (hμ : IsPMF μ) (n : ℕ) :
    tvDist (μ ᵥ* Q ^ n) π ≤ (1 - ∑ y, m y) ^ n + η / ∑ y, m y := by
  have := hμ.nonempty
  have hρ : 0 ≤ 1 - ∑ y, m y := sub_nonneg.2 (sum_minorization_le_one hP hm)
  have h := tvDist_perturbed_pow_le hP hQ hm hη hπ hstat hμ n
  have h1 : (1 - ∑ y, m y) ^ n * tvDist μ π ≤ (1 - ∑ y, m y) ^ n :=
    mul_le_of_le_one_right (pow_nonneg hρ n) (tvDist_le_one hμ hπ)
  have h2 : η * ∑ i ∈ range n, (1 - ∑ y, m y) ^ i ≤ η / ∑ y, m y := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (geom_sum_le_inv hP hm hpos n) hη0
  linarith

/-- **Error of the stationary distribution of an approximate kernel.**  If `π'` is a
stationary distribution of `Q`, then `tvDist π' π ≤ η / δ`. -/
theorem tvDist_stationary_perturbed_le (hpos : 0 < ∑ y, m y) {π' : α → K} (hπ' : IsPMF π')
    (hstat' : IsStationary π' Q) : tvDist π' π ≤ η / ∑ y, m y := by
  have h := tvDist_perturbed_step hP hQ hm hη hπ hstat hπ'
  rw [hstat'] at h
  rw [le_div_iff₀ hpos]
  nlinarith

end Bound

/-! ### Approximate proposals -/

/-- **Two chains that differ only in their state-independent proposal.**  With the same
acceptance rule, every row of the two propose–accept kernels differs by at most the
distance between the proposals. -/
theorem tvDist_proposeAccept_indep_le {q q' : α → K} {a : α → α → K}
    (h0 : ∀ x y, 0 ≤ a x y) (h1 : ∀ x y, a x y ≤ 1) (x : α) :
    tvDist (proposeAccept (indepKernel q) a x) (proposeAccept (indepKernel q') a x) ≤
      tvDist q q' := by
  unfold tvDist
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  have hentry : ∀ y, proposeAccept (indepKernel q) a x y - proposeAccept (indepKernel q') a x y =
      (q y - q' y) * a x y + if x = y then ∑ z, (q z - q' z) * (1 - a x z) else 0 := by
    intro y
    by_cases hxy : x = y
    · subst hxy
      simp only [proposeAccept_apply, indepKernel_apply, ↓reduceIte, sub_mul, sum_sub_distrib]
      ring
    · rw [proposeAccept_apply_of_ne _ _ hxy, proposeAccept_apply_of_ne _ _ hxy]
      simp only [indepKernel_apply, hxy, ↓reduceIte]
      ring
  calc ∑ y, |proposeAccept (indepKernel q) a x y - proposeAccept (indepKernel q') a x y|
      ≤ ∑ y, (|q y - q' y| * a x y +
          if x = y then ∑ z, |q z - q' z| * (1 - a x z) else 0) := by
        refine sum_le_sum fun y _ => ?_
        rw [hentry]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (h0 x y)]
        · by_cases hxy : x = y
          · simp only [hxy, ↓reduceIte]
            exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => by
              rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (h1 y z))])
          · simp only [hxy, ↓reduceIte, abs_zero, le_refl]
    _ = ∑ y, |q y - q' y| := by
        rw [sum_add_distrib]
        simp only [sum_ite_eq, mem_univ, ↓reduceIte]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun y _ => by ring

/-- **A chain run with an approximate proposal.**  The intended chain proposes from `q`
and has stationary distribution `π`; the chain that is run proposes from `q'`.  After
`n` steps its law is within `ρ ^ n + tvDist q q' / δ` of `π`. -/
theorem tvDist_approx_proposal_le {q q' : α → K} {a : α → α → K} (hq : IsPMF q)
    (hq' : IsPMF q') (h0 : ∀ x y, 0 ≤ a x y) (h1 : ∀ x y, a x y ≤ 1) {m : α → K}
    (hm : ∀ x y, m y ≤ proposeAccept (indepKernel q) a x y) (hpos : 0 < ∑ y, m y)
    {π : α → K} (hπ : IsPMF π) (hstat : IsStationary π (proposeAccept (indepKernel q) a))
    {μ : α → K} (hμ : IsPMF μ) (n : ℕ) :
    tvDist (μ ᵥ* proposeAccept (indepKernel q') a ^ n) π ≤
      (1 - ∑ y, m y) ^ n + tvDist q q' / ∑ y, m y :=
  tvDist_perturbed_pow_le_uniform
    (proposeAccept_mem_rowStochastic (indepKernel_mem_rowStochastic hq) h0 h1)
    (proposeAccept_mem_rowStochastic (indepKernel_mem_rowStochastic hq') h0 h1) hm
    (tvDist_proposeAccept_indep_le h0 h1) hπ hstat (tvDist_nonneg _ _) hpos hμ n

/-! ### Nested samplers -/

/-- The law produced at level `k` of a nested sampler.  Level `0` is exact.  Level
`k + 1` runs, for `T` steps from the fixed law `ν₀`, the chain that proposes the output
of level `k` and accepts with `a k`. -/
def nestedLaw (target : ℕ → α → K) (a : ℕ → α → α → K) (ν₀ : α → K) (T : ℕ) : ℕ → α → K
  | 0 => target 0
  | k + 1 => ν₀ ᵥ* proposeAccept (indepKernel (nestedLaw target a ν₀ T k)) (a k) ^ T

section Nested

variable {target : ℕ → α → K} {a : ℕ → α → α → K} {ν₀ : α → K} {δ : K}
  (htarget : ∀ k, IsPMF (target k)) (ha0 : ∀ k x y, 0 ≤ a k x y) (ha1 : ∀ k x y, a k x y ≤ 1)
  (hν₀ : IsPMF ν₀)
include htarget ha0 ha1 hν₀

lemma isPMF_nestedLaw (T k : ℕ) : IsPMF (nestedLaw target a ν₀ T k) := by
  induction k with
  | zero => exact htarget 0
  | succ k ih =>
    exact isPMF_vecMul_pow hν₀
      (proposeAccept_mem_rowStochastic (indepKernel_mem_rowStochastic ih) (ha0 k) (ha1 k)) T

/-- **Error of a nested sampler.**  Suppose that at every level the exact chain
(proposing the exact target of the level below) has the target of the next level as
stationary distribution and a Doeblin minorization of mass at least `δ > 0`.  Then the
law produced at level `d` with `T` inner steps per level satisfies

  `tvDist (nestedLaw … T d) (target d) ≤ (1 - δ) ^ T * ∑ j < d, (1 / δ) ^ j`.

Each level adds the mixing error `(1 - δ) ^ T` and multiplies the error inherited from
below by at most `1 / δ`. -/
theorem recursive_error_le (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (T d : ℕ)
    (hmin : ∀ k < d, ∃ m : α → K,
      (∀ x y, m y ≤ proposeAccept (indepKernel (target k)) (a k) x y) ∧ δ ≤ ∑ y, m y)
    (hstat : ∀ k < d, IsStationary (target (k + 1))
      (proposeAccept (indepKernel (target k)) (a k))) :
    tvDist (nestedLaw target a ν₀ T d) (target d) ≤
      (1 - δ) ^ T * ∑ j ∈ range d, (1 / δ) ^ j := by
  have := hν₀.nonempty
  induction d with
  | zero => simp [nestedLaw]
  | succ d ih =>
    have ih := ih (fun k hk => hmin k (Nat.lt_succ_of_lt hk))
      (fun k hk => hstat k (Nat.lt_succ_of_lt hk))
    obtain ⟨m, hm, hmδ⟩ := hmin d (Nat.lt_succ_self d)
    have hmpos : 0 < ∑ y, m y := lt_of_lt_of_le hδ hmδ
    have hP := proposeAccept_mem_rowStochastic
      (indepKernel_mem_rowStochastic (htarget d)) (ha0 d) (ha1 d)
    have hm1 : ∑ y, m y ≤ 1 := sum_minorization_le_one hP hm
    have hstep := tvDist_approx_proposal_le (htarget d)
      (isPMF_nestedLaw htarget ha0 ha1 hν₀ T d) (ha0 d) (ha1 d) hm hmpos (htarget (d + 1))
      (hstat d (Nat.lt_succ_self d)) hν₀ T
    have h1 : (1 - ∑ y, m y) ^ T ≤ (1 - δ) ^ T :=
      pow_le_pow_left₀ (sub_nonneg.2 hm1) (by linarith) T
    have hρT : 0 ≤ (1 - δ) ^ T := pow_nonneg (sub_nonneg.2 hδ1) T
    have h2 : tvDist (target d) (nestedLaw target a ν₀ T d) / ∑ y, m y ≤
        ((1 - δ) ^ T * ∑ j ∈ range d, (1 / δ) ^ j) * (1 / δ) := by
      rw [tvDist_comm, div_eq_mul_one_div]
      exact mul_le_mul ih (one_div_le_one_div_of_le hδ hmδ)
        (one_div_nonneg.2 hmpos.le)
        (mul_nonneg hρT (sum_nonneg fun j _ => pow_nonneg (one_div_nonneg.2 hδ.le) j))
    calc tvDist (nestedLaw target a ν₀ T (d + 1)) (target (d + 1))
        ≤ (1 - ∑ y, m y) ^ T + tvDist (target d) (nestedLaw target a ν₀ T d) / ∑ y, m y := hstep
      _ ≤ (1 - δ) ^ T + ((1 - δ) ^ T * ∑ j ∈ range d, (1 / δ) ^ j) * (1 / δ) :=
          add_le_add h1 h2
      _ = (1 - δ) ^ T * ∑ j ∈ range (d + 1), (1 / δ) ^ j := by
          rw [sum_range_succ']
          simp only [pow_succ, pow_zero]
          rw [← sum_mul]
          ring

end Nested

/-- **More inner steps repair the approximation.**  For a fixed depth `d`, the error
bound of a nested sampler tends to zero as the number `T` of inner steps per level
tends to infinity. -/
theorem tendsto_recursive_error {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : ℕ) :
    Tendsto (fun T : ℕ => (1 - δ) ^ T * ∑ j ∈ range d, (1 / δ) ^ j) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hδ1)
    (by linarith : 1 - δ < 1)).mul_const (∑ j ∈ range d, (1 / δ) ^ j)
  simpa using h

end SymbolEmergence
