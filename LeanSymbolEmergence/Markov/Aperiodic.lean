/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Markov.Convergence

/-!
# Irreducible and aperiodic finite chains converge

For a kernel `P` on a finite state space:

* `IsAperiodicAt P x`: the greatest common divisor of the return times
  `{n > 0 | 0 < (P ^ n) x x}` of the state `x` is one.
* `isPrimitive_of_irreducible_of_aperiodicAt`: a non-negative matrix that is irreducible
  (every state reaches every state) and aperiodic at one state is primitive: some power
  has all entries positive.
* `tendsto_tvDist_of_irreducible_of_aperiodicAt`: **the convergence theorem for finite
  Markov chains.**  An irreducible stochastic kernel that is aperiodic at some state
  converges in total variation to its stationary distribution from every initial
  distribution.

The number-theoretic input, that an additively closed set of natural numbers with gcd
one contains all large numbers, is Mathlib's `Nat.exists_mem_closure_of_ge`.
-/

namespace SymbolEmergence

open Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The return times of a state: the positive `n` with `0 < (P ^ n) x x`. -/
def returnTimes (P : Matrix α α K) (x : α) : Set ℕ := {n | 0 < n ∧ 0 < (P ^ n) x x}

/-- A state is aperiodic if the gcd of its return times is one. -/
def IsAperiodicAt (P : Matrix α α K) (x : α) : Prop := Nat.setGcd (returnTimes P x) = 1

variable {P : Matrix α α K}

/-- Concatenating two paths of positive probability. -/
lemma pow_add_apply_pos (hP : ∀ i j, 0 ≤ P i j) {a b : ℕ} {i j k : α}
    (h1 : 0 < (P ^ a) i j) (h2 : 0 < (P ^ b) j k) : 0 < (P ^ (a + b)) i k := by
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos h1 h2)
    (single_le_sum (f := fun l => (P ^ a) i l * (P ^ b) l k)
      (fun l _ => mul_nonneg (pow_apply_nonneg hP a i l) (pow_apply_nonneg hP b l k))
      (mem_univ j))

/-- A state with a self-loop is aperiodic. -/
lemma isAperiodicAt_of_self_pos {x : α} (h : 0 < P x x) : IsAperiodicAt P x := by
  have hmem : 1 ∈ returnTimes P x := ⟨one_pos, by simpa using h⟩
  exact Nat.dvd_one.1 (Nat.setGcd_dvd_of_mem hmem)

/-- An aperiodic state returns at every sufficiently large time. -/
lemma exists_forall_ge_pow_apply_self_pos (hP : ∀ i j, 0 ≤ P i j) {x : α}
    (hap : IsAperiodicAt P x) : ∃ n₀, ∀ m ≥ n₀, 0 < (P ^ m) x x := by
  let T : AddSubmonoid ℕ :=
    { carrier := {m | m = 0 ∨ m ∈ returnTimes P x}
      zero_mem' := Or.inl rfl
      add_mem' := by
        rintro a b (rfl | ha) (rfl | hb)
        · exact Or.inl rfl
        · exact Or.inr (by simpa using hb)
        · exact Or.inr (by simpa using ha)
        · exact Or.inr ⟨Nat.add_pos_left ha.1 b, pow_add_apply_pos hP ha.2 hb.2⟩ }
  have hle : AddSubmonoid.closure (returnTimes P x) ≤ T :=
    AddSubmonoid.closure_le.2 fun m hm => Or.inr hm
  obtain ⟨n, hn⟩ := Nat.exists_mem_closure_of_ge (returnTimes P x)
  refine ⟨max n 1, fun m hm => ?_⟩
  have hm1 : n ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : 1 ≤ m := le_trans (le_max_right _ _) hm
  rcases hle (hn m hm1 (by rw [hap]; exact one_dvd m)) with h | h
  · omega
  · exact h.2

/-- **Irreducible and aperiodic implies primitive.**  If every state reaches every state
with positive probability and one state is aperiodic, some power of the matrix is
entrywise positive. -/
theorem isPrimitive_of_irreducible_of_aperiodicAt (hP : ∀ i j, 0 ≤ P i j)
    (hirr : ∀ i j, ∃ k, 0 < (P ^ k) i j) {x : α} (hap : IsAperiodicAt P x) :
    P.IsPrimitive := by
  obtain ⟨n₀, hn₀⟩ := exists_forall_ge_pow_apply_self_pos hP hap
  choose a ha using fun i => hirr i x
  choose b hb using fun j => hirr x j
  refine ⟨hP, (∑ i, a i) + (n₀ + 1) + ∑ j, b j, by omega, fun i j => ?_⟩
  have hai : a i ≤ ∑ i, a i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hbj : b j ≤ ∑ j, b j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hsplit : (∑ i, a i) + (n₀ + 1) + ∑ j, b j =
      a i + ((∑ i, a i) - a i + (n₀ + 1) + ((∑ j, b j) - b j)) + b j := by omega
  rw [hsplit]
  exact pow_add_apply_pos hP (pow_add_apply_pos hP (ha i) (hn₀ _ (by omega))) (hb j)

/-- The same statement for Mathlib's `Matrix.IsIrreducible`. -/
theorem isPrimitive_of_isIrreducible_of_aperiodicAt (hirr : P.IsIrreducible) {x : α}
    (hap : IsAperiodicAt P x) : P.IsPrimitive := by
  have hP : ∀ i j, 0 ≤ P i j := hirr.1
  refine isPrimitive_of_irreducible_of_aperiodicAt hP (fun i j => ?_) hap
  obtain ⟨k, -, hk⟩ := (isIrreducible_iff_exists_pow_pos hP).1 hirr i j
  exact ⟨k, hk⟩

/-- **Convergence theorem for finite Markov chains.**  An irreducible stochastic kernel
that is aperiodic at some state converges in total variation to its stationary
distribution, from every initial distribution. -/
theorem tendsto_tvDist_of_irreducible_of_aperiodicAt {P : Matrix α α ℝ}
    (hP : P ∈ rowStochastic ℝ α) (hirr : ∀ i j, ∃ k, 0 < (P ^ k) i j) {x : α}
    (hap : IsAperiodicAt P x) {μ π : α → ℝ} (hμ : IsPMF μ) (hπ : IsPMF π)
    (hstat : IsStationary π P) :
    Tendsto (fun n => tvDist (μ ᵥ* P ^ n) π) atTop (𝓝 0) :=
  tendsto_tvDist_of_isPrimitive hP
    (isPrimitive_of_irreducible_of_aperiodicAt
      (fun _ _ => nonneg_of_mem_rowStochastic hP) hirr hap) hμ hπ hstat

end SymbolEmergence
