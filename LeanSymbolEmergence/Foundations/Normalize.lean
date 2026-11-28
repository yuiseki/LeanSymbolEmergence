/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Normalizing non-negative weights on a finite type

A probability mass function on a finite type `α` with values in an ordered field `K` is
a function `p : α → K` with non-negative values summing to one; `IsPMF p` says so.  We keep
it a predicate on plain functions, so that distributions are row vectors and Markov
kernels are Mathlib matrices (`Matrix.rowStochastic`), acting by `Matrix.vecMul`.
(Mathlib's set `stdSimplex K α` states the same condition but is deprecated in favour of
the finitely supported `Convexity.StdSimplex`, which does not act on matrices directly.)

This file defines the total mass `mass w = ∑ a, w a` of a weight function (the
*normalizing constant*) and its normalization `normalize w a = w a / mass w`, and proves
that normalizing non-negative weights of positive mass gives a probability mass function.

Everything is stated over an arbitrary linearly ordered field `K`, so the same theorems
hold over `ℝ` (for limits) and over `ℚ` (for exact, executable computation).

## Main statements

* `SymbolEmergence.mass_pos_iff`: the normalizing constant of non-negative weights is
  positive iff some weight is positive.
* `SymbolEmergence.isPMF_normalize`: normalized weights form a distribution.
-/

namespace SymbolEmergence

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type*} [Fintype α]

/-- `p` is a probability mass function: non-negative and summing to one. -/
def IsPMF (p : α → K) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

lemma IsPMF.nonneg {p : α → K} (hp : IsPMF p) (a : α) : 0 ≤ p a := hp.1 a

lemma IsPMF.sum_eq_one {p : α → K} (hp : IsPMF p) : ∑ a, p a = 1 := hp.2

lemma IsPMF.le_one {p : α → K} (hp : IsPMF p) (a : α) : p a ≤ 1 := by
  rw [← hp.2]
  exact single_le_sum (fun b _ => hp.1 b) (mem_univ a)

/-- A distribution lives on a non-empty type. -/
lemma IsPMF.nonempty {p : α → K} (hp : IsPMF p) : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hp.2
  simp at this

/-- The total mass of a weight function: the normalizing constant. -/
def mass (w : α → K) : K := ∑ a, w a

/-- Normalize a weight function by its total mass.  If the mass is zero this is the zero
function (division by zero is zero in a field), so the useful statements assume
`mass w ≠ 0` or `0 < mass w`. -/
def normalize (w : α → K) : α → K := fun a => w a / mass w

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] lemma normalize_apply (w : α → K) (a : α) : normalize w a = w a / mass w := rfl

lemma mass_nonneg {w : α → K} (hw : ∀ a, 0 ≤ w a) : 0 ≤ mass w :=
  sum_nonneg fun a _ => hw a

/-- **Positivity of the normalizing constant.**  For non-negative weights the total mass
is positive exactly when at least one weight is positive. -/
theorem mass_pos_iff {w : α → K} (hw : ∀ a, 0 ≤ w a) : 0 < mass w ↔ ∃ a, 0 < w a := by
  unfold mass
  rw [sum_pos_iff_of_nonneg fun a _ => hw a]
  simp

lemma mass_pos_of_pos [Nonempty α] {w : α → K} (hw : ∀ a, 0 < w a) : 0 < mass w :=
  (mass_pos_iff fun a => (hw a).le).2 ⟨Classical.arbitrary α, hw _⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma mass_normalize {w : α → K} (h : mass w ≠ 0) : mass (normalize w) = 1 := by
  simp only [mass, normalize_apply]
  rw [← sum_div]
  exact div_self h

lemma normalize_nonneg {w : α → K} (hw : ∀ a, 0 ≤ w a) (a : α) : 0 ≤ normalize w a :=
  div_nonneg (hw a) (mass_nonneg hw)

lemma normalize_pos {w : α → K} (hw : ∀ a, 0 ≤ w a) {a : α} (ha : 0 < w a) :
    0 < normalize w a :=
  div_pos ha ((mass_pos_iff hw).2 ⟨a, ha⟩)

/-- **Normalization gives a distribution.**  Non-negative weights with positive total
mass normalize to a probability mass function. -/
theorem isPMF_normalize {w : α → K} (hw : ∀ a, 0 ≤ w a) (hpos : 0 < mass w) :
    IsPMF (normalize w) :=
  ⟨normalize_nonneg hw, mass_normalize hpos.ne'⟩

lemma IsPMF.mass_eq_one {p : α → K} (hp : IsPMF p) : mass p = 1 := hp.2

lemma IsPMF.normalize_eq {p : α → K} (hp : IsPMF p) : normalize p = p := by
  funext a; simp [hp.mass_eq_one]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A function of total mass one is its own normalization. -/
lemma normalize_eq_self {p : α → K} (hp : mass p = 1) : normalize p = p := by
  funext a; simp [hp]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma mass_const_mul (c : K) (w : α → K) : mass (fun a => c * w a) = c * mass w := by
  simp [mass, mul_sum]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Normalization does not see a non-zero constant factor: unnormalized weights are enough. -/
lemma normalize_const_mul {c : K} (hc : c ≠ 0) (w : α → K) :
    normalize (fun a => c * w a) = normalize w := by
  funext a
  simp only [normalize_apply, mass_const_mul]
  rw [mul_div_mul_left _ _ hc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Reweighting a normalized weight and renormalizing is the same as reweighting the raw
weight and normalizing once. -/
lemma normalize_normalize_mul {w : α → K} (h : mass w ≠ 0) (l : α → K) :
    normalize (normalize w * l) = normalize (w * l) := by
  have : normalize w * l = fun a => (mass w)⁻¹ * (w * l) a := by
    funext a; simp [div_eq_mul_inv]; ring
  rw [this, normalize_const_mul (inv_ne_zero h)]

end SymbolEmergence
