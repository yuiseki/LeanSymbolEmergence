/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Pi
import LeanSymbolEmergence.Temporal.Trajectory

/-!
# Spatial fields as the state of a temporal model

The state of the temporal model is a field `Cell → S`.  A law over fields is *fully
factorized* if it is, up to a constant, a product of one function per cell.

## Main statements

* `isProductField_predict`: dynamics that move every cell independently
  (`siteKernel`) keep a factorized law factorized.
* `IsProductField.mul_site`, `isProductField_posterior`, `isProductField_filterStep`:
  so do observations that read one cell each.  Under both conditions the filter can be
  run cell by cell.
* `not_isProductField_of_det`: a criterion for two binary cells.

Neither condition is automatic.  `Counterexamples/Factorization.lean` shows that a
dynamics in which one cell influences another, or an observation of a relation between
two cells, turns a factorized law into one that is not factorized.  After such a step
the belief has to be represented jointly over the cells involved.
-/

namespace SymbolEmergence.Spatial

open Finset Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Cell S : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype S]

/-- A law over fields that is a constant times a product of one function per cell. -/
def IsProductField (μ : (Cell → S) → K) : Prop :=
  ∃ (c : K) (g : Cell → S → K), ∀ w, μ w = c * ∏ x, g x (w x)

/-- The kernel that moves every cell independently, cell `x` by `t x`. -/
def siteKernel (t : Cell → Matrix S S K) : Matrix (Cell → S) (Cell → S) K :=
  Matrix.of fun w w' => ∏ x, t x (w x) (w' x)

/-- A kernel that moves every cell by a stochastic kernel is stochastic. -/
theorem siteKernel_mem_rowStochastic [DecidableEq S] {t : Cell → Matrix S S K}
    (ht : ∀ x, t x ∈ rowStochastic K S) : siteKernel t ∈ rowStochastic K (Cell → S) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun w w' => prod_nonneg fun x _ => nonneg_of_mem_rowStochastic (ht x), fun w => ?_⟩
  simp only [siteKernel, Matrix.of_apply]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  exact prod_eq_one fun x _ => sum_row_of_mem_rowStochastic (ht x) (w x)

/-- **Independent dynamics keep a factorized law factorized.** -/
theorem isProductField_predict {μ : (Cell → S) → K} (hμ : IsProductField μ)
    (t : Cell → Matrix S S K) : IsProductField (predict (siteKernel t) μ) := by
  obtain ⟨c, g, hg⟩ := hμ
  refine ⟨c, fun x s' => ∑ s, g x s * t x s s', fun w' => ?_⟩
  simp only [predict, vecMul_apply', siteKernel, Matrix.of_apply, hg]
  rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  exact sum_congr rfl fun w _ => by rw [prod_mul_distrib, mul_assoc]

omit [DecidableEq Cell] [Fintype S] [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Observations of single cells keep a factorized law factorized** (unnormalized). -/
theorem IsProductField.mul_site {μ : (Cell → S) → K} (hμ : IsProductField μ)
    (l : Cell → S → K) : IsProductField fun w => μ w * ∏ x, l x (w x) := by
  obtain ⟨c, g, hg⟩ := hμ
  exact ⟨c, fun x s => g x s * l x s, fun w => by
    simp only [hg, prod_mul_distrib, mul_assoc]⟩

/-- The posterior of a factorized law after observations of single cells is
factorized. -/
theorem isProductField_posterior {μ : (Cell → S) → K} (hμ : IsProductField μ)
    (l : Cell → S → K) :
    IsProductField (posterior μ fun w => ∏ x, l x (w x)) := by
  obtain ⟨c, g, hg⟩ := hμ.mul_site l
  refine ⟨c / evidence μ (fun w => ∏ x, l x (w x)), g, fun w => ?_⟩
  have h := hg w
  simp only at h
  rw [posterior_apply, h]
  ring

/-- **Cell-wise dynamics and cell-wise observations: the filter stays factorized.** -/
theorem isProductField_filterStep {μ : (Cell → S) → K} (hμ : IsProductField μ)
    (t : Cell → Matrix S S K) (l : Cell → S → K) :
    IsProductField (filterStep (siteKernel t) μ fun w => ∏ x, l x (w x)) :=
  isProductField_posterior (isProductField_predict hμ t) l

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A criterion for two binary cells: a factorized law has
`μ(0,0) μ(1,1) = μ(0,1) μ(1,0)`. -/
theorem not_isProductField_of_det {μ : (Bool → Bool) → K}
    (h : μ (fun _ => false) * μ (fun _ => true) ≠ μ id * μ not) : ¬ IsProductField μ := by
  rintro ⟨c, g, hg⟩
  apply h
  simp only [hg, Fintype.prod_bool, id, Bool.not_false, Bool.not_true]
  ring

end SymbolEmergence.Spatial
