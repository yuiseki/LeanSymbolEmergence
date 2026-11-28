/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Temporal.SpatialDynamics

/-!
# Counterexamples: spatial factorization is lost by dynamics and by observation

Two binary cells with the uniform law, which is factorized.

* `coupled_dynamics_break_factorization`: one step of a dynamics in which the second
  cell copies the first with noise `1/4` gives a law that is not factorized.
* `relational_observation_breaks_factorization`: observing "the two cells are equal"
  through a sensor that is right with probability `3/4` gives a posterior that is not
  factorized.

So a factorized belief over space is not preserved by time evolution or by Bayesian
updating in general; it is preserved when both act cell by cell
(`Spatial.isProductField_filterStep`).
-/

namespace SymbolEmergence.Counterexamples

open SymbolEmergence.Spatial Matrix

/-- The uniform law on the four fields over two binary cells. -/
def uniformField : (Bool → Bool) → ℚ := fun _ => 1 / 4

/-- The first cell keeps its state; the second becomes a copy of the first, wrong with
probability `1/4`. -/
def copyKernel : Matrix (Bool → Bool) (Bool → Bool) ℚ :=
  Matrix.of fun w w' =>
    if w' false = w false then (if w' true = w false then 3 / 4 else 1 / 4) else 0

/-- A sensor reporting "the two cells are equal", right with probability `3/4`. -/
def equalSensor : (Bool → Bool) → ℚ := fun w => if w false = w true then 3 / 4 else 1 / 4

theorem uniformField_isProductField : IsProductField uniformField :=
  ⟨1 / 4, fun _ _ => 1, fun _ => by simp [uniformField]⟩

theorem copyKernel_mem_rowStochastic : copyKernel ∈ rowStochastic ℚ (Bool → Bool) := by
  rw [mem_rowStochastic_iff_sum]
  have h : ∀ p : (Bool → Bool) × (Bool → Bool), 0 ≤ copyKernel p.1 p.2 := by decide +kernel
  exact ⟨fun i j => h (i, j), by decide +kernel⟩

/-- **Time evolution can destroy spatial factorization.** -/
theorem coupled_dynamics_break_factorization :
    ¬ IsProductField (predict copyKernel uniformField) :=
  not_isProductField_of_det (by decide +kernel)

/-- **Bayesian updating can destroy spatial factorization.** -/
theorem relational_observation_breaks_factorization :
    ¬ IsProductField (posterior uniformField equalSensor) :=
  not_isProductField_of_det (by decide +kernel)

end SymbolEmergence.Counterexamples
