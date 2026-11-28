/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Markov.Support
import LeanSymbolEmergence.Spatial.FactorGraph

/-!
# Counterexamples: a hard constraint splits the support for local updates

Two binary cells with the hard constraint "the two cells are equal": the factor is `1`
on equal cells and `0` otherwise.  The posterior is uniform on the two constant fields.

* `single_cell_sweep_stuck`: the sweep of single-cell Gibbs updates leaves the point
  mass at each constant field invariant.  From "both false" the chain never reaches
  "both true": changing one cell alone always violates the constraint.  The support has
  two components for single-cell updates, the stationary distribution is not unique,
  and the posterior is not reached.
* `single_cell_sweep_not_posterior`: in particular the point mass, which is stationary,
  is not the posterior.
* `block_update_exact`: updating both cells together as one block samples the posterior
  in one step from every field, including fields that violate the constraint.

The model is correct in both cases, and each single-cell update has the posterior in
detailed balance (`Spatial.localGibbs_isReversible`).  What fails is reachability.
-/

namespace SymbolEmergence.Counterexamples

open SymbolEmergence.Spatial Matrix Finset

/-- One factor: the two cells must be equal. -/
def equalConstraint : Unit → Factor ℚ Bool Bool :=
  fun _ => Factor.pair false true fun s s' => if s = s' then 1 else 0

/-- The posterior: uniform on the two constant fields. -/
theorem equalConstraint_posterior :
    normalize (weight equalConstraint) = fun w => if w false = w true then 1 / 2 else 0 := by
  decide +kernel

/-- First cell `false`, then cell `true`. -/
def singleCellSweep : Matrix (Bool → Bool) (Bool → Bool) ℚ :=
  sweep (localGibbs equalConstraint) [{false}, {true}]

/-- The point mass at the constant field with value `b`. -/
def constMass (b : Bool) : (Bool → Bool) → ℚ := fun w => if w = fun _ => b then 1 else 0

/-- **Single-cell updates cannot cross from one constant field to the other.**  Both
point masses are stationary for the sweep. -/
theorem single_cell_sweep_stuck :
    IsStationary (constMass false) singleCellSweep ∧
      IsStationary (constMass true) singleCellSweep := by
  unfold IsStationary; decide +kernel

/-- The stationary point mass is not the posterior. -/
theorem single_cell_sweep_not_posterior :
    constMass false ≠ normalize (weight equalConstraint) := by
  decide +kernel

/-- The posterior is stationary too: it is one of several stationary distributions. -/
theorem single_cell_sweep_posterior_stationary :
    IsStationary (normalize (weight equalConstraint)) singleCellSweep := by
  unfold IsStationary; decide +kernel

/-- **A block update repairs it.**  Resampling both cells together draws from the
posterior in one step, from every field. -/
theorem block_update_exact :
    ∀ w w' : Bool → Bool,
      localGibbs equalConstraint univ w w' = normalize (weight equalConstraint) w' := by
  have h : ∀ p : (Bool → Bool) × (Bool → Bool),
      localGibbs equalConstraint univ p.1 p.2 = normalize (weight equalConstraint) p.2 := by
    decide +kernel
  exact fun w w' => h (w, w')

end SymbolEmergence.Counterexamples
