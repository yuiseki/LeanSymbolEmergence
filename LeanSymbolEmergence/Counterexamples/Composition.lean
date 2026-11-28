/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Markov.Basic

/-!
# Counterexample: composing reversible kernels need not give a reversible kernel

Stationarity is preserved by composition (`IsStationary.mul`), detailed balance is not.
On three states with the uniform weight, the two transpositions `(0 1)` and `(1 2)`, as
deterministic kernels, are each reversible; their composition is a 3-cycle, which is
stationary for the uniform weight but not reversible.

So for a naming game in which the two directions of communication alternate, the joint
posterior is stationary for a full round, but the round kernel is in general not
reversible.
-/

namespace SymbolEmergence.Counterexamples

open Matrix

/-- The deterministic kernel "swap states 0 and 1". -/
def swap01 : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]

/-- The deterministic kernel "swap states 1 and 2". -/
def swap12 : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

/-- The uniform weight. -/
def unif : Fin 3 → ℚ := fun _ => 1

theorem swap01_mem_rowStochastic : swap01 ∈ rowStochastic ℚ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [swap01]
  · fin_cases i <;> simp [swap01, Fin.sum_univ_three]

theorem swap12_mem_rowStochastic : swap12 ∈ rowStochastic ℚ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [swap12]
  · fin_cases i <;> simp [swap12, Fin.sum_univ_three]

theorem swap01_isReversible : IsReversible unif swap01 := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [swap01, unif]

theorem swap12_isReversible : IsReversible unif swap12 := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [swap12, unif]

/-- The composition is still stationary, as `IsStationary.mul` guarantees. -/
theorem swap01_mul_swap12_isStationary : IsStationary unif (swap01 * swap12) :=
  (swap01_isReversible.isStationary swap01_mem_rowStochastic).mul
    (swap12_isReversible.isStationary swap12_mem_rowStochastic)

/-- **Composition does not preserve detailed balance.** -/
theorem swap01_mul_swap12_not_isReversible : ¬ IsReversible unif (swap01 * swap12) := by
  intro h
  have := h 0 1
  simp [swap01, swap12, unif, Matrix.mul_apply, Fin.sum_univ_three] at this

end SymbolEmergence.Counterexamples
