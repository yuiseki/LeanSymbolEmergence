/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Markov.Aperiodic
import LeanSymbolEmergence.Markov.MetropolisHastings
import LeanSymbolEmergence.Emergence.Minimal

/-!
# The hypotheses of the main theorems are satisfiable

Concrete instances showing that the theorems of the library are not vacuous.

* `lazyFlip`: a two-state kernel with a zero entry.  It is not strictly positive, so the
  positive-kernel theorem does not apply, but it is irreducible and aperiodic, and the
  general convergence theorem gives convergence to `(1/3, 2/3)`.
* A Metropolis–Hastings chain with an explicit target and proposal.
* The minimal symbol emergence model at `ε = 1/4`, started from a point mass.
-/

namespace SymbolEmergence.Examples

open Matrix Filter Topology

/-- From state `0` move to `1`; from state `1` move to `0` or stay, with probability
`1/2` each. -/
noncomputable def lazyFlip : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1 / 2, 1 / 2]

/-- Its stationary distribution. -/
noncomputable def lazyFlipStat : Fin 2 → ℝ := ![1 / 3, 2 / 3]

theorem lazyFlip_mem_rowStochastic : lazyFlip ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [lazyFlip]
  · fin_cases i <;> simp [lazyFlip, Fin.sum_univ_two]; norm_num

theorem isPMF_lazyFlipStat : IsPMF lazyFlipStat := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [lazyFlipStat]
  · simp [lazyFlipStat, Fin.sum_univ_two]; norm_num

theorem lazyFlip_isStationary : IsStationary lazyFlipStat lazyFlip := by
  funext j
  fin_cases j <;> simp [vecMul_apply', lazyFlip, lazyFlipStat, Fin.sum_univ_two] <;> norm_num

/-- The kernel is not strictly positive. -/
theorem lazyFlip_not_pos : ¬ ∀ i j, 0 < lazyFlip i j := fun h => by
  have := h 0 0
  simp [lazyFlip] at this

theorem lazyFlip_irreducible : ∀ i j, ∃ k, 0 < (lazyFlip ^ k) i j := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨2, by simp [pow_two, Matrix.mul_apply, lazyFlip, Fin.sum_univ_two]⟩
  · exact ⟨1, by simp [lazyFlip]⟩
  · exact ⟨1, by simp [lazyFlip]⟩
  · exact ⟨1, by simp [lazyFlip]⟩

theorem lazyFlip_aperiodic : IsAperiodicAt lazyFlip 1 :=
  isAperiodicAt_of_self_pos (by simp [lazyFlip])

/-- The convergence theorem applies to a kernel that is not strictly positive. -/
theorem lazyFlip_tendsto {μ : Fin 2 → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist (μ ᵥ* lazyFlip ^ n) lazyFlipStat) atTop (𝓝 0) :=
  tendsto_tvDist_of_irreducible_of_aperiodicAt lazyFlip_mem_rowStochastic
    lazyFlip_irreducible lazyFlip_aperiodic hμ isPMF_lazyFlipStat lazyFlip_isStationary

/-! ### Metropolis–Hastings with an explicit target -/

/-- An unnormalized target on three states. -/
def target : Fin 3 → ℝ := ![1, 2, 3]

/-- The uniform proposal on three states. -/
noncomputable def unifProposal : Fin 3 → ℝ := fun _ => 1 / 3

theorem isPMF_unifProposal : IsPMF unifProposal :=
  ⟨fun _ => by norm_num [unifProposal], by simp [unifProposal]⟩

theorem target_pos : ∀ a, 0 < target a := by
  intro a; fin_cases a <;> simp [target]

/-- Metropolis–Hastings for this target converges to `(1/6, 2/6, 3/6)` from any start. -/
example {μ : Fin 3 → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist (μ ᵥ* mhKernel target (indepKernel unifProposal) ^ n)
      (normalize target)) atTop (𝓝 0) :=
  tendsto_tvDist_mhKernel target_pos (indepKernel_mem_rowStochastic isPMF_unifProposal)
    (fun _ _ => by norm_num [unifProposal]) hμ

/-! ### The minimal symbol emergence model, from a definite start -/

open SymbolEmergence.Minimal in
/-- Start with `B` certain of the sign system that gives both objects the sign `false`:
the naming game still converges to the joint posterior. -/
example :
    Tendsto (fun n => tvDist
      ((Pi.single (fun _ => false) 1 : SignSystem → ℝ) ᵥ*
        exchangeKernel (speakerOf prior (likA (1 / 4))) (listenerOf (likB (1 / 4))) ^ n)
      (posterior prior (likA (1 / 4) * likB (1 / 4)))) atTop (𝓝 0) :=
  mhng_tendsto_jointPosterior (by norm_num) (by norm_num)
    ⟨fun s => by by_cases h : s = fun _ => false <;> simp [h],
      by simp⟩

end SymbolEmergence.Examples
