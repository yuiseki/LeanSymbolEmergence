/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Distributed.TwoAgent

/-!
# Limits: what the positive results do not give

## Detailed balance is not convergence

The kernel that never moves is reversible for every weight, and every distribution is
stationary for it; a chain started away from the target stays away
(`one_isReversible`, `not_tendsto_one`).  Convergence needs a mixing condition
(irreducibility and aperiodicity, or positivity), which is a separate hypothesis in
every convergence theorem of this library.

## Agreement is not correctness

Two agents read the state of the world correctly (`true`), but both interpret their
reading with the same wrong sensor model, under which a reading of `true` is evidence
for `false`.  Then:

* each agent alone gives the true state probability `1/4`;
* their joint posterior gives it `1/10`: pooling makes the agents *more* confident in
  the wrong state (`wrong_model_joint_lt_single`);
* with the correct sensor model the same readings would give `9/10`
  (`right_model_joint`);
* the naming game converges to the joint posterior all the same
  (`wrong_model_tendsto`).

The convergence theorems say that the agents reach the posterior implied by their
models and data.  They say nothing about whether the models are right.
-/

namespace SymbolEmergence.Counterexamples

open Matrix Filter Topology

/-! ### Detailed balance without convergence -/

/-- The kernel that never moves is reversible for every weight. -/
theorem one_isReversible {α K : Type*} [Field K] [Fintype α] [DecidableEq α] (π : α → K) :
    IsReversible π (1 : Matrix α α K) := by
  intro x y
  by_cases h : x = y
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- The uniform distribution on two states. -/
noncomputable def halfHalf : Bool → ℝ := fun _ => 1 / 2

/-- The chain that never moves, started at `false`, stays at total variation distance
`1/2` from the uniform distribution. -/
theorem tvDist_one_pow (n : ℕ) :
    tvDist ((Pi.single false 1 : Bool → ℝ) ᵥ* (1 : Matrix Bool Bool ℝ) ^ n) halfHalf = 1 / 2 := by
  rw [one_pow, vecMul_one]
  simp [tvDist, halfHalf, Pi.single_apply]
  norm_num

/-- **A reversible, stationary kernel that does not converge.** -/
theorem not_tendsto_one :
    IsReversible halfHalf (1 : Matrix Bool Bool ℝ) ∧
      ¬ Tendsto (fun n => tvDist ((Pi.single false 1 : Bool → ℝ) ᵥ*
        (1 : Matrix Bool Bool ℝ) ^ n) halfHalf) atTop (𝓝 0) := by
  refine ⟨one_isReversible _, fun h => ?_⟩
  simp only [tvDist_one_pow] at h
  have := tendsto_nhds_unique h tendsto_const_nhds
  norm_num at this

/-! ### Agreement without correctness -/

section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The uniform prior on the state of the world. -/
def worldPrior : Bool → K := fun _ => 1 / 2

/-- The likelihood of a reading `true` under the correct sensor model: the reading is
right with probability `3/4`. -/
def rightLik : Bool → K := fun s => if s then 3 / 4 else 1 / 4

/-- The likelihood of a reading `true` under a wrong sensor model that believes readings
are inverted. -/
def wrongLik : Bool → K := fun s => if s then 1 / 4 else 3 / 4

end

/-- With the correct model, two readings of `true` give the true state probability
`9/10`. -/
theorem right_model_joint :
    posterior (worldPrior (K := ℚ)) (rightLik * rightLik) true = 9 / 10 := by
  decide +kernel

/-- **Pooling under a shared wrong model strengthens the wrong belief**: `1/4` for one
agent, `1/10` for two. -/
theorem wrong_model_joint_lt_single :
    posterior (worldPrior (K := ℚ)) wrongLik true = 1 / 4 ∧
      posterior (worldPrior (K := ℚ)) (wrongLik * wrongLik) true = 1 / 10 := by
  decide +kernel

/-- **The naming game converges to the wrong posterior just as well.** -/
theorem wrong_model_tendsto {μ : Bool → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist
      (μ ᵥ* exchangeKernel (speakerOf worldPrior wrongLik) (listenerOf wrongLik) ^ n)
      (posterior worldPrior (wrongLik * wrongLik))) atTop (𝓝 0) :=
  tendsto_tvDist_exchangeKernel (fun _ => by norm_num [worldPrior])
    (fun s => by unfold wrongLik; split_ifs <;> norm_num)
    (fun s => by unfold wrongLik; split_ifs <;> norm_num) hμ

end SymbolEmergence.Counterexamples
