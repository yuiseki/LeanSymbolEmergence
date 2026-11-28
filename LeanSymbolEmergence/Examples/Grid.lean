/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Spatial.Field

/-!
# A two-by-two grid observed by two agents

Each of the four cells of a `2 × 2` grid has an unknown binary state; the prior over
the sixteen fields is uniform.  A reading of a cell is wrong with probability `1/4`.

* Agent `A` observes the top row, cells `(0,0)` and `(0,1)`, and reads `true` on both.
* Agent `B` observes the left column, cells `(0,0)` and `(1,0)`, and reads `true` on
  `(0,0)` and `false` on `(1,0)`.

Exact posterior probabilities that a cell is `true`, over `ℚ`:

| cell | observed by | `A` alone | `A` and `B` |
|---|---|---|---|
| `(0,0)` | both | 3/4 | 9/10 |
| `(0,1)` | `A` | 3/4 | 3/4 |
| `(1,0)` | `B` | 1/2 | 1/4 |
| `(1,1)` | nobody | 1/2 | 1/2 |

The decentralized exchange converges to the centralized posterior
(`grid_exchange_tendsto`).  Moving `A`'s footprint to other cells while keeping its
readings changes the posterior (`moved_footprint_ne`): that is a change of the
observation model and not a relabelling of coordinates.
-/

namespace SymbolEmergence.Examples

open SymbolEmergence.Spatial Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The cells of a `2 × 2` grid. -/
abbrev Grid := Fin 2 × Fin 2

/-- The uniform prior over the sixteen binary fields. -/
def gridPrior : (Grid → Bool) → K := fun _ => 1 / 16

/-- A reading is correct with probability `3/4`. -/
def noisy (s o : Bool) : K := if o = s then 3 / 4 else 1 / 4

/-- Agent `A`: the top row, both read `true`. -/
def sensorA : Sensor K Grid Bool Bool := ⟨{(0, 0), (0, 1)}, noisy, fun _ => true⟩

/-- Agent `B`: the left column, `(0,0)` read `true` and `(1,0)` read `false`. -/
def sensorB : Sensor K Grid Bool Bool :=
  ⟨{(0, 0), (1, 0)}, noisy, fun c => decide (c = (0, 0))⟩

/-- `A`'s readings attached to a different footprint. -/
def sensorAMoved : Sensor K Grid Bool Bool := ⟨{(1, 1), (0, 1)}, noisy, fun _ => true⟩

/-- The probability under `p` that cell `c` is `true`. -/
def cellProb (p : (Grid → Bool) → K) (c : Grid) : K := ∑ f, if f c then p f else 0

/-! ### Exact values over `ℚ` -/

theorem cellProb_A_00 :
    cellProb (posterior gridPrior (sensorA (K := ℚ)).lik) (0, 0) = 3 / 4 := by
  decide +kernel

theorem cellProb_AB_00 :
    cellProb (posterior gridPrior ((sensorA (K := ℚ)).lik * sensorB.lik)) (0, 0) = 9 / 10 := by
  decide +kernel

theorem cellProb_AB_10 :
    cellProb (posterior gridPrior ((sensorA (K := ℚ)).lik * sensorB.lik)) (1, 0) = 1 / 4 := by
  decide +kernel

/-- The cell that nobody observes stays at its prior probability. -/
theorem cellProb_AB_11 :
    cellProb (posterior gridPrior ((sensorA (K := ℚ)).lik * sensorB.lik)) (1, 1) = 1 / 2 := by
  decide +kernel

/-- **Moving a footprint is not a relabelling.**  With the same readings attached to
other cells, the posterior of cell `(0,0)` is different. -/
theorem moved_footprint_ne :
    cellProb (posterior gridPrior (sensorAMoved (K := ℚ)).lik) (0, 0) ≠
      cellProb (posterior gridPrior (sensorA (K := ℚ)).lik) (0, 0) := by
  decide +kernel

/-! ### Decentralized inference over `ℝ` -/

lemma noisy_pos (s o : Bool) : (0 : K) < noisy s o := by
  unfold noisy; split_ifs <;> norm_num

/-- The exchange protocol between the two agents converges to the centralized posterior
of the field, from any initial distribution over fields. -/
theorem grid_exchange_tendsto {μ : (Grid → Bool) → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist
      (μ ᵥ* exchangeKernel (speakerOf gridPrior sensorA.lik) (listenerOf sensorB.lik) ^ n)
      (posterior gridPrior (sensorA.lik * sensorB.lik))) atTop (𝓝 0) :=
  tendsto_tvDist_spatial_exchange (fun _ => by norm_num [gridPrior]) noisy_pos noisy_pos hμ

end SymbolEmergence.Examples
