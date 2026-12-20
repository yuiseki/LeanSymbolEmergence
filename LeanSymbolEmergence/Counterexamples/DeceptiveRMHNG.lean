/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Distributed.DeceptiveRecursive

/-!
# Counterexample: a single deceptive agent flips consensus in 3-agent RMHNG

Three agents (`0, 1, 2`) observe binary evidence (`Bool`) with a uniform prior `(1/2, 1/2)`.
All three agents honestly hold likelihood `(2/3, 1/3)` favoring `true`.

* **Honest 3-agent posterior**: `true` has probability `8/9` (`honest_threeAgent_posterior`).
* **Deceptive level-0 speaker (Wallfacer)**: agent `0` fabricates its utterance as
  `(1/10, 9/10)` strongly favoring `false`, while agents `1` and `2` honestly apply MH
  acceptance.  The resulting 3-agent stationary distribution gives `true` probability
  `4/13 < 1/2` (`deceptive_flips_majority`): a single deceptive agent reverses the
  majority consensus of the group.
* **Detailed balance / stationarity failure**: the honest 3-agent posterior `(8/9, 1/9)`
  is strictly *not* stationary for the deceptive exchange (`deceptive_breaks_true_stationarity`).
* **Trust-zero immunity**: setting trust `τ = 0` preserves the listener's initial prior
  `ν₀ = (1/2, 1/2)` identically against the deceptive speaker (`deceptive_trust_zero_immune`).
-/

namespace SymbolEmergence.Counterexamples

open Finset Matrix

/-- Uniform prior on `Bool`. -/
def wallfacerPrior : Bool → ℚ := fun _ => 1 / 2

/-- Honest likelihood shared by all three agents: `2/3` for `true`, `1/3` for `false`. -/
def wallfacerLik : ℕ → Bool → ℚ := fun _ w => if w then 2 / 3 else 1 / 3

/-- Deceptive utterance by agent `0`: `1/10` for `true`, `9/10` for `false`. -/
def wallfacerFake : Bool → ℚ := fun w => if w then 1 / 10 else 9 / 10

lemma wallfacerFake_isPMF : IsPMF wallfacerFake :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The honest 3-agent posterior assigns probability `8/9` to `true`. -/
theorem honest_threeAgent_posterior :
    normalize (groupWeight wallfacerPrior wallfacerLik {0, 1, 2}) true = 8 / 9 := by
  decide +kernel

/-- **A single deceptive agent flips the 3-agent majority consensus.**  When agent `0`
utters `wallfacerFake = (1/10, 9/10)` and honest agents `{1, 2}` apply unanimous MH
acceptance, the stationary distribution assigns `true` probability `4/13 < 1/2` (reversing
the honest consensus of `8/9`). -/
theorem deceptive_flips_majority :
    normalize (fun w => wallfacerFake w * groupLik wallfacerLik {1, 2} w) true = 4 / 13 ∧
      normalize (fun w => wallfacerFake w * groupLik wallfacerLik {1, 2} w) true < 1 / 2 := by
  decide +kernel

/-- **Deception breaks stationarity of the true collective posterior.**  The honest 3-agent
posterior is not stationary under the deceptive exchange. -/
theorem deceptive_breaks_true_stationarity :
    ¬ IsStationary (normalize (groupWeight wallfacerPrior wallfacerLik {0, 1, 2}))
        (deceptiveExchange wallfacerFake wallfacerLik {1, 2}) := by
  intro h
  have htrue := congr_fun h true
  have hne : (normalize (groupWeight wallfacerPrior wallfacerLik {0, 1, 2}) ᵥ*
      deceptiveExchange wallfacerFake wallfacerLik {1, 2}) true ≠
      normalize (groupWeight wallfacerPrior wallfacerLik {0, 1, 2}) true := by
    decide +kernel
  exact hne htrue

/-- Non-vacuity: the deceptive stationary law `4/13` is indeed stationary for the
deceptive exchange. -/
theorem deceptive_stationary_concrete :
    IsStationary (normalize fun w => wallfacerFake w * groupLik wallfacerLik {1, 2} w)
      (deceptiveExchange wallfacerFake wallfacerLik {1, 2}) :=
  deceptiveExchange_isStationary wallfacerFake_isPMF
    (fun _ w => by cases w <;> norm_num [wallfacerLik]) {1, 2}

/-- Non-vacuity of zero-trust immunity on the Wallfacer example. -/
theorem deceptive_trust_zero_immune (T : ℕ) :
    wallfacerPrior ᵥ*
      proposeAccept (indepKernel wallfacerFake)
        (trustAccept 0 (unanimousListener wallfacerLik {1, 2}).accept) ^ T =
      wallfacerPrior :=
  trustAccept_zero_immune
    (indepKernel_mem_rowStochastic wallfacerFake_isPMF)
    (unanimousListener wallfacerLik {1, 2}).accept wallfacerPrior T

end SymbolEmergence.Counterexamples
