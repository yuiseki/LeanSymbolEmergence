/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Bayesian.Evidence

/-!
# Provenance: what goes wrong without it, and what it repairs

A binary latent variable with a uniform prior and three primitive observations, each
with likelihood `(3/4, 1/4)` for (`true`, `false`).  The correct posterior probability of
`true` given all three is `27/28`.

* Two data products with different names, `{0, 1}` and `{0, 2}`, share the primitive
  observation `0`.  Used as independent evidence they give `81/82`
  (`shared_source_naive`), used with their provenance `27/28` (`shared_source_aware`).
  Different identifiers of the products do not make them independent.
* Around a ring of three agents, with the first agent's evidence arriving again at the
  end, fusion of provenance sets still gives `27/28` (`ring_fusion_exact`); compare
  `Counterexamples.cycle_double_counts`, where the same situation without provenance
  gives `16/17`.
* A synthetic datum generated from an observation that the receiver does not otherwise
  have is evidence (`synthetic_of_unknown_source_informative`): the statement
  "synthetic data adds nothing" needs its condition.
-/

namespace SymbolEmergence.Counterexamples

open Finset

/-- Three primitive observations with the same likelihood. -/
def provLik : Fin 3 → Bool → ℚ := fun _ w => if w then 3 / 4 else 1 / 4

/-- A uniform prior. -/
def provPrior : Bool → ℚ := fun _ => 1 / 2

/-- Product one, derived from the observations `0` and `1`. -/
def productA : Datum (Fin 3) := .derived (.bundle (.prim 0) (.prim 1))

/-- Product two, derived from the observations `0` and `2`. -/
def productB : Datum (Fin 3) := .derived (.bundle (.prim 0) (.prim 2))

/-- With provenance, the two products together are the three observations. -/
theorem shared_source_aware :
    posterior provPrior ((Datum.bundle productA productB).awareLik provLik) true = 27 / 28 := by
  decide +kernel

/-- Treated as independent, the shared observation is counted twice. -/
theorem shared_source_naive :
    posterior provPrior ((Datum.bundle productA productB).naiveLik provLik) true = 81 / 82 := by
  decide +kernel

/-- **Different names, common source.**  Two derived products with a common primitive
observation, used as independent evidence, give a wrong posterior. -/
theorem shared_source_ne :
    posterior provPrior ((Datum.bundle productA productB).naiveLik provLik) ≠
      posterior provPrior ((Datum.bundle productA productB).awareLik provLik) := by
  intro h
  have := congrFun h true
  rw [shared_source_aware, shared_source_naive] at this
  norm_num at this

/-- The centralized posterior given the three observations. -/
theorem centralized_three : evPosterior provPrior provLik univ true = 27 / 28 := by
  decide +kernel

/-- **Fusion of provenance sets is exact around a ring.**  The evidence of the first
agent arrives twice; the fused knowledge is still the three observations. -/
theorem ring_fusion_exact :
    evPosterior provPrior provLik (fuseAll [{0}, {1}, {2}, {0}]) true = 27 / 28 := by
  decide +kernel

/-- **Synthetic data about something unknown is evidence.**  A datum derived from an
observation the receiver does not have moves the posterior away from the prior. -/
theorem synthetic_of_unknown_source_informative :
    evPosterior provPrior provLik (Datum.derived (.prim 0)).support ≠ provPrior := by
  decide +kernel

end SymbolEmergence.Counterexamples
