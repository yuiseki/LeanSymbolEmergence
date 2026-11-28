/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Distributed.MultiAgent

/-!
# Counterexample: repeating two-agent exchanges among three agents

Three agents with the same likelihood `(1, 1/2)` on two signs and a uniform prior.  The
posterior given all three agents' data gives the first sign probability `8/9`.

Let agent `2` listen, with the two-agent acceptance rule, to a speaker chosen at random
between agents `0` and `1`.  Each such exchange is a correct two-agent naming game, but
the chain of agent `2`'s sign has the unique stationary distribution `(4/5, 1/5)`: the
posterior for the data of *two* agents.  The evidence of the third agent never enters.

So repeating pairwise communication among `N` agents does not, by itself, converge to
the collective posterior of all `N`.  The unanimous exchange of
`Distributed/MultiAgent.lean` does, for the same agents
(`unanimous_isStationary_threeAgent`).
-/

namespace SymbolEmergence.Counterexamples

open Matrix

/-- Three agents with the same likelihood: sign `false` is twice as likely as `true`. -/
def threeLik : Fin 3 → Bool → ℚ := fun _ w => if w then 1 / 2 else 1

/-- The uniform prior on two signs. -/
def boolPrior : Bool → ℚ := fun _ => 1 / 2

/-- Agent `2` listens to agent `0` or agent `1`, each with probability `1/2`. -/
def pairwiseKernel : Matrix Bool Bool ℚ :=
  (1 / 2 : ℚ) • exchangeKernel (speakerOf boolPrior (threeLik 0)) (listenerOf (threeLik 2)) +
    (1 - 1 / 2 : ℚ) • exchangeKernel (speakerOf boolPrior (threeLik 1)) (listenerOf (threeLik 2))

/-- The posterior for the data of two agents. -/
def pairPosterior : Bool → ℚ := fun w => if w then 1 / 5 else 4 / 5

/-- The posterior given all three agents' data gives sign `false` probability `8/9`. -/
theorem threeAgent_posterior :
    normalize (groupWeight boolPrior threeLik Finset.univ) false = 8 / 9 := by
  decide +kernel

theorem pairPosterior_isPMF : IsPMF pairPosterior := by
  unfold IsPMF; decide +kernel

theorem pairwiseKernel_isStationary : IsStationary pairPosterior pairwiseKernel := by
  unfold IsStationary; decide +kernel

theorem pairwiseKernel_minorization : ∀ w w' : Bool, (1 / 6 : ℚ) ≤ pairwiseKernel w w' := by
  have h : ∀ p : Bool × Bool, (1 / 6 : ℚ) ≤ pairwiseKernel p.1 p.2 := by decide +kernel
  exact fun w w' => h (w, w')

theorem pairwiseKernel_mem_rowStochastic : pairwiseKernel ∈ rowStochastic ℚ Bool := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => le_trans (by norm_num) (pairwiseKernel_minorization i j), ?_⟩
  decide +kernel

/-- **Pairwise exchanges do not reach the three-agent posterior.**  Every stationary
distribution of the pairwise chain gives sign `false` probability `4/5`, not the `8/9` of
the posterior given all three agents' data. -/
theorem pairwise_ne_threeAgent_posterior {ν : Bool → ℚ} (hν : IsPMF ν)
    (hstat : IsStationary ν pairwiseKernel) :
    ν false = 4 / 5 ∧ ν false ≠ normalize (groupWeight boolPrior threeLik Finset.univ) false := by
  have h : ν = pairPosterior :=
    IsStationary.unique_of_minorization pairwiseKernel_mem_rowStochastic
      (m := fun _ => 1 / 6) pairwiseKernel_minorization (by simp) hν pairPosterior_isPMF hstat
      pairwiseKernel_isStationary
  rw [h, threeAgent_posterior]
  constructor
  · simp [pairPosterior]
  · simp [pairPosterior]; norm_num

/-- For the same three agents, one speaker and two unanimous listeners keep the
three-agent posterior stationary. -/
theorem unanimous_isStationary_threeAgent :
    IsStationary (normalize (groupWeight boolPrior threeLik ({0} ∪ {1, 2})))
      (groupExchange boolPrior threeLik {0} {1, 2}) :=
  groupExchange_isStationary (fun _ => by norm_num [boolPrior])
    (fun _ w => by unfold threeLik; split_ifs <;> norm_num) (by decide)

/-! ### A cycle: evidence that comes back -/

/-- The weight that is stationary when a sign sampled from the posterior of all three
agents is judged once more by agent `0`: agent `0` is counted twice. -/
def cycleWeight : Bool → ℚ := fun w =>
  boolPrior w * (groupLik threeLik Finset.univ w * groupLik threeLik {0} w)

/-- **Double counting on a cycle.**  If the three agents' joint sample is passed back to
agent `0` for acceptance, the stationary law gives sign `false` probability `16/17`, more
confident than the posterior `8/9` given the three agents' data. -/
theorem cycle_double_counts :
    IsStationary (normalize cycleWeight) (groupExchange boolPrior threeLik Finset.univ {0}) ∧
      normalize cycleWeight false = 16 / 17 ∧
      normalize cycleWeight false ≠
        normalize (groupWeight boolPrior threeLik Finset.univ) false := by
  refine ⟨groupExchange_isStationary_overlap (fun _ => by norm_num [boolPrior])
    (fun _ w => by unfold threeLik; split_ifs <;> norm_num) _ _, by decide +kernel, ?_⟩
  rw [threeAgent_posterior]
  have h : normalize cycleWeight false = 16 / 17 := by decide +kernel
  rw [h]; norm_num

end SymbolEmergence.Counterexamples
