/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.NamingGame.TwoCopy
import LeanSymbolEmergence.Markov.Convergence

/-!
# Counterexample: per-agent copies of the sign break the naming game with learning

A game over `ℚ` with two signs.  Agent `A` has no private state and a fixed likelihood
`(1, 1/2)` for the two signs.  Agent `B` has a binary private state `b` with
`fB w b = 3/4` if `b = w` and `1/4` otherwise.  The prior is uniform.

The posterior marginal of the sign is `(2/3, 1/3)`.

In the two-copy game (`Game.round2`: `A` talks to `B`, `B` learns from its copy, `B`
talks to `A`) the chain has a unique stationary distribution, and under it

* `B`'s copy of the sign has the correct marginal `(2/3, 1/3)`, but
* `A`'s copy has marginal `(350/503, 153/503)`.

So the literal two-copy algorithm, with exact learning steps, does not sample `A`'s sign
from the posterior, however long it runs.  The single-sign chain of
`NamingGame/FullGame.lean` does (`Game.tendsto_tvDist_gibbsRound`).

The proofs are by exact evaluation in `ℚ`, checked by the kernel (`decide +kernel`;
no `native_decide`).
-/

namespace SymbolEmergence.Counterexamples

open Matrix SymbolEmergence.MHNG

/-- The game of the counterexample. -/
def twoCopyGame : Game ℚ Bool Unit Bool where
  prior := fun _ => 1 / 2
  fA := fun w _ => if w then 1 / 2 else 1
  fB := fun w b => if w = b then 3 / 4 else 1 / 4

/-- The stationary distribution of the two-copy round, as computed exactly. -/
def twoCopyStat : State2 Bool Unit Bool → ℚ
  | (false, false, _, false) => 425 / 1006
  | (false, false, _, true) => 269 / 3018
  | (false, true, _, false) => 413 / 6036
  | (false, true, _, true) => 233 / 2012
  | (true, false, _, false) => 39 / 503
  | (true, false, _, true) => 39 / 503
  | (true, true, _, false) => 15 / 1006
  | (true, true, _, true) => 135 / 1006

theorem twoCopyStat_isPMF : IsPMF twoCopyStat := by
  unfold IsPMF; decide +kernel

theorem twoCopyStat_isStationary : IsStationary twoCopyStat twoCopyGame.round2 := by
  unfold IsStationary; decide +kernel

/-- Every transition of the two-copy round has probability at least `1/288`. -/
theorem twoCopyRound_minorization :
    ∀ x y : State2 Bool Unit Bool, (1 / 288 : ℚ) ≤ twoCopyGame.round2 x y := by
  have h : ∀ p : State2 Bool Unit Bool × State2 Bool Unit Bool,
      (1 / 288 : ℚ) ≤ twoCopyGame.round2 p.1 p.2 := by decide +kernel
  exact fun x y => h (x, y)

theorem twoCopyRound_mem_rowStochastic :
    twoCopyGame.round2 ∈ rowStochastic ℚ (State2 Bool Unit Bool) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => le_trans (by norm_num) (twoCopyRound_minorization i j), ?_⟩
  decide +kernel

/-- **The stationary distribution of the two-copy round is unique.** -/
theorem twoCopyStat_unique {ν : State2 Bool Unit Bool → ℚ} (hν : IsPMF ν)
    (hstat : IsStationary ν twoCopyGame.round2) : ν = twoCopyStat :=
  IsStationary.unique_of_minorization twoCopyRound_mem_rowStochastic
    (m := fun _ => 1 / 288) twoCopyRound_minorization (by simp) hν
    twoCopyStat_isPMF hstat twoCopyStat_isStationary

/-- The posterior marginal of the sign `false` is `2/3`. -/
theorem twoCopyGame_signMarginal : twoCopyGame.signMarginal false = 2 / 3 := by
  decide +kernel

/-- Under the stationary law, `B`'s copy of the sign has the posterior marginal. -/
theorem twoCopyStat_margSignB : Game.margSignB twoCopyStat false = 2 / 3 := by
  decide +kernel

/-- Under the stationary law, `A`'s copy of the sign has marginal `350/503`. -/
theorem twoCopyStat_margSignA : Game.margSignA twoCopyStat false = 350 / 503 := by
  decide +kernel

/-- **The two-copy naming game with learning does not sample from the posterior.**
For this game, every stationary distribution of the two-copy round gives `A`'s copy of
the sign a marginal different from the posterior marginal of the sign. -/
theorem twoCopy_margSignA_ne_signMarginal {ν : State2 Bool Unit Bool → ℚ} (hν : IsPMF ν)
    (hstat : IsStationary ν twoCopyGame.round2) :
    Game.margSignA ν false ≠ twoCopyGame.signMarginal false := by
  rw [twoCopyStat_unique hν hstat, twoCopyStat_margSignA, twoCopyGame_signMarginal]
  norm_num

/-- The hypotheses of the single-sign theorems hold for this game, so the difference is
due to the two copies and not to a degenerate model. -/
theorem twoCopyGame_pos :
    (∀ w, 0 < twoCopyGame.prior w) ∧ (∀ w a, 0 < twoCopyGame.fA w a) ∧
      ∀ w b, 0 < twoCopyGame.fB w b := by
  decide +kernel

/-- In contrast, the single-sign round keeps the joint posterior stationary for the same
game. -/
theorem twoCopyGame_gibbsRound_isStationary :
    IsStationary (normalize twoCopyGame.weight) twoCopyGame.gibbsRound :=
  Game.gibbsRound_isStationary twoCopyGame_pos.1 twoCopyGame_pos.2.1 twoCopyGame_pos.2.2

/-! ### Where the two-copy game goes wrong

The steps are examined one at a time on the natural candidate for a two-copy target: the
law in which the private state `b` has its posterior marginal and, given `b`, the two
copies of the sign are independent draws from the conditional posterior `p(w | b)`. -/

/-- The unnormalized joint posterior weight of a sign and `B`'s private state. -/
def twoCopyJoint (w b : Bool) : ℚ := twoCopyGame.prior w * twoCopyGame.fA w () * twoCopyGame.fB w b

/-- The candidate target: `p(b) p(w^A | b) p(w^B | b)`. -/
def twoCopyProduct : State2 Bool Unit Bool → ℚ :=
  normalize fun s =>
    twoCopyJoint s.1 s.2.2.2 * twoCopyJoint s.2.1 s.2.2.2 /
      (twoCopyJoint false s.2.2.2 + twoCopyJoint true s.2.2.2)

/-- Under the candidate target each copy has the posterior marginal of the sign. -/
theorem twoCopyProduct_marginals :
    Game.margSignA twoCopyProduct false = 2 / 3 ∧ Game.margSignB twoCopyProduct false = 2 / 3 := by
  decide +kernel

/-- **Communication keeps the candidate target.**  Both talking steps leave it
invariant (an instance of `Game.talkAB2_isStationary_of_factor`). -/
theorem twoCopyProduct_talk_isStationary :
    IsStationary twoCopyProduct twoCopyGame.talkAB2 ∧
      IsStationary twoCopyProduct twoCopyGame.talkBA2 := by
  unfold IsStationary; decide +kernel

/-- **The learning step destroys it.**  When `B` resamples its private state from its
own copy of the sign, the new private state is tied to `B`'s copy only, while `A`'s copy
was fitted to the old private state. -/
theorem twoCopyProduct_learnB2_not_isStationary :
    ¬ IsStationary twoCopyProduct twoCopyGame.learnB2 := by
  unfold IsStationary; decide +kernel

/-- **The copies do not agree.**  Under the unique stationary law of the two-copy round
the two agents hold different signs with probability `512/1509`. -/
theorem twoCopyStat_disagree :
    (∑ s : State2 Bool Unit Bool, if s.1 = s.2.1 then 0 else twoCopyStat s) = 512 / 1509 := by
  decide +kernel

end SymbolEmergence.Counterexamples
