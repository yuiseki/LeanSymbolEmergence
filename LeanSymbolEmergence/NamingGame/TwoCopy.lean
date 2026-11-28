/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.NamingGame.FullGame

/-!
# The naming game in which each agent keeps its own copy of the sign

`NamingGame/FullGame.lean` analyses a chain with a single shared sign `w`.  Algorithm 2
of Taniguchi et al. (2023) is written with one copy of the sign per agent: `w^A` and
`w^B`.  When `A` talks to `B`, the listener `B` updates its own copy `w^B`, and `B` then
learns from `w^B`; when `B` talks to `A`, the listener `A` updates `w^A` and then learns
from `w^A`.  This file defines that chain literally, on states `(w^A, w^B, a, b)`.

The two chains are different Markov chains.  `Counterexamples/TwoCopy.lean` shows that
the two-copy chain does not in general have the joint posterior as its stationary law.
-/

namespace SymbolEmergence.MHNG

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {W LA LB : Type*} [Fintype W] [Fintype LA] [Fintype LB]
  [DecidableEq W] [DecidableEq LA] [DecidableEq LB]

/-- The state of the two-copy game: `A`'s copy of the sign, `B`'s copy of the sign, and
the two private states. -/
abbrev State2 (W LA LB : Type*) := W × W × LA × LB

/-- Split off `A`'s copy of the sign. -/
def split2A : State2 W LA LB ≃ W × (W × LA × LB) := Equiv.refl _

/-- Split off `B`'s copy of the sign; the rest is `(w^A, a, b)`. -/
def split2B : State2 W LA LB ≃ W × (W × LA × LB) where
  toFun s := (s.2.1, s.1, s.2.2.1, s.2.2.2)
  invFun t := (t.2.1, t.1, t.2.2.1, t.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Split off `A`'s private state; the rest is `(w^A, w^B, b)`. -/
def split2LA : State2 W LA LB ≃ LA × (W × W × LB) where
  toFun s := (s.2.2.1, s.1, s.2.1, s.2.2.2)
  invFun t := (t.2.1, t.2.2.1, t.1, t.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Split off `B`'s private state; the rest is `(w^A, w^B, a)`. -/
def split2LB : State2 W LA LB ≃ LB × (W × W × LA) where
  toFun s := (s.2.2.2, s.1, s.2.1, s.2.2.1)
  invFun t := (t.2.1, t.2.2.1, t.2.2.2, t.1)
  left_inv _ := rfl
  right_inv _ := rfl

namespace Game

variable (G : Game K W LA LB)

/-- `A` talks to `B`: `B`'s copy of the sign is updated. -/
def talkAB2 : Matrix (State2 W LA LB) (State2 W LA LB) K :=
  liftFiber split2B fun c =>
    exchangeKernel (speakerOf G.prior fun w => G.fA w c.2.1) (listenerOf fun w => G.fB w c.2.2)

/-- `B` resamples its private state given its own copy of the sign. -/
def learnB2 : Matrix (State2 W LA LB) (State2 W LA LB) K :=
  liftFiber split2LB fun c => gibbsKernel (G.fB c.2.1)

/-- `B` talks to `A`: `A`'s copy of the sign is updated. -/
def talkBA2 : Matrix (State2 W LA LB) (State2 W LA LB) K :=
  liftFiber split2A fun c =>
    exchangeKernel (speakerOf G.prior fun w => G.fB w c.2.2) (listenerOf fun w => G.fA w c.2.1)

/-- `A` resamples its private state given its own copy of the sign. -/
def learnA2 : Matrix (State2 W LA LB) (State2 W LA LB) K :=
  liftFiber split2LA fun c => gibbsKernel (G.fA c.1)

/-- One round of the two-copy game, in the order of Algorithm 2 of the paper:
`A` talks to `B`, `B` learns, `B` talks to `A`, `A` learns. -/
def round2 : Matrix (State2 W LA LB) (State2 W LA LB) K :=
  G.talkAB2 * G.learnB2 * G.talkBA2 * G.learnA2

/-- The marginal law of `A`'s copy of the sign. -/
def margSignA (ν : State2 W LA LB → K) (w : W) : K := ∑ wB, ∑ a, ∑ b, ν (w, wB, a, b)

/-- The marginal law of `B`'s copy of the sign. -/
def margSignB (ν : State2 W LA LB → K) (w : W) : K := ∑ wA, ∑ a, ∑ b, ν (wA, w, a, b)

/-- The posterior marginal of the sign in the single-sign model. -/
def signMarginal (w : W) : K := ∑ a, ∑ b, normalize G.weight (w, a, b)

end Game

end SymbolEmergence.MHNG
