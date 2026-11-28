/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Markov.Fiber
import LeanSymbolEmergence.Distributed.TwoAgent

/-!
# The naming game with learning: joint inference of signs and private states

`NamingGame/MHNG.lean` treats the communication step with each agent's internal state
held fixed.  Here the internal states are part of the chain.

## Model

The state is a triple `(w, a, b)`: the shared sign `w : W`, everything private to agent
`A` (`a : LA`: its internal representation, its dictionary or model parameters, …) and
everything private to agent `B` (`b : LB`).  The joint weight factorizes as

  `weight (w, a, b) = prior w * fA w a * fB w b`,

that is, the two agents' private variables interact only through the sign.  In the
generative model of Taniguchi et al. (2023), for one object and with the observations
fixed, `a = (z^A, φ^A, θ^A)` and
`fA w a = P(φ^A) P(θ^A) P(z^A ∣ w, φ^A) P(o^A ∣ z^A, θ^A)`, and `normalize weight` is
`P(w, z, θ, φ ∣ o)`.

## Steps of the game

* `talkAB`: `A` utters `w' ∼ ∝ prior w' * fA w' a`; `B` accepts with probability
  `min 1 (fB w' b / fB w b)`.  The private states are unchanged.
* `updateA U`: `A` changes its private state by a kernel `U w` that depends on the
  current sign only (and on nothing of `B`).  `gibbsA` is the special case of exact
  resampling from `∝ fA w ·`; in the paper this is "learning" and "perception".

## Main statements

* `talkAB_isReversible`, `talkAB_isStationary`: communication leaves the joint weight
  invariant.
* `updateA_isStationary`: **a local update that is correct locally is correct
  globally.**  If `U w` leaves `fA w ·` invariant for every sign `w`, a statement about
  agent `A`'s own model alone, then the update leaves the joint weight invariant.
* `round_isStationary`: one round (`A` talks, `B` updates, `B` talks, `A` updates), with
  arbitrary locally correct updates, leaves the joint posterior invariant.  For exact
  conditionals this is Theorem 1 of the paper in its single-sign form.
* `gibbsRound_pos`, `tendsto_tvDist_gibbsRound`: with exact resampling and positive
  factors, every transition of a round has positive probability, and the game converges
  in total variation to the joint posterior of signs and private states.

## What this does not say

The hypothesis of `updateA_isStationary` is exact invariance.  A learning step that only
approximates the conditional (variational inference, a few gradient steps) does not
satisfy it, and nothing here applies to it.

The state has a single sign `w`.  Algorithm 2 of the paper keeps one copy per agent;
see `docs/limitations.md`.
-/

namespace SymbolEmergence.MHNG

open Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {W LA LB : Type*} [Fintype W] [Fintype LA] [Fintype LB]
  [DecidableEq W] [DecidableEq LA] [DecidableEq LB]

/-- A two-agent naming game with private states: a prior on signs and, for each agent,
the joint weight of its private state (and data) given the sign. -/
structure Game (K : Type*) (W LA LB : Type*) where
  /-- Prior on the shared sign. -/
  prior : W → K
  /-- `fA w a`: weight of `A`'s private state `a`, with `A`'s data, given the sign. -/
  fA : W → LA → K
  /-- `fB w b`: weight of `B`'s private state `b`, with `B`'s data, given the sign. -/
  fB : W → LB → K

/-- The state of the game: the sign and the two private states. -/
abbrev State (W LA LB : Type*) := W × LA × LB

/-- Split a state as (sign; private states). -/
def splitW : State W LA LB ≃ W × (LA × LB) := Equiv.refl _

/-- Split a state as (`A`'s private state; sign and `B`'s private state). -/
def splitA : State W LA LB ≃ LA × (W × LB) where
  toFun s := (s.2.1, s.1, s.2.2)
  invFun t := (t.2.1, t.1, t.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Split a state as (`B`'s private state; sign and `A`'s private state). -/
def splitB : State W LA LB ≃ LB × (W × LA) where
  toFun s := (s.2.2, s.1, s.2.1)
  invFun t := (t.2.1, t.2.2, t.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The marginal distribution of the shared sign. -/
def margSign (μ : State W LA LB → K) : W → K := fun w => ∑ a, ∑ b, μ (w, a, b)

omit [DecidableEq W] [DecidableEq LA] [DecidableEq LB] in
/-- Forgetting the private states does not increase total variation distance. -/
theorem tvDist_margSign_le (μ ν : State W LA LB → K) :
    tvDist (margSign μ) (margSign ν) ≤ tvDist μ ν := by
  unfold tvDist
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  calc ∑ w, |margSign μ w - margSign ν w|
      = ∑ w, |∑ a, ∑ b, (μ (w, a, b) - ν (w, a, b))| := by
        simp only [margSign, sum_sub_distrib]
    _ ≤ ∑ w, ∑ a, ∑ b, |μ (w, a, b) - ν (w, a, b)| :=
        sum_le_sum fun w _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun a _ => abs_sum_le_sum_abs _ _)
    _ = ∑ x, |μ x - ν x| := by simp only [Fintype.sum_prod_type]

/-- If the joint law of sign and private states converges, so does the law of the
sign. -/
theorem tendsto_tvDist_margSign {μ : ℕ → State W LA LB → ℝ} {π : State W LA LB → ℝ}
    (h : Tendsto (fun n => tvDist (μ n) π) atTop (𝓝 0)) :
    Tendsto (fun n => tvDist (margSign (μ n)) (margSign π)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => tvDist_nonneg _ _) (fun n => tvDist_margSign_le (μ n) π) h

namespace Game

variable (G : Game K W LA LB)

/-- The unnormalized joint posterior weight of a state. -/
def weight : State W LA LB → K := fun s => G.prior s.1 * G.fA s.1 s.2.1 * G.fB s.1 s.2.2

/-- `A` talks to `B`: the sign is updated by the two-agent exchange, with `A`'s local
likelihood `fA · a` and `B`'s local likelihood `fB · b`. -/
def talkAB : Matrix (State W LA LB) (State W LA LB) K :=
  liftFiber splitW fun c =>
    exchangeKernel (speakerOf G.prior fun w => G.fA w c.1) (listenerOf fun w => G.fB w c.2)

/-- `B` talks to `A`. -/
def talkBA : Matrix (State W LA LB) (State W LA LB) K :=
  liftFiber splitW fun c =>
    exchangeKernel (speakerOf G.prior fun w => G.fB w c.2) (listenerOf fun w => G.fA w c.1)

/-- `A` updates its private state by a kernel that depends only on the current sign. -/
def updateA (_G : Game K W LA LB) (U : W → Matrix LA LA K) :
    Matrix (State W LA LB) (State W LA LB) K :=
  liftFiber splitA fun c => U c.1

/-- `B` updates its private state by a kernel that depends only on the current sign. -/
def updateB (_G : Game K W LA LB) (U : W → Matrix LB LB K) :
    Matrix (State W LA LB) (State W LA LB) K :=
  liftFiber splitB fun c => U c.1

/-- `A` resamples its private state exactly from its conditional given the sign. -/
def gibbsA : Matrix (State W LA LB) (State W LA LB) K := G.updateA fun w => gibbsKernel (G.fA w)

/-- `B` resamples its private state exactly from its conditional given the sign. -/
def gibbsB : Matrix (State W LA LB) (State W LA LB) K := G.updateB fun w => gibbsKernel (G.fB w)

/-- One round: `A` talks to `B`, `B` updates, `B` talks to `A`, `A` updates. -/
def round (UA : W → Matrix LA LA K) (UB : W → Matrix LB LB K) :
    Matrix (State W LA LB) (State W LA LB) K :=
  G.talkAB * G.updateB UB * G.talkBA * G.updateA UA

variable {G}

section Positive

variable (hp : ∀ w, 0 < G.prior w) (hA : ∀ w a, 0 < G.fA w a) (hB : ∀ w b, 0 < G.fB w b)
include hp hA hB

lemma weight_pos (s : State W LA LB) : 0 < G.weight s :=
  mul_pos (mul_pos (hp _) (hA _ _)) (hB _ _)

/-- **Communication is reversible for the joint weight** of signs and private states. -/
theorem talkAB_isReversible [Nonempty W] : IsReversible G.weight G.talkAB :=
  liftFiber_isReversible fun c =>
    exchangeKernel_isReversible hp (fun w => hA w c.1) (fun w => hB w c.2)

theorem talkAB_mem_rowStochastic [Nonempty W] : G.talkAB ∈ rowStochastic K (State W LA LB) :=
  liftFiber_mem_rowStochastic fun c =>
    exchangeKernel_mem_rowStochastic hp (fun w => hA w c.1) (fun w => hB w c.2)

/-- **Communication leaves the joint weight invariant.** -/
theorem talkAB_isStationary [Nonempty W] : IsStationary G.weight G.talkAB :=
  (talkAB_isReversible hp hA hB).isStationary (talkAB_mem_rowStochastic hp hA hB)

theorem talkBA_isReversible [Nonempty W] : IsReversible G.weight G.talkBA :=
  liftFiber_isReversible fun c => by
    have h := exchangeKernel_isReversible hp (fun w => hB w c.2) (fun w => hA w c.1)
    rwa [jointWeight_comm] at h

theorem talkBA_mem_rowStochastic [Nonempty W] : G.talkBA ∈ rowStochastic K (State W LA LB) :=
  liftFiber_mem_rowStochastic fun c =>
    exchangeKernel_mem_rowStochastic hp (fun w => hB w c.2) (fun w => hA w c.1)

theorem talkBA_isStationary [Nonempty W] : IsStationary G.weight G.talkBA :=
  (talkBA_isReversible hp hA hB).isStationary (talkBA_mem_rowStochastic hp hA hB)

end Positive

/-- **A locally correct update is globally correct** (agent `A`).  If for every sign
`w` the kernel `U w` leaves `A`'s own conditional weight `fA w ·` invariant, then
updating `A`'s private state leaves the joint weight invariant.  The hypothesis involves
only `A`'s model; nothing about `B` or the prior is assumed. -/
theorem updateA_isStationary {U : W → Matrix LA LA K}
    (hU : ∀ w, IsStationary (G.fA w) (U w)) : IsStationary G.weight (G.updateA U) := by
  unfold updateA
  refine liftFiber_isStationary fun (c : W × LB) => ?_
  have h := (hU c.1).const_mul (G.prior c.1 * G.fB c.1 c.2)
  have e : (fun a => G.weight (splitA.symm (a, c))) =
      fun a => G.prior c.1 * G.fB c.1 c.2 * G.fA c.1 a := by
    funext a; simp only [weight, splitA, Equiv.coe_fn_symm_mk]; ring
  rw [e]
  exact h

/-- **A locally correct update is globally correct** (agent `B`). -/
theorem updateB_isStationary {U : W → Matrix LB LB K}
    (hU : ∀ w, IsStationary (G.fB w) (U w)) : IsStationary G.weight (G.updateB U) := by
  unfold updateB
  refine liftFiber_isStationary fun (c : W × LA) => ?_
  have h := (hU c.1).const_mul (G.prior c.1 * G.fA c.1 c.2)
  have e : (fun b => G.weight (splitB.symm (b, c))) =
      fun b => G.prior c.1 * G.fA c.1 c.2 * G.fB c.1 b := by
    funext b; simp only [weight, splitB, Equiv.coe_fn_symm_mk]
  rw [e]
  exact h

/-- **One round of the naming game with learning leaves the joint posterior
invariant**, for any local updates that are exactly invariant for the agents' own
conditionals. -/
theorem round_isStationary [Nonempty W] (hp : ∀ w, 0 < G.prior w)
    (hA : ∀ w a, 0 < G.fA w a) (hB : ∀ w b, 0 < G.fB w b) {UA : W → Matrix LA LA K}
    {UB : W → Matrix LB LB K} (hUA : ∀ w, IsStationary (G.fA w) (UA w))
    (hUB : ∀ w, IsStationary (G.fB w) (UB w)) :
    IsStationary (normalize G.weight) (G.round UA UB) :=
  ((((talkAB_isStationary hp hA hB).mul (updateB_isStationary hUB)).mul
    (talkBA_isStationary hp hA hB)).mul (updateA_isStationary hUA)).normalize

/-! ### Exact resampling: positivity and convergence -/

/-- One round with exact (Gibbs) resampling of both private states. -/
def gibbsRound (G : Game K W LA LB) : Matrix (State W LA LB) (State W LA LB) K :=
  G.round (fun w => gibbsKernel (G.fA w)) (fun w => gibbsKernel (G.fB w))

lemma talkAB_apply_same (G : Game K W LA LB) (w w' : W) (a : LA) (b : LB) :
    G.talkAB (w, a, b) (w', a, b) =
      exchangeKernel (speakerOf G.prior fun w => G.fA w a) (listenerOf fun w => G.fB w b)
        w w' := by
  simp [talkAB, liftFiber_apply, splitW]

lemma talkBA_apply_same (G : Game K W LA LB) (w w' : W) (a : LA) (b : LB) :
    G.talkBA (w, a, b) (w', a, b) =
      exchangeKernel (speakerOf G.prior fun w => G.fB w b) (listenerOf fun w => G.fA w a)
        w w' := by
  simp [talkBA, liftFiber_apply, splitW]

lemma gibbsA_apply_same (G : Game K W LA LB) (w : W) (a a' : LA) (b : LB) :
    G.gibbsA (w, a, b) (w, a', b) = normalize (G.fA w) a' := by
  simp [gibbsA, updateA, liftFiber_apply, splitA, gibbsKernel]

lemma gibbsB_apply_same (G : Game K W LA LB) (w : W) (a : LA) (b b' : LB) :
    G.gibbsB (w, a, b) (w, a, b') = normalize (G.fB w) b' := by
  simp [gibbsB, updateB, liftFiber_apply, splitB, gibbsKernel]

/-- A product of non-negative matrices is positive at `(x, y)` as soon as one
intermediate state gives a positive path. -/
lemma mul_apply_pos {ι : Type*} [Fintype ι] {M N : Matrix ι ι K} (hM : ∀ i j, 0 ≤ M i j)
    (hN : ∀ i j, 0 ≤ N i j) {x z y : ι} (h1 : 0 < M x z) (h2 : 0 < N z y) :
    0 < (M * N) x y := by
  rw [Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos h1 h2)
    (single_le_sum (f := fun l => M x l * N l y) (fun l _ => mul_nonneg (hM x l) (hN l y))
      (mem_univ z))

section Gibbs

variable [Nonempty W] [Nonempty LA] [Nonempty LB] (hp : ∀ w, 0 < G.prior w)
  (hA : ∀ w a, 0 < G.fA w a) (hB : ∀ w b, 0 < G.fB w b)
include hp hA hB

omit [Nonempty W] [Nonempty LB] hp hB in
theorem gibbsA_mem_rowStochastic : G.gibbsA ∈ rowStochastic K (State W LA LB) :=
  liftFiber_mem_rowStochastic fun (c : W × LB) =>
    gibbsKernel_mem_rowStochastic (fun a => (hA c.1 a).le) (mass_pos_of_pos (hA c.1))

omit [Nonempty W] [Nonempty LA] hp hA in
theorem gibbsB_mem_rowStochastic : G.gibbsB ∈ rowStochastic K (State W LA LB) :=
  liftFiber_mem_rowStochastic fun (c : W × LA) =>
    gibbsKernel_mem_rowStochastic (fun b => (hB c.1 b).le) (mass_pos_of_pos (hB c.1))

/-- The Gibbs round is a stochastic kernel. -/
theorem gibbsRound_mem_rowStochastic : G.gibbsRound ∈ rowStochastic K (State W LA LB) :=
  mul_mem (mul_mem (mul_mem (talkAB_mem_rowStochastic hp hA hB) (gibbsB_mem_rowStochastic hB))
    (talkBA_mem_rowStochastic hp hA hB)) (gibbsA_mem_rowStochastic hA)

/-- **The joint posterior is stationary for the Gibbs round.** -/
theorem gibbsRound_isStationary : IsStationary (normalize G.weight) G.gibbsRound :=
  round_isStationary hp hA hB
    (fun w => gibbsKernel_isStationary (fun a => (hA w a).le) (mass_pos_of_pos (hA w)))
    (fun w => gibbsKernel_isStationary (fun b => (hB w b).le) (mass_pos_of_pos (hB w)))

/-- **Every transition of a Gibbs round has positive probability.**  From `(w, a, b)`
one reaches `(w', a', b')` by: `B` accepts `w'`, `B` resamples to `b'`, `A` keeps `w'`,
`A` resamples to `a'`. -/
theorem gibbsRound_pos (x y : State W LA LB) : 0 < G.gibbsRound x y := by
  obtain ⟨w, a, b⟩ := x
  obtain ⟨w', a', b'⟩ := y
  have nn := fun {M : Matrix (State W LA LB) (State W LA LB) K} (h : M ∈ rowStochastic K _)
    (i j : State W LA LB) => nonneg_of_mem_rowStochastic h (i := i) (j := j)
  have s1 := talkAB_mem_rowStochastic hp hA hB
  have s2 := gibbsB_mem_rowStochastic (hB := hB)
  have s3 := talkBA_mem_rowStochastic hp hA hB
  have s4 := gibbsA_mem_rowStochastic (hA := hA)
  have h1 : 0 < G.talkAB (w, a, b) (w', a, b) := by
    rw [talkAB_apply_same]
    exact exchangeKernel_pos hp (fun w => hA w a) (fun w => hB w b) w w'
  have h2 : 0 < G.gibbsB (w', a, b) (w', a, b') := by
    rw [gibbsB_apply_same]
    exact normalize_pos (fun b => (hB w' b).le) (hB w' b')
  have h3 : 0 < G.talkBA (w', a, b') (w', a, b') := by
    rw [talkBA_apply_same]
    exact exchangeKernel_pos hp (fun w => hB w b') (fun w => hA w a) w' w'
  have h4 : 0 < G.gibbsA (w', a, b') (w', a', b') := by
    rw [gibbsA_apply_same]
    exact normalize_pos (fun a => (hA w' a).le) (hA w' a')
  exact mul_apply_pos (nn (mul_mem (mul_mem s1 s2) s3)) (nn s4)
    (mul_apply_pos (nn (mul_mem s1 s2)) (nn s3) (mul_apply_pos (nn s1) (nn s2) h1 h2) h3) h4

/-- The joint posterior of sign and private states is a probability distribution. -/
theorem isPMF_normalize_weight : IsPMF (normalize G.weight) :=
  isPMF_normalize (fun s => (weight_pos hp hA hB s).le) (mass_pos_of_pos (weight_pos hp hA hB))

end Gibbs

/-- **The naming game with learning converges to the joint posterior.**  With a positive
prior and positive private factors, and exact resampling of the private states, the law
of the state `(w, a, b)` converges in total variation to the joint posterior
`∝ prior w * fA w a * fB w b` from every initial distribution. -/
theorem tendsto_tvDist_gibbsRound {G : Game ℝ W LA LB} (hp : ∀ w, 0 < G.prior w)
    (hA : ∀ w a, 0 < G.fA w a) (hB : ∀ w b, 0 < G.fB w b) {μ : State W LA LB → ℝ}
    (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist (μ ᵥ* G.gibbsRound ^ n) (normalize G.weight)) atTop (𝓝 0) := by
  obtain ⟨⟨w, a, b⟩⟩ := hμ.nonempty
  have : Nonempty W := ⟨w⟩
  have : Nonempty LA := ⟨a⟩
  have : Nonempty LB := ⟨b⟩
  exact tendsto_tvDist_of_pos (gibbsRound_mem_rowStochastic hp hA hB) (gibbsRound_pos hp hA hB)
    hμ (isPMF_normalize_weight hp hA hB) (gibbsRound_isStationary hp hA hB)

end Game

end SymbolEmergence.MHNG
