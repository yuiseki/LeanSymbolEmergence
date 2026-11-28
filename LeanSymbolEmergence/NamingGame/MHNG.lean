/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Distributed.TwoAgent

/-!
# The Metropolis–Hastings naming game (communication step)

This file formalizes the communication step of the Metropolis–Hastings naming game
(MHNG) of Taniguchi, Yoshida, Taniguchi and Hagiwara, *Emergent communication through
Metropolis–Hastings naming game with deep generative models* (arXiv:2205.12392;
Advanced Robotics 37(19), 2023), for one object `d`, with finite sign, representation
and observation spaces.

## Correspondence with the paper (arXiv v2, Section 2, Algorithm 1, Appendix A.1)

| Paper | Here |
|---|---|
| sign `w_d` (shared latent variable) | `w : W` |
| prior `P(w_d)` | `prior : W → K` |
| internal representation `z_d^*` | `Agent.rep : Z` |
| observation `o_d^*` | `Agent.obs : O` |
| local model `P(z_d^* | w_d, φ^*)` | `Agent.repGivenSign : W → Z → K` |
| local model `P(o_d^* | z_d^*, θ^*)` | `Agent.obsGivenRep : Z → O → K` |
| speaker's proposal `P(w_d | z_d^Sp, φ^Sp)` | `Agent.speaker prior` |
| listener's ratio `min(1, P(z_d^Li | φ^Li, w^Sp) / P(z_d^Li | φ^Li, w^Li))` | `Agent.listener` |
| MH-communication (Algorithm 1) | `communication prior sp li` |
| target `P(w_d | z_d^Sp, z_d^Li, φ^Sp, φ^Li)` | `signPosterior prior A B` |

The two agents may have different representation types `ZA`, `ZB` and observation types
`OA`, `OB`: nothing relates one agent's internal representation to the other's.

The *shared representation* is the sign `w`.  *Communication* is the kernel
`communication`; *acceptance* and *rejection* are its two branches
(`exchangeKernel_apply_of_ne`, `exchangeKernel_apply_self`).

## What is and is not covered

The paper's Theorem 1 states that the whole naming game, including the agents' updates
of `z`, `θ`, `φ` (*learning* and *perception*), "is a Metropolis–Hastings sampler of
`P(w, z, θ, φ | o)`", and its Appendix A.1 derives the acceptance ratio.  The paper does
not state detailed balance, stationarity or convergence.  This file proves, for the
communication step with `z`, `φ` held fixed:

* `mhng_acceptance_eq`: the ratio derivation of Appendix A.1 (Eqs. (7)–(12)),
  with its positivity side conditions made explicit;
* `mhng_kernel_eq`, `mhng_isReversible`, `mhng_isStationary`, `mhng_tendsto`,
  `mhng_swap_isStationary`: kernel equality with centralized MH, detailed balance,
  stationarity, convergence and role exchange.  These go beyond what the paper states,
  under the positivity assumptions written in each theorem.

The agents' learning and perception steps are not part of this file.
`signPosteriorGivenObs_eq` records why the communication step may ignore the
observations: given the internal representations, they carry no further information
about the sign.
-/

namespace SymbolEmergence.MHNG

open Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {ZA ZB OA OB : Type*}

/-- An agent of the naming game, for one object: its local probabilistic model and its
current internal representation and observation of the object.

The fields are private to the agent; the protocol reaches them only through
`Agent.speaker` and `Agent.listener`. -/
structure Agent (K : Type*) (W : Type*) (Z : Type*) (O : Type*) where
  /-- Local model `P(z | w, φ)`: probability of an internal representation given the
  sign. -/
  repGivenSign : W → Z → K
  /-- Local model `P(o | z, θ)`: probability of an observation given the internal
  representation. -/
  obsGivenRep : Z → O → K
  /-- The agent's current internal representation `z` of the object. -/
  rep : Z
  /-- The agent's observation `o` of the object. -/
  obs : O

/-- The agent's local likelihood of a sign: `P(z | w, φ)` at its own current
representation `z`. -/
def Agent.lik {Z O : Type*} (a : Agent K W Z O) (w : W) : K := a.repGivenSign w a.rep

/-- As a speaker, the agent utters a sign drawn from `P(w | z, φ) ∝ P(w) P(z | w, φ)`. -/
def Agent.speaker {Z O : Type*} (prior : W → K) (a : Agent K W Z O) : Speaker K W :=
  speakerOf prior a.lik

/-- As a listener, the agent accepts the received sign `w'` in place of its current
sign `w` with probability `min 1 (P(z | w', φ) / P(z | w, φ))`. -/
def Agent.listener {Z O : Type*} (a : Agent K W Z O) : Listener K W := listenerOf a.lik

/-- MH-communication (Algorithm 1 of the paper) as a transition kernel on the listener's
sign.  The speaker and the listener may have different representation and observation
types. -/
def communication {ZS OS ZL OL : Type*} (prior : W → K) (sp : Agent K W ZS OS)
    (li : Agent K W ZL OL) : Matrix W W K :=
  exchangeKernel (sp.speaker prior) li.listener

/-- The target of the communication step: `P(w | z^A, z^B, φ^A, φ^B)`. -/
def signPosterior (prior : W → K) (A : Agent K W ZA OA) (B : Agent K W ZB OB) : W → K :=
  posterior prior (A.lik * B.lik)

/-- The posterior of the sign given internal representations *and* observations,
`P(w | z^A, z^B, o^A, o^B, φ, θ) ∝ P(w) ∏_* P(z^* | w, φ^*) P(o^* | z^*, θ^*)`. -/
def signPosteriorGivenObs (prior : W → K) (A : Agent K W ZA OA) (B : Agent K W ZB OB) :
    W → K :=
  normalize fun w => prior w * (A.repGivenSign w A.rep * A.obsGivenRep A.rep A.obs) *
    (B.repGivenSign w B.rep * B.obsGivenRep B.rep B.obs)

variable {prior : W → K} {A : Agent K W ZA OA} {B : Agent K W ZB OB}

omit [DecidableEq W] in
/-- **Observations are screened off by internal representations.**  Given `z^A`, `z^B`,
the observations do not change the posterior of the sign, so the communication step
needs no access to them. -/
theorem signPosteriorGivenObs_eq (hA : A.obsGivenRep A.rep A.obs ≠ 0)
    (hB : B.obsGivenRep B.rep B.obs ≠ 0) :
    signPosteriorGivenObs prior A B = signPosterior prior A B := by
  unfold signPosteriorGivenObs signPosterior posterior
  rw [← normalize_const_mul (mul_ne_zero hA hB) (prior * (A.lik * B.lik))]
  congr 1
  funext w
  simp only [Pi.mul_apply, Agent.lik]
  ring

/-- **Acceptance equivalence** (Appendix A.1, Eqs. (7)–(12) of the paper).  The
Metropolis–Hastings acceptance probability for the target
`P(w | z^Sp, z^Li, φ^Sp, φ^Li)` with proposal `P(w | z^Sp, φ^Sp)` is the listener's
ratio, whenever the current and the proposed sign have non-zero probability under the
speaker's proposal. -/
theorem mhng_acceptance_eq (hZ : evidence prior A.lik ≠ 0) {w w' : W}
    (hw : prior w * A.lik w ≠ 0) (hw' : prior w' * A.lik w' ≠ 0) :
    mhAccept (jointWeight prior A.lik B.lik) (indepKernel (A.speaker prior).utter) w w' =
      B.listener.accept w w' :=
  mhAccept_eq_listenerOf hZ hw hw'

/-- **Kernel equivalence.**  MH-communication has the transition kernel of centralized
Metropolis–Hastings for the joint target. -/
theorem mhng_kernel_eq (hA : ∀ w, prior w * A.lik w ≠ 0) (hZ : evidence prior A.lik ≠ 0) :
    communication prior A B =
      mhKernel (jointWeight prior A.lik B.lik) (indepKernel (A.speaker prior).utter) :=
  exchangeKernel_eq_mhKernel hA hZ

section Positive

variable (hp : ∀ w, 0 < prior w) (hA : ∀ w, 0 < A.lik w) (hB : ∀ w, 0 < B.lik w)
include hp hA hB

/-- MH-communication is a stochastic kernel. -/
theorem mhng_mem_rowStochastic [Nonempty W] :
    communication prior A B ∈ rowStochastic K W :=
  exchangeKernel_mem_rowStochastic hp hA hB

/-- **Detailed balance** for MH-communication. -/
theorem mhng_isReversible [Nonempty W] :
    IsReversible (jointWeight prior A.lik B.lik) (communication prior A B) :=
  exchangeKernel_isReversible hp hA hB

/-- **The joint posterior of the sign is stationary** for MH-communication. -/
theorem mhng_isStationary [Nonempty W] :
    IsStationary (signPosterior prior A B) (communication prior A B) :=
  exchangeKernel_isStationary hp hA hB

/-- **Role exchange preserves the posterior.** -/
theorem mhng_swap_isStationary [Nonempty W] :
    IsStationary (signPosterior prior A B) (communication prior B A) :=
  exchangeKernel_swap_isStationary hp hA hB

/-- One round of the game, `A` talks to `B` and then `B` talks to `A`, keeps the joint
posterior stationary. -/
theorem mhng_round_isStationary [Nonempty W] :
    IsStationary (signPosterior prior A B)
      (communication prior A B * communication prior B A) :=
  alternating_isStationary hp hA hB

/-- The joint posterior of the sign is a probability distribution. -/
theorem isPMF_signPosterior [Nonempty W] : IsPMF (signPosterior prior A B) :=
  isPMF_jointPosterior hp hA hB

end Positive

section Convergence

variable {prior : W → ℝ} {A : Agent ℝ W ZA OA} {B : Agent ℝ W ZB OB}
  (hp : ∀ w, 0 < prior w) (hA : ∀ w, 0 < A.lik w) (hB : ∀ w, 0 < B.lik w)
  {μ : W → ℝ} (hμ : IsPMF μ)
include hp hA hB hμ

/-- **MHNG converges to the joint posterior.**  With a positive prior and positive local
likelihoods, repeated MH-communication from `A` to `B` drives the law of the listener's
sign to `P(w | z^A, z^B, φ^A, φ^B)` in total variation, from any initial distribution. -/
theorem mhng_tendsto :
    Tendsto (fun n => tvDist (μ ᵥ* communication prior A B ^ n) (signPosterior prior A B))
      atTop (𝓝 0) :=
  tendsto_tvDist_exchangeKernel hp hA hB hμ

/-- **Convergence of full rounds** (`A` to `B`, then `B` to `A`). -/
theorem mhng_round_tendsto :
    Tendsto (fun n => tvDist
      (μ ᵥ* (communication prior A B * communication prior B A) ^ n)
      (signPosterior prior A B)) atTop (𝓝 0) :=
  tendsto_tvDist_alternating hp hA hB hμ

end Convergence

end SymbolEmergence.MHNG
