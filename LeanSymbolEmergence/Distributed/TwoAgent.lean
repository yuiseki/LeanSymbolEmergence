/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Bayesian.Posterior
import LeanSymbolEmergence.Markov.MetropolisHastings

/-!
# Decentralized Bayesian inference between two agents

Two agents share a latent variable `w : W` (the *sign*).  A prior `prior : W → K` on
signs is common knowledge.  Agent `A` privately holds a local likelihood `likA : W → K`
(the probability, under `A`'s own model, of `A`'s own data given the sign), and agent `B`
privately holds `likB`.

The centralized target is the posterior a single observer with access to both
likelihoods would compute,

  `π(w) ∝ prior w * likA w * likB w`.

In the decentralized protocol the *speaker* utters a sign drawn from its own local
posterior `∝ prior w * lik_speaker w`, and the *listener*, currently holding `w`,
accepts the uttered `w'` with probability `min 1 (lik_listener w' / lik_listener w)`.

## Information interfaces

The two roles are separated as data:

* a `Speaker K W` is only a distribution over signs to utter;
* a `Listener K W` is only an acceptance probability for (current sign, received sign).

`speakerOf prior lik` is a function of the shared prior and *one* agent's likelihood;
`listenerOf lik` is a function of *one* agent's likelihood.  The protocol kernel
`exchangeKernel s l` is a function of a `Speaker` and a `Listener` only.  So, by
construction, the speaker's utterance cannot depend on the listener's private likelihood
or current sign, the listener's decision cannot depend on the speaker's private
likelihood, and the only thing passing from speaker to listener is the sign.
`speakerOf_congr` and `listenerOf_congr` restate this as theorems.

## Main statements

* `mhAccept_eq_listenerOf`: the centralized Metropolis–Hastings acceptance probability
  for the joint target equals the listener's locally computed one.
* `exchangeKernel_eq_mhKernel`: the decentralized protocol and centralized MH have the
  same transition kernel.
* `exchangeKernel_isReversible`, `exchangeKernel_isStationary`: detailed balance and
  stationarity of the joint posterior.
* `exchangeKernel_swap_isStationary`: the same target is preserved when the roles of
  speaker and listener are exchanged.
* `alternating_isStationary`, `mixture_isStationary`: the composition and any mixture of
  the two directions keep the joint posterior stationary.  (The composition is in
  general not reversible; see `Counterexamples.Composition`.)
* `tendsto_tvDist_exchangeKernel`, `tendsto_tvDist_alternating`,
  `tendsto_tvDist_mixture`: convergence to the joint posterior from any initial
  distribution, when prior and likelihoods are strictly positive.
-/

namespace SymbolEmergence

open Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The speaker's interface: a distribution over the sign to utter.  Nothing else is
visible to the protocol. -/
structure Speaker (K : Type*) (W : Type*) where
  /-- The probability of uttering each sign. -/
  utter : W → K

/-- The listener's interface: the probability of accepting a received sign, given the
sign the listener currently holds. -/
structure Listener (K : Type*) (W : Type*) where
  /-- `accept w w'` is the probability of replacing the current sign `w` by the
  received sign `w'`. -/
  accept : W → W → K

/-- The speaker built from the shared prior and one agent's local likelihood: it utters
a sign drawn from its local posterior. -/
def speakerOf (prior lik : W → K) : Speaker K W := ⟨posterior prior lik⟩

/-- The listener built from one agent's local likelihood: it accepts with the ratio of
its own likelihoods of the received and the current sign. -/
def listenerOf (lik : W → K) : Listener K W := ⟨fun w w' => min 1 (lik w' / lik w)⟩

/-- **Locality of the speaker.**  The utterance distribution is determined by the shared
prior and the speaker's own likelihood. -/
theorem speakerOf_congr {prior prior' lik lik' : W → K} (hp : prior = prior')
    (hl : lik = lik') : speakerOf prior lik = speakerOf prior' lik' := by rw [hp, hl]

/-- **Locality of the listener.**  The acceptance rule is determined by the listener's
own likelihood. -/
theorem listenerOf_congr {lik lik' : W → K} (hl : lik = lik') :
    listenerOf lik = listenerOf lik' := by rw [hl]

/-- One exchange of the protocol as a transition kernel on the listener's sign: the
speaker utters `w'`, the listener accepts it or keeps `w`. -/
def exchangeKernel (s : Speaker K W) (l : Listener K W) : Matrix W W K :=
  Matrix.of fun w w' =>
    s.utter w' * l.accept w w' + if w = w' then ∑ v, s.utter v * (1 - l.accept w v) else 0

lemma exchangeKernel_apply (s : Speaker K W) (l : Listener K W) (w w' : W) :
    exchangeKernel s l w w' =
      s.utter w' * l.accept w w' +
        if w = w' then ∑ v, s.utter v * (1 - l.accept w v) else 0 := rfl

/-- **Acceptance.**  Moving to a different sign happens exactly when the speaker utters
it and the listener accepts it. -/
lemma exchangeKernel_apply_of_ne (s : Speaker K W) (l : Listener K W) {w w' : W}
    (h : w ≠ w') : exchangeKernel s l w w' = s.utter w' * l.accept w w' := by
  simp [exchangeKernel_apply, h]

/-- **Rejection.**  The listener keeps its sign when the speaker utters the same sign and
it is accepted, or when any utterance is rejected. -/
lemma exchangeKernel_apply_self (s : Speaker K W) (l : Listener K W) (w : W) :
    exchangeKernel s l w w =
      s.utter w * l.accept w w + ∑ v, s.utter v * (1 - l.accept w v) := by
  simp [exchangeKernel_apply]

/-- The unnormalized centralized target `prior w * likA w * likB w`. -/
def jointWeight (prior likA likB : W → K) : W → K := fun w => prior w * likA w * likB w

lemma jointWeight_comm (prior likA likB : W → K) :
    jointWeight prior likA likB = jointWeight prior likB likA := by
  funext w; simp only [jointWeight]; ring

/-- The centralized posterior given both agents' data is the normalized joint weight. -/
lemma normalize_jointWeight (prior likA likB : W → K) :
    normalize (jointWeight prior likA likB) = posterior prior (likA * likB) := by
  unfold posterior jointWeight
  congr 1; funext w; simp only [Pi.mul_apply]; ring

/-- By definition, the protocol kernel is a Metropolis–Hastings-shaped kernel whose
acceptance rule is supplied by the listener. -/
lemma exchangeKernel_mhAccept (π q : W → K) :
    exchangeKernel ⟨q⟩ ⟨mhAccept π (indepKernel q)⟩ = mhKernel π (indepKernel q) := rfl

variable {prior likA likB : W → K}

/-- **Acceptance equivalence.**  The Metropolis–Hastings acceptance probability for the
centralized joint target, with the speaker's local posterior as proposal, equals the
acceptance probability the listener computes from its own likelihood alone.  It is
enough that the current and the proposed sign lie in the support of the speaker's
proposal. -/
theorem mhAccept_eq_listenerOf (hZ : evidence prior likA ≠ 0) {w w' : W}
    (hw : prior w * likA w ≠ 0) (hw' : prior w' * likA w' ≠ 0) :
    mhAccept (jointWeight prior likA likB) (indepKernel (speakerOf prior likA).utter) w w' =
      (listenerOf likB).accept w w' := by
  simp only [mhAccept, listenerOf, speakerOf, indepKernel_apply, jointWeight, posterior_apply]
  congr 1
  have h1 := left_ne_zero_of_mul hw
  have h2 := right_ne_zero_of_mul hw
  have h3 := left_ne_zero_of_mul hw'
  have h4 := right_ne_zero_of_mul hw'
  by_cases hb : likB w = 0
  · simp [hb]
  · field_simp

/-- **Kernel equivalence.**  If the speaker's local posterior weight is non-zero
everywhere, one exchange of the decentralized protocol has exactly the transition kernel
of centralized Metropolis–Hastings for the joint target. -/
theorem exchangeKernel_eq_mhKernel (hA : ∀ w, prior w * likA w ≠ 0)
    (hZ : evidence prior likA ≠ 0) :
    exchangeKernel (speakerOf prior likA) (listenerOf likB) =
      mhKernel (jointWeight prior likA likB) (indepKernel (speakerOf prior likA).utter) := by
  have h : listenerOf likB = ⟨mhAccept (jointWeight prior likA likB)
      (indepKernel (speakerOf prior likA).utter)⟩ := by
    unfold listenerOf
    congr 1
    funext w w'
    exact (mhAccept_eq_listenerOf hZ (hA w) (hA w')).symm
  rw [← exchangeKernel_mhAccept, h]

section Positive

variable (hp : ∀ w, 0 < prior w) (hA : ∀ w, 0 < likA w) (hB : ∀ w, 0 < likB w)
include hp hA

lemma speakerOf_isPMF [Nonempty W] : IsPMF (speakerOf prior likA).utter :=
  isPMF_posterior (fun w => (hp w).le) (fun w => (hA w).le) (evidence_pos_of_pos hp hA)

private lemma exchange_eq [Nonempty W] :
    exchangeKernel (speakerOf prior likA) (listenerOf likB) =
      mhKernel (jointWeight prior likA likB) (indepKernel (speakerOf prior likA).utter) :=
  exchangeKernel_eq_mhKernel (fun w => (mul_pos (hp w) (hA w)).ne')
    (evidence_pos_of_pos hp hA).ne'

include hB

lemma jointWeight_pos (w : W) : 0 < jointWeight prior likA likB w :=
  mul_pos (mul_pos (hp w) (hA w)) (hB w)

/-- The protocol kernel is a stochastic kernel. -/
theorem exchangeKernel_mem_rowStochastic [Nonempty W] :
    exchangeKernel (speakerOf prior likA) (listenerOf likB) ∈ rowStochastic K W := by
  rw [exchange_eq hp hA]
  exact mhKernel_mem_rowStochastic (fun w => (jointWeight_pos hp hA hB w).le)
    (indepKernel_mem_rowStochastic (speakerOf_isPMF hp hA))

/-- **Detailed balance** of the joint weight for the decentralized protocol. -/
theorem exchangeKernel_isReversible [Nonempty W] :
    IsReversible (jointWeight prior likA likB)
      (exchangeKernel (speakerOf prior likA) (listenerOf likB)) := by
  rw [exchange_eq hp hA]
  exact mhKernel_isReversible (fun w => (jointWeight_pos hp hA hB w).le)
    fun _ w' => (speakerOf_isPMF hp hA).1 w'

/-- **The centralized posterior is stationary for the decentralized protocol.** -/
theorem exchangeKernel_isStationary [Nonempty W] :
    IsStationary (posterior prior (likA * likB))
      (exchangeKernel (speakerOf prior likA) (listenerOf likB)) := by
  rw [← normalize_jointWeight]
  exact ((exchangeKernel_isReversible hp hA hB).isStationary
    (exchangeKernel_mem_rowStochastic hp hA hB)).normalize

/-- **Role exchange preserves the target.**  With `B` speaking and `A` listening, the
same centralized posterior is stationary. -/
theorem exchangeKernel_swap_isStationary [Nonempty W] :
    IsStationary (posterior prior (likA * likB))
      (exchangeKernel (speakerOf prior likB) (listenerOf likA)) := by
  rw [mul_comm]
  exact exchangeKernel_isStationary hp hB hA

/-- **Alternating the roles preserves the target**: `A` speaks to `B`, then `B` speaks
to `A`. -/
theorem alternating_isStationary [Nonempty W] :
    IsStationary (posterior prior (likA * likB))
      (exchangeKernel (speakerOf prior likA) (listenerOf likB) *
        exchangeKernel (speakerOf prior likB) (listenerOf likA)) :=
  (exchangeKernel_isStationary hp hA hB).mul (exchangeKernel_swap_isStationary hp hA hB)

/-- **Randomly choosing the roles preserves the target**: with probability `t`, `A`
speaks to `B`, otherwise `B` speaks to `A`. -/
theorem mixture_isStationary [Nonempty W] (t : K) :
    IsStationary (posterior prior (likA * likB))
      (t • exchangeKernel (speakerOf prior likA) (listenerOf likB) +
        (1 - t) • exchangeKernel (speakerOf prior likB) (listenerOf likA)) :=
  (exchangeKernel_isStationary hp hA hB).convexCombo
    (exchangeKernel_swap_isStationary hp hA hB) t

/-- The mixture of the two directions is even reversible. -/
theorem mixture_isReversible [Nonempty W] (t : K) :
    IsReversible (jointWeight prior likA likB)
      (t • exchangeKernel (speakerOf prior likA) (listenerOf likB) +
        (1 - t) • exchangeKernel (speakerOf prior likB) (listenerOf likA)) := by
  refine (exchangeKernel_isReversible hp hA hB).convexCombo ?_ t
  rw [jointWeight_comm]
  exact exchangeKernel_isReversible hp hB hA

/-- Every transition of the protocol has positive probability. -/
theorem exchangeKernel_pos [Nonempty W] (w w' : W) :
    0 < exchangeKernel (speakerOf prior likA) (listenerOf likB) w w' := by
  rw [exchange_eq hp hA]
  exact mhKernel_pos (jointWeight_pos hp hA hB)
    (fun _ v => posterior_pos (fun w => (hp w).le) (fun w => (hA w).le) (hp v) (hA v)) w w'

/-- The centralized posterior is a distribution. -/
theorem isPMF_jointPosterior [Nonempty W] : IsPMF (posterior prior (likA * likB)) :=
  isPMF_posterior (fun w => (hp w).le) (fun w => (mul_pos (hA w) (hB w)).le)
    (evidence_pos_of_pos hp fun w => mul_pos (hA w) (hB w))

end Positive

/-! ### Convergence -/

section Convergence

variable {prior likA likB : W → ℝ} (hp : ∀ w, 0 < prior w) (hA : ∀ w, 0 < likA w)
  (hB : ∀ w, 0 < likB w) {μ : W → ℝ} (hμ : IsPMF μ)
include hp hA hB hμ

/-- **Convergence of the decentralized protocol.**  With strictly positive prior and
likelihoods, repeating the exchange `A → B` drives the law of the listener's sign to the
centralized posterior in total variation, from any initial distribution. -/
theorem tendsto_tvDist_exchangeKernel :
    Tendsto (fun n => tvDist
      (μ ᵥ* exchangeKernel (speakerOf prior likA) (listenerOf likB) ^ n)
      (posterior prior (likA * likB))) atTop (𝓝 0) := by
  have := hμ.nonempty
  exact tendsto_tvDist_of_pos (exchangeKernel_mem_rowStochastic hp hA hB)
    (exchangeKernel_pos hp hA hB) hμ (isPMF_jointPosterior hp hA hB)
    (exchangeKernel_isStationary hp hA hB)

/-- **Convergence when the roles alternate.** -/
theorem tendsto_tvDist_alternating :
    Tendsto (fun n => tvDist
      (μ ᵥ* (exchangeKernel (speakerOf prior likA) (listenerOf likB) *
        exchangeKernel (speakerOf prior likB) (listenerOf likA)) ^ n)
      (posterior prior (likA * likB))) atTop (𝓝 0) := by
  have := hμ.nonempty
  refine tendsto_tvDist_of_pos
    (mul_mem (exchangeKernel_mem_rowStochastic hp hA hB)
      (exchangeKernel_mem_rowStochastic hp hB hA)) (fun w w' => ?_) hμ
    (isPMF_jointPosterior hp hA hB) (alternating_isStationary hp hA hB)
  rw [Matrix.mul_apply]
  exact sum_pos (fun v _ => mul_pos (exchangeKernel_pos hp hA hB w v)
    (exchangeKernel_pos hp hB hA v w')) univ_nonempty

/-- **Convergence when the roles are chosen at random** with any fixed probability
`t ∈ [0, 1]`. -/
theorem tendsto_tvDist_mixture {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun n => tvDist
      (μ ᵥ* (t • exchangeKernel (speakerOf prior likA) (listenerOf likB) +
        (1 - t) • exchangeKernel (speakerOf prior likB) (listenerOf likA)) ^ n)
      (posterior prior (likA * likB))) atTop (𝓝 0) := by
  have := hμ.nonempty
  refine tendsto_tvDist_of_pos
    (convexCombo_mem_rowStochastic (exchangeKernel_mem_rowStochastic hp hA hB)
      (exchangeKernel_mem_rowStochastic hp hB hA) ht0 ht1) (fun w w' => ?_) hμ
    (isPMF_jointPosterior hp hA hB) (mixture_isStationary hp hA hB t)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 := exchangeKernel_pos hp hA hB w w'
  have h2 := exchangeKernel_pos hp hB hA w w'
  rcases ht0.eq_or_lt with h | h
  · subst h; simpa using h2
  · exact add_pos_of_pos_of_nonneg (mul_pos h h1) (mul_nonneg (sub_nonneg.2 ht1) h2.le)

end Convergence

end SymbolEmergence
