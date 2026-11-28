/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Distributed.TwoAgent

/-!
# Decentralized Bayesian inference among `N` agents

Agents are indexed by a type `ι`; agent `i` privately holds a likelihood
`lik i : W → K`.  For a group `s : Finset ι` the group weight is

  `groupWeight prior lik s w = prior w * ∏ i ∈ s, lik i w`,

whose normalization is the posterior a central observer with the data of all agents in
`s` would compute.

## One exchange between a speaking group and a listening group

* The *speaking group* `s` utters a sign drawn exactly from its own group posterior
  `∝ groupWeight prior lik s` (`groupSpeaker`).  For a single agent, `s = {i}`, this is
  the two-agent speaker.  For a larger group it is an *idealization*: it assumes the
  group can sample exactly from its joint posterior.
* Every agent `j` of the *listening group* `t` independently accepts with its own local
  ratio `min 1 (lik j w' / lik j w)`, and the sign is adopted only if all of them accept
  (`unanimousListener`).

## Main statements

* `groupExchange_isReversible`, `groupExchange_isStationary`: for disjoint `s` and `t`
  the exchange is reversible and stationary for the posterior of the union `s ∪ t`.
  Only non-negativity is needed for detailed balance.
* `tendsto_tvDist_groupExchange`: with positive prior and likelihoods it converges to
  that posterior.
* `groupExchange_isReversible_overlap`, `groupExchange_isStationary_overlap`: if the two
  groups overlap, the exchange is still reversible, but for the weight in which the
  shared agents' likelihoods are squared.  A sign that carries an agent's evidence and
  is then judged again by the same agent, as on a cycle of a communication graph, has
  that evidence counted twice.

Two special cases:

* `t = {j}`: the inductive step of the recursive naming game of Inukai et al. (2023),
  *under the assumption that the inner game returns an exact, state-independent sample
  of the `s`-posterior*.  The finite-iteration recursive game does not satisfy that
  assumption and is not covered.
* `s = {i}`, `t` = everyone else: a single speaker and unanimous listeners sample
  exactly from the `N`-agent posterior, with no recursion and no inner iterations.
  The acceptance probability is a product of local factors, the "factorized" form of
  Metropolis–Hastings known from delayed-acceptance MCMC; it accepts less often than
  the centralized rule `min 1 (∏ ratios)` but needs only one bit from each listener.

All chains here have a single sign shared by the whole group.
-/

namespace SymbolEmergence

open Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {ι : Type*}

/-- `a * min 1 (b / a) = min a b` for non-negative `a`, `b`, including `a = 0`. -/
lemma mul_min_one_div {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : a * min 1 (b / a) = min a b := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, min_eq_left hb]
  · rw [mul_min_of_nonneg _ _ ha, mul_one, mul_div_cancel₀ _ h.ne']

/-- A sufficient condition for detailed balance of an exchange kernel: the accepted
flows are symmetric. -/
theorem exchangeKernel_isReversible_of_flow {π : W → K} {s : Speaker K W} {l : Listener K W}
    (h : ∀ w w', π w * (s.utter w' * l.accept w w') = π w' * (s.utter w * l.accept w' w)) :
    IsReversible π (exchangeKernel s l) := by
  intro w w'
  by_cases hw : w = w'
  · subst hw; rfl
  · rw [exchangeKernel_apply_of_ne s l hw, exchangeKernel_apply_of_ne s l (Ne.symm hw)]
    exact h w w'

/-- An exchange kernel is stochastic when the speaker utters from a distribution and the
listener's acceptance is a probability. -/
theorem exchangeKernel_mem_rowStochastic_of {s : Speaker K W} {l : Listener K W}
    (hs : IsPMF s.utter) (h0 : ∀ w w', 0 ≤ l.accept w w') (h1 : ∀ w w', l.accept w w' ≤ 1) :
    exchangeKernel s l ∈ rowStochastic K W := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun w w' => ?_, fun w => ?_⟩
  · rw [exchangeKernel_apply]
    refine add_nonneg (mul_nonneg (hs.1 _) (h0 _ _)) ?_
    split_ifs
    · exact sum_nonneg fun v _ => mul_nonneg (hs.1 v) (sub_nonneg.2 (h1 w v))
    · exact le_rfl
  · simp only [exchangeKernel_apply, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    calc ∑ v, s.utter v * l.accept w v + ∑ v, s.utter v * (1 - l.accept w v)
        = ∑ v, s.utter v := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
      _ = 1 := hs.2

/-- The unnormalized posterior weight of a group of agents. -/
def groupWeight (prior : W → K) (lik : ι → W → K) (s : Finset ι) : W → K :=
  fun w => prior w * ∏ i ∈ s, lik i w

/-- The joint likelihood of a group. -/
def groupLik (lik : ι → W → K) (s : Finset ι) : W → K := fun w => ∏ i ∈ s, lik i w

/-- A group that utters an exact sample of its own joint posterior.  For a group of more
than one agent this is an idealization. -/
def groupSpeaker (prior : W → K) (lik : ι → W → K) (s : Finset ι) : Speaker K W :=
  speakerOf prior (groupLik lik s)

/-- A group of listeners that adopts the received sign only if every member accepts it,
each using its own likelihood ratio. -/
def unanimousListener (lik : ι → W → K) (t : Finset ι) : Listener K W :=
  ⟨fun w w' => ∏ j ∈ t, min 1 (lik j w' / lik j w)⟩

/-- The exchange in which group `s` speaks and group `t` listens unanimously. -/
def groupExchange (prior : W → K) (lik : ι → W → K) (s t : Finset ι) : Matrix W W K :=
  exchangeKernel (groupSpeaker prior lik s) (unanimousListener lik t)

lemma groupSpeaker_singleton (prior : W → K) (lik : ι → W → K) (i : ι) :
    groupSpeaker prior lik {i} = speakerOf prior (lik i) := by
  unfold groupSpeaker groupLik
  congr 1
  funext w
  simp

lemma unanimousListener_singleton (lik : ι → W → K) (j : ι) :
    unanimousListener lik {j} = listenerOf (lik j) := by
  simp [unanimousListener, listenerOf]

/-- With one speaker and one listener the group exchange is the two-agent exchange. -/
lemma groupExchange_singleton (prior : W → K) (lik : ι → W → K) (i j : ι) :
    groupExchange prior lik {i} {j} =
      exchangeKernel (speakerOf prior (lik i)) (listenerOf (lik j)) := by
  rw [groupExchange, groupSpeaker_singleton, unanimousListener_singleton]

variable {prior : W → K} {lik : ι → W → K} {s t : Finset ι}

/-- The weight flowing through an accepted unanimous decision: each listener contributes
the minimum of its two likelihoods. -/
lemma groupLik_mul_accept (hl : ∀ i w, 0 ≤ lik i w) (w w' : W) :
    groupLik lik t w * (unanimousListener lik t).accept w w' =
      ∏ j ∈ t, min (lik j w) (lik j w') := by
  simp only [groupLik, unanimousListener, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => mul_min_one_div (hl j w) (hl j w')

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma flow_aux (p p' S S' T T' Z A A' m : K) (h : T * A = m) (h' : T' * A' = m) :
    p * (S * T) * (p' * S' / Z * A) = p' * (S' * T') * (p * S / Z * A') := by
  calc p * (S * T) * (p' * S' / Z * A) = p * S * (p' * S') / Z * (T * A) := by ring
    _ = p' * S' * (p * S) / Z * (T' * A') := by rw [h, h']; ring
    _ = _ := by ring

/-- **Detailed balance when the groups may overlap.**  Whatever the speaking group `s`
and the listening group `t`, the exchange is reversible for the weight in which every
agent's likelihood enters once for each role it plays: an agent in both groups is
counted twice. -/
theorem groupExchange_isReversible_overlap (hl : ∀ i w, 0 ≤ lik i w) :
    IsReversible (fun w => prior w * (groupLik lik s w * groupLik lik t w))
      (groupExchange prior lik s t) := by
  refine exchangeKernel_isReversible_of_flow fun w w' => ?_
  have hw := groupLik_mul_accept (t := t) hl w w'
  have hw' := groupLik_mul_accept (t := t) hl w' w
  have hsymm : ∏ j ∈ t, min (lik j w') (lik j w) = ∏ j ∈ t, min (lik j w) (lik j w') :=
    prod_congr rfl fun j _ => min_comm _ _
  exact flow_aux (prior w) (prior w') (groupLik lik s w) (groupLik lik s w')
    (groupLik lik t w) (groupLik lik t w') (evidence prior (groupLik lik s)) _ _ _ hw
    (hw'.trans hsymm)

/-- **Detailed balance for a speaking group and unanimous listeners.**  If the speaking
group `s` utters from its exact group posterior and the disjoint group `t` accepts
unanimously, the posterior weight of `s ∪ t` is reversible.  Only non-negativity of the
likelihoods is used. -/
theorem groupExchange_isReversible [DecidableEq ι] (hl : ∀ i w, 0 ≤ lik i w)
    (hst : Disjoint s t) :
    IsReversible (groupWeight prior lik (s ∪ t)) (groupExchange prior lik s t) := by
  have e : groupWeight prior lik (s ∪ t) =
      fun w => prior w * (groupLik lik s w * groupLik lik t w) := by
    funext v; simp only [groupWeight, groupLik, prod_union hst]
  rw [e]
  exact groupExchange_isReversible_overlap hl

section Positive

variable (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w)
include hp hl

lemma groupLik_pos (s : Finset ι) (w : W) : 0 < groupLik lik s w :=
  prod_pos fun i _ => hl i w

lemma unanimous_accept_pos (t : Finset ι) (w w' : W) :
    0 < (unanimousListener lik t).accept w w' :=
  prod_pos fun j _ => lt_min zero_lt_one (div_pos (hl j w') (hl j w))

omit hp in
lemma unanimous_accept_le_one (t : Finset ι) (w w' : W) :
    (unanimousListener lik t).accept w w' ≤ 1 := by
  classical
  show ∏ j ∈ t, min 1 (lik j w' / lik j w) ≤ 1
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [prod_insert hj]
    calc min 1 (lik j w' / lik j w) * ∏ j ∈ t, min 1 (lik j w' / lik j w) ≤ 1 * 1 :=
          mul_le_mul (min_le_left _ _) ih
            (prod_nonneg fun j _ => (lt_min zero_lt_one (div_pos (hl j w') (hl j w))).le)
            zero_le_one
      _ = 1 := one_mul 1

theorem groupExchange_mem_rowStochastic [Nonempty W] (s t : Finset ι) :
    groupExchange prior lik s t ∈ rowStochastic K W :=
  exchangeKernel_mem_rowStochastic_of (speakerOf_isPMF hp (groupLik_pos hp hl s))
    (fun w w' => (unanimous_accept_pos hp hl t w w').le) (unanimous_accept_le_one hl t)

/-- **The posterior of all participating agents is stationary** for the exchange between
a speaking group and a disjoint, unanimously listening group. -/
theorem groupExchange_isStationary [Nonempty W] [DecidableEq ι] (hst : Disjoint s t) :
    IsStationary (normalize (groupWeight prior lik (s ∪ t))) (groupExchange prior lik s t) :=
  ((groupExchange_isReversible (fun i w => (hl i w).le) hst).isStationary
    (groupExchange_mem_rowStochastic hp hl s t)).normalize

theorem groupExchange_pos [Nonempty W] (s t : Finset ι) (w w' : W) :
    0 < groupExchange prior lik s t w w' := by
  rw [groupExchange, exchangeKernel_apply]
  refine add_pos_of_pos_of_nonneg
    (mul_pos (posterior_pos (fun w => (hp w).le) (fun w => (groupLik_pos hp hl s w).le) (hp w')
      (groupLik_pos hp hl s w')) (unanimous_accept_pos hp hl t w w')) ?_
  split_ifs
  · exact sum_nonneg fun v _ =>
      mul_nonneg ((speakerOf_isPMF hp (groupLik_pos hp hl s)).1 v)
        (sub_nonneg.2 (unanimous_accept_le_one hl t w v))
  · exact le_rfl

/-- **Evidence that returns is counted twice.**  If the listening group overlaps the
speaking group, as happens when a sign travels around a cycle of the communication graph
back to an agent whose evidence it already contains, the stationary distribution is the
posterior in which the shared agents' likelihoods are squared, not the posterior of
`s ∪ t`. -/
theorem groupExchange_isStationary_overlap [Nonempty W] (s t : Finset ι) :
    IsStationary (normalize fun w => prior w * (groupLik lik s w * groupLik lik t w))
      (groupExchange prior lik s t) :=
  ((groupExchange_isReversible_overlap fun i w => (hl i w).le).isStationary
    (groupExchange_mem_rowStochastic hp hl s t)).normalize

lemma groupWeight_pos (s : Finset ι) (w : W) : 0 < groupWeight prior lik s w :=
  mul_pos (hp w) (groupLik_pos hp hl s w)

end Positive

/-- **Convergence to the posterior of all participating agents.**  With a positive prior
and positive likelihoods, repeating the exchange between an exactly sampling speaking
group `s` and a disjoint, unanimously listening group `t` drives the shared sign to the
posterior given the data of all agents in `s ∪ t`, from any initial distribution. -/
theorem tendsto_tvDist_groupExchange [DecidableEq ι] {prior : W → ℝ} {lik : ι → W → ℝ}
    (hp : ∀ w, 0 < prior w) (hl : ∀ i w, 0 < lik i w) {s t : Finset ι} (hst : Disjoint s t)
    {μ : W → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist (μ ᵥ* groupExchange prior lik s t ^ n)
      (normalize (groupWeight prior lik (s ∪ t)))) atTop (𝓝 0) := by
  have := hμ.nonempty
  exact tendsto_tvDist_of_pos (groupExchange_mem_rowStochastic hp hl s t)
    (groupExchange_pos hp hl s t) hμ
    (isPMF_normalize (fun w => (groupWeight_pos hp hl _ w).le)
      (mass_pos_of_pos (groupWeight_pos hp hl _)))
    (groupExchange_isStationary hp hl hst)

end SymbolEmergence
