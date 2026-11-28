/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import LeanSymbolEmergence.Markov.ProposeAccept

/-!
# One update round on a communication graph

Three graphs appear in a collective world model and must not be confused:

* the *communication graph* of the agents: who can send a message to whom
  (`G : SimpleGraph Ag` in this file);
* the *factor graph* of the probabilistic model: which factor reads which variable
  (`Spatial.touching`);
* the *adjacency* of cells in space, which is whatever the coupling factors induce.

This file is about the first.  A proposed change `x → y` has to be judged by the agents,
judge `j` accepting with probability `min 1 (g j y / g j x)` from its own weight `g j`.
The abstract update of `Markov/ProposeAccept.lean` multiplies these probabilities over
all judges.  Here we ask what a network actually computes.

Assumptions throughout: a static graph, reliable links, one round at a time (the state
does not change during a round), and identifiers that let an agent recognize a proposal
it has already judged.

## Main definitions

* `multiAccept g m`: the acceptance probability when judge `j` evaluates its weight
  `m j` times, as happens when a proposal reaches it along several paths and it judges
  every copy.
* `floodCount G p j`: the number of copies of a proposal flooded from `p` that reach
  `j`, when every reached agent forwards to all its neighbours.
* `RTree`: a rooted tree of agents; `RTree.Respects G`: its edges are links of `G`.
  `RTree.agg a t`: the product of the local decisions reported up the tree
  (convergecast).  `RTree.aggDedup a t`: the same when reports carry agent identifiers
  and duplicates are merged.

## Main statements

* `multiMH_isReversible`: judging `m j` times is reversible for `u * ∏ j, g j ^ m j`.
  Evidence is counted as often as it is evaluated.
* `floodCount_pos_iff`: a copy reaches `j` iff `j` is reachable from `p`;
  `two_le_floodCount_self`: in a graph where `p` has a neighbour, a copy comes back to
  `p`.  So judging every received copy double counts on every graph with an edge.
* `dedupAccept_eq_of_pos`, `flood_dedup_isReversible`: if every agent judges each
  proposal once, however many copies it receives, a connected graph computes the
  abstract unanimous acceptance, and the product of all weights is reversible.
* `RTree.agg_eq`, `RTree.agg_spanning`, `treeRound_isReversible`: propagating the
  proposal down a spanning tree and multiplying the decisions on the way up evaluates
  every judge exactly once, whatever cycles the graph has.
* `RTree.aggDedup_eq`, `RTree.aggDedup_covering`: with identifiers, a redundant structure
  that visits agents several times gives the same result.
* `RTree.reachable_of_mem_nodes`, `RTree.not_spanning_of_not_reachable`: a tree of links
  rooted at `p` contains only agents reachable from `p`; on a disconnected graph no
  round can collect every agent's judgment.

Connectivity is necessary for these protocols and sufficient for the two exact ones
above; it does not make an arbitrary protocol correct (`multiMH_isReversible`, and the
pairwise games of `Counterexamples/Pairwise.lean`).

Not modelled: asynchronous rounds, concurrent proposals, message loss, changing graphs.
-/

namespace SymbolEmergence

open Finset Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {Ag : Type*} [Fintype Ag] [DecidableEq Ag]

/-! ### Evaluating a weight several times -/

/-- The acceptance probability when judge `j` evaluates its weight `m j` times, with an
independent decision each time. -/
def multiAccept (g : Ag → α → K) (m : Ag → ℕ) (x y : α) : K :=
  ∏ j, min 1 (g j y / g j x) ^ m j

/-- The acceptance probability when a judge decides once if at least one copy reaches
it, and not at all otherwise. -/
def dedupAccept (g : Ag → α → K) (m : Ag → ℕ) (x y : α) : K :=
  factorizedAccept g (univ.filter fun j => 0 < m j) x y

variable {g : Ag → α → K} {m : Ag → ℕ}

omit [Fintype α] [DecidableEq α] [DecidableEq Ag] in
/-- Evaluating `m j` times is unanimity among `m j` copies of judge `j`. -/
lemma multiAccept_eq_factorized (x y : α) :
    multiAccept g m x y =
      factorizedAccept (fun e : Σ j : Ag, Fin (m j) => g e.1) univ x y := by
  simp only [multiAccept, factorizedAccept]
  rw [← univ_sigma_univ, prod_sigma]
  simp

/-- **Evidence is counted as often as it is evaluated.**  If judge `j` evaluates its
weight `m j` times, the reversible weight contains `g j` to the power `m j`. -/
theorem multiMH_isReversible (hg : ∀ j x, 0 ≤ g j x) {u : α → K} {Q : Matrix α α K}
    (hQ : IsReversible u Q) (m : Ag → ℕ) :
    IsReversible (fun x => u x * ∏ j, g j x ^ m j) (proposeAccept Q (multiAccept g m)) := by
  have h := factorizedMH_isReversible (g := fun e : Σ j : Ag, Fin (m j) => g e.1)
    (t := univ) (fun e x => hg e.1 x) hQ
  have e1 : multiAccept g m = factorizedAccept (fun e : Σ j : Ag, Fin (m j) => g e.1) univ := by
    funext x y; exact multiAccept_eq_factorized x y
  have e2 : (fun x => u x * ∏ j, g j x ^ m j) =
      fun x => u x * ∏ e : Σ j : Ag, Fin (m j), g e.1 x := by
    funext x
    rw [← univ_sigma_univ, prod_sigma]
    simp
  rw [e1, e2]
  exact h

omit [Fintype α] [DecidableEq α] [DecidableEq Ag] in
/-- If every judge receives at least one copy and judges once, the result is the
abstract unanimous acceptance, whatever the numbers of copies. -/
theorem dedupAccept_eq_of_pos (hm : ∀ j, 0 < m j) :
    dedupAccept g m = factorizedAccept g univ := by
  funext x y
  simp [dedupAccept, hm]

/-- **Judging once per proposal is exact.**  The deduplicated round is reversible for
the product of the weights of the judges that were reached. -/
theorem dedupMH_isReversible (hg : ∀ j x, 0 ≤ g j x) {u : α → K} {Q : Matrix α α K}
    (hQ : IsReversible u Q) (m : Ag → ℕ) :
    IsReversible (fun x => u x * ∏ j ∈ univ.filter (fun j => 0 < m j), g j x)
      (proposeAccept Q (dedupAccept g m)) :=
  factorizedMH_isReversible hg hQ

/-! ### Flooding on a graph -/

section Flood

variable (G : SimpleGraph Ag) [DecidableRel G.Adj]

/-- The number of copies of a proposal that reach agent `j`, when it is created by `p`
and every agent that holds it forwards it once to each of its neighbours. -/
def floodCount (p j : Ag) : ℕ :=
  (if j = p then 1 else 0) + (univ.filter fun k => G.Adj k j ∧ G.Reachable p k).card

variable {G}

/-- **A copy reaches exactly the agents connected to the proposer.** -/
theorem floodCount_pos_iff {p j : Ag} : 0 < floodCount G p j ↔ G.Reachable p j := by
  constructor
  · intro h
    by_cases hj : j = p
    · subst hj; exact SimpleGraph.Reachable.refl _
    · simp only [floodCount, hj, ↓reduceIte, zero_add, card_pos] at h
      obtain ⟨k, hk⟩ := h
      rw [mem_filter] at hk
      exact hk.2.2.trans hk.2.1.reachable
  · intro h
    by_cases hj : j = p
    · simp [floodCount, hj]
    · obtain ⟨w⟩ := h.symm
      cases w with
      | nil => exact absurd rfl hj
      | cons hadj w' =>
        have : 0 < (univ.filter fun k => G.Adj k j ∧ G.Reachable p k).card :=
          card_pos.2 ⟨_, mem_filter.2 ⟨mem_univ _, hadj.symm, w'.reachable.symm⟩⟩
        simp only [floodCount]
        omega

/-- **A flooded proposal comes back.**  If the proposer has a neighbour, it receives its
own proposal again; judging every received copy then counts its weight more than
once. -/
theorem two_le_floodCount_self {p k : Ag} (h : G.Adj p k) : 2 ≤ floodCount G p p := by
  have : 0 < (univ.filter fun k => G.Adj k p ∧ G.Reachable p k).card :=
    card_pos.2 ⟨k, mem_filter.2 ⟨mem_univ _, h.symm, h.reachable⟩⟩
  simp only [floodCount, ↓reduceIte]
  omega

/-- **Flooding with one judgment per agent is exact on a connected graph.**  Whatever
cycles the graph has and however many copies of the proposal each agent receives, if
each agent judges a proposal once, the product of all weights is reversible. -/
theorem flood_dedup_isReversible (hconn : G.Connected) (hg : ∀ j x, 0 ≤ g j x) {u : α → K}
    {Q : Matrix α α K} (hQ : IsReversible u Q) (p : Ag) :
    IsReversible (fun x => u x * ∏ j, g j x)
      (proposeAccept Q (dedupAccept g (floodCount G p))) := by
  rw [dedupAccept_eq_of_pos fun j => floodCount_pos_iff.2 (hconn.preconnected p j)]
  exact factorizedMH_isReversible hg hQ

end Flood

/-! ### Convergecast on a rooted tree -/

/-- A rooted tree of agents, built by grafting a subtree under the root. -/
inductive RTree (Ag : Type*)
  /-- A single agent. -/
  | leaf : Ag → RTree Ag
  /-- `graft t c`: the tree `t` with the tree `c` attached as a child of its root. -/
  | graft : RTree Ag → RTree Ag → RTree Ag

namespace RTree

/-- The root. -/
def root : RTree Ag → Ag
  | leaf a => a
  | graft t _ => t.root

/-- All agents of the tree, with repetition if an agent occurs twice. -/
def nodes : RTree Ag → List Ag
  | leaf a => [a]
  | graft t c => t.nodes ++ c.nodes

/-- Every parent–child edge of the tree is a link of the graph. -/
def Respects (G : SimpleGraph Ag) : RTree Ag → Prop
  | leaf _ => True
  | graft t c => t.Respects G ∧ c.Respects G ∧ G.Adj t.root c.root

/-- Whether a tree uses only links of the graph can be checked. -/
instance decidableRespects (G : SimpleGraph Ag) [DecidableRel G.Adj] :
    (t : RTree Ag) → Decidable (t.Respects G)
  | leaf _ => isTrue trivial
  | graft t c =>
    have := decidableRespects G t
    have := decidableRespects G c
    inferInstanceAs (Decidable (t.Respects G ∧ c.Respects G ∧ G.Adj t.root c.root))

/-- Convergecast: every agent multiplies its own decision probability with the reports
of its children and reports the product to its parent. -/
def agg (a : Ag → K) : RTree Ag → K
  | leaf j => a j
  | graft t c => t.agg a * c.agg a

/-- The report that reaches the root is the product of the decisions of all agents of
the tree, each as often as it occurs. -/
theorem agg_eq (a : Ag → K) (t : RTree Ag) : t.agg a = (t.nodes.map a).prod := by
  induction t with
  | leaf j => simp [agg, nodes]
  | graft t c iht ihc => simp [agg, nodes, iht, ihc]

/-- **A spanning tree evaluates every agent exactly once.** -/
theorem agg_spanning (a : Ag → K) {t : RTree Ag}
    (hnodup : t.nodes.Nodup) (hall : ∀ j, j ∈ t.nodes) : t.agg a = ∏ j, a j := by
  rw [agg_eq, ← List.prod_toFinset a hnodup]
  congr 1
  ext j
  simp [hall j]

/-- Convergecast with identifiers: reports are sets of (agent, decision) pairs and
duplicates are merged, so an agent that occurs several times counts once. -/
def aggDedup (a : Ag → K) (t : RTree Ag) : K := ∏ j ∈ t.nodes.toFinset, a j

theorem aggDedup_eq (a : Ag → K) (t : RTree Ag) :
    t.aggDedup a = ∏ j ∈ t.nodes.toFinset, a j := rfl

/-- **With identifiers, redundancy is harmless.**  Any structure that reaches every
agent, even several times, yields the product over all agents. -/
theorem aggDedup_covering (a : Ag → K) {t : RTree Ag}
    (hall : ∀ j, j ∈ t.nodes) : t.aggDedup a = ∏ j, a j := by
  unfold aggDedup
  congr 1
  ext j
  simp [hall j]

/-- Agents that have nothing to judge need not be reached: it is enough that the tree
contains every agent whose decision is not surely "accept". -/
theorem aggDedup_of_participants (a : Ag → K) {t : RTree Ag}
    (h : ∀ j, j ∉ t.nodes → a j = 1) : t.aggDedup a = ∏ j, a j :=
  prod_subset (subset_univ _) fun j _ hj => h j (by simpa using hj)

/-- **Messages travel along links only.**  Every agent of a tree whose edges are links of
`G` is reachable from the root. -/
theorem reachable_of_mem_nodes {G : SimpleGraph Ag} {t : RTree Ag} (h : t.Respects G) :
    ∀ j ∈ t.nodes, G.Reachable t.root j := by
  induction t with
  | leaf a =>
    intro j hj
    simp only [nodes, List.mem_singleton] at hj
    subst hj
    exact SimpleGraph.Reachable.refl _
  | graft t c iht ihc =>
    intro j hj
    obtain ⟨ht, hc, hadj⟩ := h
    rcases List.mem_append.1 hj with hj | hj
    · exact iht ht j hj
    · exact hadj.reachable.trans (ihc hc j hj)

/-- **A disconnected graph cannot collect every judgment.**  If `j` is not reachable from
`p`, no tree of links rooted at `p` contains `j`. -/
theorem not_spanning_of_not_reachable {G : SimpleGraph Ag} {t : RTree Ag} (h : t.Respects G)
    {j : Ag} (hj : ¬ G.Reachable t.root j) : j ∉ t.nodes :=
  fun hmem => hj (reachable_of_mem_nodes h j hmem)

end RTree

/-- **One round over a spanning tree is the abstract unanimous update.**  The proposal
goes down a spanning tree of the communication graph and the decisions are multiplied on
the way up.  Every judge is evaluated exactly once, so the product of all weights is
reversible.  The hypothesis is about the tree only; the graph may have any cycles. -/
theorem treeRound_isReversible (hg : ∀ j x, 0 ≤ g j x) {u : α → K} {Q : Matrix α α K}
    (hQ : IsReversible u Q) {t : RTree Ag} (hnodup : t.nodes.Nodup) (hall : ∀ j, j ∈ t.nodes) :
    IsReversible (fun x => u x * ∏ j, g j x)
      (proposeAccept Q fun x y => t.agg fun j => min 1 (g j y / g j x)) := by
  have e : (fun x y => t.agg fun j => min 1 (g j y / g j x)) = factorizedAccept g univ := by
    funext x y
    rw [RTree.agg_spanning _ hnodup hall]
    rfl
  rw [e]
  exact factorizedMH_isReversible hg hQ

/-- The same with identifiers, for any structure that reaches every agent. -/
theorem treeRoundDedup_isReversible (hg : ∀ j x, 0 ≤ g j x) {u : α → K} {Q : Matrix α α K}
    (hQ : IsReversible u Q) {t : RTree Ag} (hall : ∀ j, j ∈ t.nodes) :
    IsReversible (fun x => u x * ∏ j, g j x)
      (proposeAccept Q fun x y => t.aggDedup fun j => min 1 (g j y / g j x)) := by
  have e : (fun x y => t.aggDedup fun j => min 1 (g j y / g j x)) = factorizedAccept g univ := by
    funext x y
    rw [RTree.aggDedup_covering _ hall]
    rfl
  rw [e]
  exact factorizedMH_isReversible hg hQ

/-- A walk that visits an agent twice and multiplies every report counts that agent
twice: the round on a non-spanning, repeating structure is reversible for the weight in
which each judge enters as often as it occurs. -/
theorem treeRound_isReversible_count (hg : ∀ j x, 0 ≤ g j x) {u : α → K} {Q : Matrix α α K}
    (hQ : IsReversible u Q) (t : RTree Ag) :
    IsReversible (fun x => u x * ∏ j, g j x ^ t.nodes.count j)
      (proposeAccept Q fun x y => t.agg fun j => min 1 (g j y / g j x)) := by
  have e : (fun x y => t.agg fun j => min 1 (g j y / g j x)) =
      multiAccept g fun j => t.nodes.count j := by
    funext x y
    rw [RTree.agg_eq, multiAccept, prod_list_map_count]
    refine prod_subset (subset_univ _) fun j _ hj => ?_
    rw [List.count_eq_zero_of_not_mem (by simpa using hj), pow_zero]
  rw [e]
  exact multiMH_isReversible hg hQ _

end SymbolEmergence
