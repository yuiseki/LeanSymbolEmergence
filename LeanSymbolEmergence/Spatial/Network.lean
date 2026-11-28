/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Distributed.CommGraph
import LeanSymbolEmergence.Spatial.FactorGraph

/-!
# A decentralized region update carried out over a communication network

`Spatial.decentralized` specifies an update of a region as a kernel: every agent judges
with its own factors.  Here the judgments are collected over a tree of communication
links (`RTree`), with agent identifiers so that an agent reached twice counts once.

## Main statements

* `aggDedup_region`: if the tree contains every agent that owns a factor touching the
  region, the collected acceptance probability is the abstract unanimous one.  The tree
  need not span the network: agents with nothing to judge can be left out.
* `networkUpdate_eq_decentralized`, `networkUpdate_isReversible`: hence the update
  carried out over the network is the kernel `decentralized`, and keeps the global
  weight in detailed balance.

The factor graph decides *who must be asked* (`participants`); the communication graph
decides *whether they can be reached* (`RTree.Respects`,
`RTree.reachable_of_mem_nodes`).
-/

namespace SymbolEmergence.Spatial

open Finset Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Cell S ι Ag : Type*} [Fintype ι] [Fintype Cell] [DecidableEq Cell] [Fintype S]
  [DecidableEq S] [Fintype Ag] [DecidableEq Ag]
variable {F : ι → Factor K Cell S} {owner : ι → Ag} {A : Finset Cell}

omit [Fintype Cell] [Fintype S] [DecidableEq S] in
/-- **Collecting the judgments of the participants is enough.** -/
theorem aggDedup_region {t : RTree Ag} (hpart : ∀ j ∈ participants F owner A, j ∈ t.nodes)
    (r : {c // c ∉ A} → S) (f f' : {c // c ∈ A} → S) :
    (t.aggDedup fun j =>
        min 1 (agentFiberWeight F owner A r j f' / agentFiberWeight F owner A r j f)) =
      factorizedAccept (agentFiberWeight F owner A r) univ f f' :=
  RTree.aggDedup_of_participants _ fun j hj => by
    have hj' : j ∉ participants F owner A := fun h => hj (hpart j h)
    simp [agentFiberWeight, agentWeight_eq_one hj']

/-- The update of the region `A` carried out over the tree `t`: the proposal is sent
along the tree and the agents' decisions are collected with identifiers. -/
def networkUpdate (F : ι → Factor K Cell S) (owner : ι → Ag) (A : Finset Cell) (t : RTree Ag)
    (Q : ({c // c ∉ A} → S) → Matrix ({c // c ∈ A} → S) ({c // c ∈ A} → S) K) :
    Matrix (Cell → S) (Cell → S) K :=
  localKernel A fun r => proposeAccept (Q r) fun f f' =>
    t.aggDedup fun j =>
      min 1 (agentFiberWeight F owner A r j f' / agentFiberWeight F owner A r j f)

/-- **The network computes the abstract decentralized update.** -/
theorem networkUpdate_eq_decentralized {t : RTree Ag}
    (hpart : ∀ j ∈ participants F owner A, j ∈ t.nodes)
    (Q : ({c // c ∉ A} → S) → Matrix ({c // c ∈ A} → S) ({c // c ∈ A} → S) K) :
    networkUpdate F owner A t Q = decentralized F owner A univ Q := by
  unfold networkUpdate decentralized
  congr 1
  funext r
  congr 1
  funext f f'
  exact aggDedup_region hpart r f f'

/-- **A region update over a network keeps the global weight in detailed balance**, for
a symmetric proposal, when the tree reaches every owner of a touching factor. -/
theorem networkUpdate_isReversible (hF : ∀ i w, 0 ≤ (F i).val w) {t : RTree Ag}
    (hpart : ∀ j ∈ participants F owner A, j ∈ t.nodes)
    {Q : ({c // c ∉ A} → S) → Matrix ({c // c ∈ A} → S) ({c // c ∈ A} → S) K}
    (hQ : ∀ r f f', Q r f f' = Q r f' f) :
    IsReversible (weight F) (networkUpdate F owner A t Q) := by
  rw [networkUpdate_eq_decentralized hpart]
  exact decentralized_symmetric_isReversible hF hQ

end SymbolEmergence.Spatial
