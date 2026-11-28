/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Circulant
import LeanSymbolEmergence.Spatial.Network
import LeanSymbolEmergence.Examples.CoupledGrid

/-!
# Communication graphs: a ring, a complete graph, a path, and a disconnected graph

Concrete instances for `Distributed/CommGraph.lean`.

* On the ring of four agents a path through the ring is a spanning tree; it evaluates
  every agent once (`ring_tree_exact`), although flooding on the same ring returns a
  copy of the proposal to the proposer (`ring_flood_returns`).
* On the complete graph on three agents a star is a spanning tree (`star_tree_exact`).
  Walking around the triangle and back to the start, multiplying every report, counts
  the first agent twice (`triangle_walk_counts_twice`).
* With no links at all, no tree rooted at one agent contains the other
  (`no_link_no_tree`), and the joint posterior depends on what the other agent saw
  (`posterior_depends_on_unreachable`): no protocol on that graph can make the first
  agent's sign follow the joint posterior.
* The three agents of `Examples/CoupledGrid.lean` on a path `A — C — B`, where the two
  observers are not linked: the update of the doubly observed cell, relayed through
  `C`, is the abstract decentralized update (`grid_network_update`).
-/

namespace SymbolEmergence.Examples.Networks

open SymbolEmergence.Spatial Finset Matrix

/-- A path through the four agents of the ring `0 — 1 — 2 — 3 — 0`, rooted at `0`. -/
def ringTree : RTree (Fin 4) :=
  .graft (.leaf 0) (.graft (.leaf 1) (.graft (.leaf 2) (.leaf 3)))

theorem ringTree_respects : ringTree.Respects (SimpleGraph.cycleGraph 4) := by
  decide

theorem ringTree_spanning : ringTree.nodes.Nodup ∧ ∀ j, j ∈ ringTree.nodes := by
  decide

/-- **A ring, with its cycle, is handled exactly by a spanning tree.** -/
theorem ring_tree_exact (a : Fin 4 → ℚ) : ringTree.agg a = ∏ j, a j :=
  RTree.agg_spanning a ringTree_spanning.1 ringTree_spanning.2

/-- Flooding on the ring returns the proposal to the proposer. -/
theorem ring_flood_returns : 2 ≤ floodCount (SimpleGraph.cycleGraph 4) 0 0 :=
  two_le_floodCount_self (k := 1) (by decide)

/-- A star in the complete graph on three agents. -/
def starTree : RTree (Fin 3) := .graft (.graft (.leaf 0) (.leaf 1)) (.leaf 2)

theorem starTree_respects : starTree.Respects (⊤ : SimpleGraph (Fin 3)) := by
  decide

theorem star_tree_exact (a : Fin 3 → ℚ) : starTree.agg a = ∏ j, a j :=
  RTree.agg_spanning a (by decide) (by decide)

/-- Around the triangle and back: `0 → 1 → 2 → 0`. -/
def triangleWalk : RTree (Fin 3) :=
  .graft (.leaf 0) (.graft (.leaf 1) (.graft (.leaf 2) (.leaf 0)))

theorem triangleWalk_respects : triangleWalk.Respects (⊤ : SimpleGraph (Fin 3)) := by
  decide

/-- **Returning around a cycle counts the first agent twice** when every report is
multiplied in, and once when reports carry identifiers. -/
theorem triangle_walk_counts_twice (a : Fin 3 → ℚ) :
    triangleWalk.agg a = a 0 ^ 2 * a 1 * a 2 ∧ triangleWalk.aggDedup a = a 0 * a 1 * a 2 := by
  constructor
  · simp [triangleWalk, RTree.agg]; ring
  · simp [triangleWalk, RTree.aggDedup, RTree.nodes, Fin.prod_univ_three,
      show (List.toFinset [0, 1, 2, 0] : Finset (Fin 3)) = univ from by decide]

/-- **Without a link there is no round.**  On the graph with two agents and no link, a
tree of links rooted at the first agent never contains the second. -/
theorem no_link_no_tree {t : RTree Bool} (h : t.Respects (⊥ : SimpleGraph Bool))
    (hroot : t.root = false) : true ∉ t.nodes :=
  RTree.not_spanning_of_not_reachable h (by rw [hroot]; decide)

/-- **What cannot be reached cannot be fused.**  With the first agent's data fixed, the
joint posterior still depends on what the second agent observed.  Whatever the first
agent computes without hearing from the second is the same in both cases, so it cannot
be the joint posterior in both. -/
theorem posterior_depends_on_unreachable :
    posterior (fun _ : Bool => (1 / 2 : ℚ)) ((fun w => if w then 3 / 4 else 1 / 4) *
        fun w => if w then 3 / 4 else 1 / 4) ≠
      posterior (fun _ : Bool => (1 / 2 : ℚ)) ((fun w => if w then 3 / 4 else 1 / 4) *
        fun w => if w then 1 / 4 else 3 / 4) := by
  decide +kernel

/-! ### The coupled grid on a path of agents -/

open CoupledGrid

/-- The observers `A` and `B` are linked only through `C`. -/
def pathGraph : SimpleGraph Agent :=
  SimpleGraph.fromRel fun x y => x = Agent.C ∨ y = Agent.C

instance : DecidableRel pathGraph.Adj := fun x y => by
  unfold pathGraph; simp only [SimpleGraph.fromRel_adj]; infer_instance

/-- `A` asks `C`, and `C` asks `B`. -/
def relay : RTree Agent := .graft (.leaf Agent.A) (.graft (.leaf Agent.C) (.leaf Agent.B))

theorem relay_respects : relay.Respects pathGraph := by
  decide

/-- **The grid update over a path of agents.**  A proposed change of the cell `(0,1)`,
which both observers see, is relayed from `A` through `C` to `B`.  The resulting update
is the abstract decentralized update, so it keeps the posterior of the field in detailed
balance, although `A` and `B` never exchange a message directly. -/
theorem grid_network_update {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    networkUpdate (model (K := K)) owner {(0, 1)} relay (fun _ => uniformKernel K _) =
        step {(0, 1)} ∧
      IsReversible (weight (model (K := K)))
        (networkUpdate model owner {(0, 1)} relay fun _ => uniformKernel K _) := by
  have hpart : ∀ j ∈ participants (model (K := K)) owner {(0, 1)}, j ∈ relay.nodes := by
    intro j _
    cases j <;> simp [relay, RTree.nodes]
  exact ⟨networkUpdate_eq_decentralized hpart _,
    networkUpdate_isReversible (fun i w => (model_pos i w).le) hpart fun _ _ _ => rfl⟩

end SymbolEmergence.Examples.Networks
