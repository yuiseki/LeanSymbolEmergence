/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Distributed.TwoAgent

/-!
# Spatially explicit Bayesian inference on a finite domain

An application module: it instantiates the generic theory and is not used by it.

* The *spatial domain* is a finite type `Cell` (for instance a grid `Fin m × Fin n`).
* A *spatial state*, or field, is a function `f : Cell → S` giving the state of every
  cell.  The latent variable of the inference is the whole field.
* A `Sensor` is one agent's local observation: a *footprint* (the finite set of cells it
  observes), a noise channel, and the readings.  Readings of different cells are
  independent given the field.
* `Sensor.lik` is the *spatially explicit likelihood* of a field: the product over the
  footprint of the probability of each reading.

## Main statements

* `Sensor.lik_congr`: the likelihood depends on the field only through its values on
  the footprint.
* `posterior_update_unobserved`: **unobserved cells are not identified.**  If no sensor
  covers a cell and the prior does not distinguish its states, the posterior does not
  either.
* `Sensor.lik_relabel`, `posterior_relabel`: **relabelling the cells is not a change of
  model.**  If cells are renamed by a bijection `e` (a change of coordinates or of
  spatial index) and prior, footprint and readings are transported along `e`, the
  posterior of the transported field is the posterior of the original field.
* `tendsto_tvDist_spatial_exchange`: two agents with different footprints reach the
  centralized posterior of the field by the decentralized exchange protocol.

Moving a footprint while keeping the readings is not a relabelling and does change the
posterior; see `LeanSymbolEmergence/Examples/Grid.lean`.
-/

namespace SymbolEmergence.Spatial

open Finset Matrix Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Cell Cell' S O : Type*}

/-- One agent's local observation of a spatial field. -/
structure Sensor (K : Type*) (Cell S O : Type*) where
  /-- The cells this agent observes. -/
  footprint : Finset Cell
  /-- `channel s o`: probability of reading `o` on a cell whose state is `s`. -/
  channel : S → O → K
  /-- The readings.  Only the values on the footprint are used. -/
  reading : Cell → O

namespace Sensor

/-- The spatially explicit likelihood of a field given this agent's readings. -/
def lik (a : Sensor K Cell S O) (f : Cell → S) : K :=
  ∏ c ∈ a.footprint, a.channel (f c) (a.reading c)

/-- **Locality.**  The likelihood depends only on the field over the footprint. -/
theorem lik_congr (a : Sensor K Cell S O) {f g : Cell → S}
    (h : ∀ c ∈ a.footprint, f c = g c) : a.lik f = a.lik g :=
  prod_congr rfl fun c hc => by rw [h c hc]

/-- Changing the field at a cell outside the footprint does not change the
likelihood. -/
theorem lik_update_of_notMem [DecidableEq Cell] (a : Sensor K Cell S O) (f : Cell → S)
    {c : Cell} (hc : c ∉ a.footprint) (s : S) : a.lik (Function.update f c s) = a.lik f :=
  a.lik_congr fun c' hc' => Function.update_of_ne (fun h : c' = c => hc (h ▸ hc')) _ _

lemma lik_pos (a : Sensor K Cell S O) (h : ∀ s o, 0 < a.channel s o) (f : Cell → S) :
    0 < a.lik f :=
  prod_pos fun _ _ => h _ _

/-- The same sensor described in other coordinates: the footprint and the readings are
transported along a relabelling `e` of the cells. -/
def relabel (e : Cell ≃ Cell') (a : Sensor K Cell S O) : Sensor K Cell' S O where
  footprint := a.footprint.map e.toEmbedding
  channel := a.channel
  reading := a.reading ∘ e.symm

/-- The likelihood is unchanged by a relabelling of the cells. -/
theorem lik_relabel (e : Cell ≃ Cell') (a : Sensor K Cell S O) (f' : Cell' → S) :
    (a.relabel e).lik f' = a.lik (f' ∘ e) := by
  simp [lik, relabel, prod_map]

end Sensor

section Posterior

variable [Fintype Cell] [DecidableEq Cell] [Fintype S]

/-- **Unobserved cells are not identified.**  If the cell `c` lies in neither footprint
and the prior is indifferent to the state of `c`, then two fields that differ only at
`c` have the same posterior probability, whatever the readings. -/
theorem posterior_update_unobserved {prior : (Cell → S) → K} {a b : Sensor K Cell S O}
    {c : Cell} (hprior : ∀ f s, prior (Function.update f c s) = prior f)
    (ha : c ∉ a.footprint) (hb : c ∉ b.footprint) (f : Cell → S) (s : S) :
    posterior prior (a.lik * b.lik) (Function.update f c s) =
      posterior prior (a.lik * b.lik) f := by
  simp only [posterior_apply, Pi.mul_apply, hprior, a.lik_update_of_notMem f ha,
    b.lik_update_of_notMem f hb]

variable [Fintype Cell'] [DecidableEq Cell']

/-- The posterior commutes with a relabelling of the latent space. -/
lemma posterior_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (φ : β ≃ α)
    (prior lik : α → K) (y : β) :
    posterior (prior ∘ φ) (lik ∘ φ) y = posterior prior lik (φ y) := by
  simp only [posterior_apply, evidence_eq_sum, Function.comp_apply]
  rw [Equiv.sum_comp φ fun x => prior x * lik x]

/-- **Coordinate invariance.**  Relabel the cells by a bijection `e`, and transport the
prior, the footprint and the readings accordingly.  Then the posterior probability of a
field written in the new coordinates equals the posterior probability of the same field
written in the old coordinates. -/
theorem posterior_relabel (e : Cell ≃ Cell') (prior : (Cell → S) → K)
    (a : Sensor K Cell S O) (f' : Cell' → S) :
    posterior (fun g => prior (g ∘ e)) (a.relabel e).lik f' =
      posterior prior a.lik (f' ∘ e) := by
  have h := posterior_comp_equiv ((e.arrowCongr (Equiv.refl S)).symm) prior a.lik f'
  have hl : (a.relabel e).lik = a.lik ∘ ((e.arrowCongr (Equiv.refl S)).symm) := by
    funext g; rw [Sensor.lik_relabel]; rfl
  rw [hl]
  exact h

end Posterior

/-- **Decentralized spatial inference.**  Two agents with their own footprints and
readings, a positive prior over fields and noise channels with full support: the
exchange protocol, in which whole fields are proposed and accepted, converges in total
variation to the centralized posterior of the field given both agents' readings. -/
theorem tendsto_tvDist_spatial_exchange [Fintype Cell] [DecidableEq Cell] [Fintype S]
    [DecidableEq S] {prior : (Cell → S) → ℝ} {a b : Sensor ℝ Cell S O}
    (hp : ∀ f, 0 < prior f) (ha : ∀ s o, 0 < a.channel s o) (hb : ∀ s o, 0 < b.channel s o)
    {μ : (Cell → S) → ℝ} (hμ : IsPMF μ) :
    Tendsto (fun n => tvDist
      (μ ᵥ* exchangeKernel (speakerOf prior a.lik) (listenerOf b.lik) ^ n)
      (posterior prior (a.lik * b.lik))) atTop (𝓝 0) :=
  tendsto_tvDist_exchangeKernel hp (a.lik_pos ha) (b.lik_pos hb) hμ

end SymbolEmergence.Spatial
