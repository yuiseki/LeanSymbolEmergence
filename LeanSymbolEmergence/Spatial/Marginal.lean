/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Spatial.FactorGraph

/-!
# Marginals of a region, and when observations elsewhere cannot change them

## Main definitions

* `marginal A μ`: the marginal of a distribution over fields on the region `A`.

## Main statements

* `isPMF_marginal`.
* `marginal_normalize_of_split`: if the weight is a product of a function of the field
  on `A` and a function of the field off `A`, the marginal on `A` of the normalized
  weight is the normalized first function.
* `marginal_of_blanket_empty`: if the Markov blanket of `A` is empty (no factor reads
  both a cell of `A` and a cell outside), the marginal on `A` is the normalized product
  of the factors inside `A`.
* `marginal_sum_elim_of_disjoint`: under the same condition, adding any factors that do
  not touch `A` (observations of other cells, couplings among other cells) leaves the
  marginal on `A` unchanged.  Without spatial dependence between `A` and the rest,
  nothing observed elsewhere is informative about `A`.

The converse situation, where a coupling carries information from observed cells to an
unobserved one, is shown on a concrete grid in
`LeanSymbolEmergence/Examples/CoupledGrid.lean`.
-/

namespace SymbolEmergence.Spatial

open Finset Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Cell S : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype S]

/-- The marginal on the region `A` of a distribution over fields. -/
def marginal (A : Finset Cell) (μ : (Cell → S) → K) : ({c // c ∈ A} → S) → K :=
  fun f => ∑ r, μ ((regionSplit A).symm (f, r))

variable {A : Finset Cell}

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_marginal (μ : (Cell → S) → K) : ∑ f, marginal A μ f = ∑ w, μ w := by
  simp only [marginal]
  rw [← Fintype.sum_prod_type (f := fun p => μ ((regionSplit A).symm p))]
  exact Equiv.sum_comp (regionSplit A).symm μ

/-- The marginal of a probability distribution is a probability distribution. -/
theorem isPMF_marginal {μ : (Cell → S) → K} (hμ : IsPMF μ) : IsPMF (marginal A μ) :=
  ⟨fun _ => sum_nonneg fun _ _ => hμ.1 _, by rw [sum_marginal]; exact hμ.2⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Independence across a cut.**  If the weight of a field is the product of a function
of the field on `A` and a function of the field off `A`, then under the normalized
weight the field on `A` has distribution `normalize L`, whatever the second function. -/
theorem marginal_normalize_of_split {J : (Cell → S) → K} {L : ({c // c ∈ A} → S) → K}
    {R : ({c // c ∉ A} → S) → K} (hJ : ∀ f r, J ((regionSplit A).symm (f, r)) = L f * R r)
    (hR : ∑ r, R r ≠ 0) : marginal A (normalize J) = normalize L := by
  have hmass : mass J = mass L * ∑ r, R r := by
    simp only [mass]
    rw [← Equiv.sum_comp (regionSplit A).symm J, Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun f _ => sum_congr rfl fun r _ => hJ f r
  funext f
  simp only [marginal, normalize_apply, hJ, hmass, ← sum_div, ← mul_sum]
  rw [mul_div_mul_right _ _ hR]

variable {ι : Type*} [Fintype ι]

/-- With an empty Markov blanket, the weight splits across the cut. -/
lemma weight_split_of_blanket_empty {F : ι → Factor K Cell S} (hb : markovBlanket F A = ∅)
    (f f₀ : {c // c ∈ A} → S) (r r₀ : {c // c ∉ A} → S) :
    weight F ((regionSplit A).symm (f, r)) =
      fiberWeight F A r₀ f * restWeight F A ((regionSplit A).symm (f₀, r)) := by
  rw [weight_eq_local_mul_rest F A,
    restWeight_congr (regionSplit_symm_agree f f₀ r)]
  congr 1
  exact congrFun (fiberWeight_congr fun c _ hc => by simp [hb] at hc) f

/-- **No spatial dependence, no information.**  If no factor reads both a cell of `A`
and a cell outside `A`, the marginal on `A` is the normalized product of the factors
inside `A`. -/
theorem marginal_of_blanket_empty [Nonempty S] {F : ι → Factor K Cell S}
    (hF : ∀ i w, 0 < (F i).val w) (hb : markovBlanket F A = ∅) (r₀ : {c // c ∉ A} → S) :
    marginal A (normalize (weight F)) = normalize (fiberWeight F A r₀) := by
  obtain ⟨f₀⟩ : Nonempty ({c // c ∈ A} → S) := inferInstance
  exact marginal_normalize_of_split
    (R := fun r => restWeight F A ((regionSplit A).symm (f₀, r)))
    (fun f r => weight_split_of_blanket_empty hb f f₀ r r₀)
    (sum_pos (fun r _ => prod_pos fun i _ => hF i _) univ_nonempty).ne'

/-- **Observations elsewhere do not change the marginal of an uncoupled region.**  Let
`F` be a model in which no factor reads both a cell of `A` and a cell outside, and let
`G` be any further factors that do not touch `A`, for instance the likelihoods of
observations whose footprints avoid `A`.  Then the marginal on `A` is the same with and
without `G`. -/
theorem marginal_sum_elim_of_disjoint [Nonempty S] {κ : Type*} [Fintype κ]
    {F : ι → Factor K Cell S} {G : κ → Factor K Cell S} (hF : ∀ i w, 0 < (F i).val w)
    (hG : ∀ k w, 0 < (G k).val w) (hb : markovBlanket F A = ∅)
    (hdisj : ∀ k, Disjoint (G k).scope A) :
    marginal A (normalize (weight (Sum.elim F G))) = marginal A (normalize (weight F)) := by
  obtain ⟨f₀⟩ : Nonempty ({c // c ∈ A} → S) := inferInstance
  obtain ⟨r₀⟩ : Nonempty ({c // c ∉ A} → S) := inferInstance
  rw [marginal_of_blanket_empty hF hb r₀]
  refine marginal_normalize_of_split
    (R := fun r => restWeight F A ((regionSplit A).symm (f₀, r)) *
      weight G ((regionSplit A).symm (f₀, r))) (fun f r => ?_)
    (sum_pos (fun r _ => mul_pos (prod_pos fun i _ => hF i _) (prod_pos fun k _ => hG k _))
      univ_nonempty).ne'
  have hGc : weight G ((regionSplit A).symm (f, r)) = weight G ((regionSplit A).symm (f₀, r)) :=
    prod_congr rfl fun k _ => (G k).congr' _ _ fun c hc =>
      regionSplit_symm_agree f f₀ r c (disjoint_left.1 (hdisj k) hc)
  rw [weight_sum_elim', weight_split_of_blanket_empty hb f f₀ r r₀, hGc, mul_assoc]

end SymbolEmergence.Spatial
