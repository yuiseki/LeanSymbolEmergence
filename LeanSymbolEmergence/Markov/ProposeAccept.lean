/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Markov.Fiber
import LeanSymbolEmergence.Distributed.TwoAgent

/-!
# Propose–accept kernels and factorized acceptance

Metropolis–Hastings, the two-agent exchange of the naming game and every decentralized
update in this library have one shape: a state `y` is proposed from `Q x ·` and accepted
with probability `a x y`; otherwise the chain stays at `x`.

## Main definitions

* `proposeAccept Q a`: the kernel of "propose with `Q`, accept with `a`".
* `factorizedAccept g t`: the acceptance probability `∏ j ∈ t, min 1 (g j y / g j x)`,
  in which every judge `j ∈ t` decides independently from its own weight `g j`, and the
  move is made only if all of them accept.

## Main statements

* `mhKernel_eq_proposeAccept`, `exchangeKernel_eq_proposeAccept`: the existing kernels
  are instances, by definition.
* `proposeAccept_isReversible_of_flow`, `proposeAccept_mem_rowStochastic`.
* `factorizedMH_isReversible`: if the proposal is reversible for a weight `u`
  (in particular if it is symmetric, `u = 1`), then proposing with it and accepting
  unanimously is reversible for `u x * ∏ j ∈ t, g j x`.  Only non-negativity is used.
* `factorizedAccept_le`: the unanimous acceptance probability is at most
  `min 1 (∏ g j y / ∏ g j x)`, the acceptance probability of a single judge who knows
  all the weights.  The two kernels have the same reversible weight but are different
  kernels; `factorizedAccept_ne_central` is a concrete instance.

The factorized acceptance rule is standard: it is the "factorized Metropolis filter" of
the event-chain Monte Carlo literature and the acceptance rule of delayed-acceptance
MCMC.  See `docs/literature-review.md`.
-/

namespace SymbolEmergence

open Finset Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `a * min 1 (b / a) = min a b` for non-negative `a`, `b`, including `a = 0`. -/
lemma mul_min_one_div {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : a * min 1 (b / a) = min a b := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, min_eq_left hb]
  · rw [mul_min_of_nonneg _ _ ha, mul_one, mul_div_cancel₀ _ h.ne']

/-- Propose `y` from `Q x ·` and accept it with probability `a x y`; on rejection stay
at `x`. -/
def proposeAccept (Q : Matrix α α K) (a : α → α → K) : Matrix α α K :=
  Matrix.of fun x y => Q x y * a x y + if x = y then ∑ z, Q x z * (1 - a x z) else 0

lemma proposeAccept_apply (Q : Matrix α α K) (a : α → α → K) (x y : α) :
    proposeAccept Q a x y =
      Q x y * a x y + if x = y then ∑ z, Q x z * (1 - a x z) else 0 := rfl

lemma proposeAccept_apply_of_ne (Q : Matrix α α K) (a : α → α → K) {x y : α} (h : x ≠ y) :
    proposeAccept Q a x y = Q x y * a x y := by
  simp [proposeAccept_apply, h]

/-- Metropolis–Hastings is "propose, then accept with the MH ratio". -/
lemma mhKernel_eq_proposeAccept (π : α → K) (Q : Matrix α α K) :
    mhKernel π Q = proposeAccept Q (mhAccept π Q) := rfl

/-- The two-agent exchange is "the speaker proposes, the listener accepts". -/
lemma exchangeKernel_eq_proposeAccept (s : Speaker K α) (l : Listener K α) :
    exchangeKernel s l = proposeAccept (indepKernel s.utter) l.accept := rfl

variable {Q : Matrix α α K} {a : α → α → K}

/-- A propose–accept kernel is stochastic when the proposal is stochastic and the
acceptance is a probability. -/
theorem proposeAccept_mem_rowStochastic (hQ : Q ∈ rowStochastic K α)
    (h0 : ∀ x y, 0 ≤ a x y) (h1 : ∀ x y, a x y ≤ 1) :
    proposeAccept Q a ∈ rowStochastic K α := by
  have hQ0 : ∀ x y, 0 ≤ Q x y := fun x y => nonneg_of_mem_rowStochastic hQ
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [proposeAccept_apply]
    refine add_nonneg (mul_nonneg (hQ0 x y) (h0 x y)) ?_
    split_ifs
    · exact sum_nonneg fun z _ => mul_nonneg (hQ0 x z) (sub_nonneg.2 (h1 x z))
    · exact le_rfl
  · simp only [proposeAccept_apply, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    calc ∑ z, Q x z * a x z + ∑ z, Q x z * (1 - a x z) = ∑ z, Q x z := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun z _ => by ring
      _ = 1 := sum_row_of_mem_rowStochastic hQ x

/-- Detailed balance of a propose–accept kernel follows from symmetry of the accepted
flows. -/
theorem proposeAccept_isReversible_of_flow {π : α → K}
    (h : ∀ x y, π x * (Q x y * a x y) = π y * (Q y x * a y x)) :
    IsReversible π (proposeAccept Q a) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [proposeAccept_apply_of_ne Q a hxy, proposeAccept_apply_of_ne Q a (Ne.symm hxy)]
    exact h x y

/-- A proposed and accepted move has positive probability. -/
theorem proposeAccept_pos (hQ : ∀ x y, 0 ≤ Q x y) (h1 : ∀ x y, a x y ≤ 1) {x y : α}
    (hq : 0 < Q x y) (ha : 0 < a x y) : 0 < proposeAccept Q a x y := by
  rw [proposeAccept_apply]
  refine add_pos_of_pos_of_nonneg (mul_pos hq ha) ?_
  split_ifs
  · exact sum_nonneg fun z _ => mul_nonneg (hQ x z) (sub_nonneg.2 (h1 x z))
  · exact le_rfl

/-- The proposal that draws a state uniformly at random, whatever the current state.
It is symmetric and reaches every state. -/
def uniformKernel (K : Type*) [Field K] (α : Type*) [Fintype α] : Matrix α α K :=
  Matrix.of fun _ _ => 1 / (Fintype.card α : K)

omit [DecidableEq α] in
@[simp] lemma uniformKernel_apply (x y : α) :
    uniformKernel K α x y = 1 / (Fintype.card α : K) := rfl

omit [DecidableEq α] in
lemma uniformKernel_pos [Nonempty α] (x y : α) : 0 < uniformKernel K α x y := by
  rw [uniformKernel_apply]
  exact one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

lemma uniformKernel_mem_rowStochastic [Nonempty α] :
    uniformKernel K α ∈ rowStochastic K α := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun x y => (uniformKernel_pos x y).le, fun x => ?_⟩
  have h : (Fintype.card α : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [uniformKernel_apply, h]

/-! ### Factorized (unanimous) acceptance -/

section Factorized

variable {J : Type*}

/-- Every judge `j ∈ t` accepts the move `x → y` independently with probability
`min 1 (g j y / g j x)`; the move is made if all accept. -/
def factorizedAccept (g : J → α → K) (t : Finset J) (x y : α) : K :=
  ∏ j ∈ t, min 1 (g j y / g j x)

variable {g : J → α → K} {t : Finset J}

omit [Fintype α] [DecidableEq α] in
lemma factorizedAccept_nonneg (hg : ∀ j x, 0 ≤ g j x) (x y : α) :
    0 ≤ factorizedAccept g t x y :=
  prod_nonneg fun j _ => le_min zero_le_one (div_nonneg (hg j y) (hg j x))

omit [Fintype α] [DecidableEq α] in
lemma factorizedAccept_pos (hg : ∀ j x, 0 < g j x) (x y : α) :
    0 < factorizedAccept g t x y :=
  prod_pos fun j _ => lt_min zero_lt_one (div_pos (hg j y) (hg j x))

omit [Fintype α] [DecidableEq α] in
lemma factorizedAccept_le_one (hg : ∀ j x, 0 ≤ g j x) (x y : α) :
    factorizedAccept g t x y ≤ 1 :=
  prod_le_one₀ (fun j _ => le_min zero_le_one (div_nonneg (hg j y) (hg j x)))
    fun _ _ => min_le_left _ _

omit [Fintype α] [DecidableEq α] in
/-- The weight flowing through a unanimous decision: every judge contributes the
minimum of its two weights. -/
lemma prod_mul_factorizedAccept (hg : ∀ j x, 0 ≤ g j x) (x y : α) :
    (∏ j ∈ t, g j x) * factorizedAccept g t x y = ∏ j ∈ t, min (g j x) (g j y) := by
  simp only [factorizedAccept, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => mul_min_one_div (hg j x) (hg j y)

/-- **Factorized Metropolis–Hastings.**  If the proposal `Q` is reversible for a weight
`u` (symmetric proposals are the case `u = 1`), then proposing with `Q` and accepting
unanimously, each judge using only its own weight, is reversible for the product of `u`
and all the judges' weights.  Only non-negativity of the judges' weights is used. -/
theorem factorizedMH_isReversible (hg : ∀ j x, 0 ≤ g j x) {u : α → K}
    (hQ : IsReversible u Q) :
    IsReversible (fun x => u x * ∏ j ∈ t, g j x)
      (proposeAccept Q (factorizedAccept g t)) := by
  refine proposeAccept_isReversible_of_flow fun x y => ?_
  have hx := prod_mul_factorizedAccept (t := t) hg x y
  have hy := prod_mul_factorizedAccept (t := t) hg y x
  have hs : ∏ j ∈ t, min (g j y) (g j x) = ∏ j ∈ t, min (g j x) (g j y) :=
    prod_congr rfl fun j _ => min_comm _ _
  calc (u x * ∏ j ∈ t, g j x) * (Q x y * factorizedAccept g t x y)
      = u x * Q x y * ((∏ j ∈ t, g j x) * factorizedAccept g t x y) := by ring
    _ = u y * Q y x * ((∏ j ∈ t, g j y) * factorizedAccept g t y x) := by
        rw [hx, hy, hs, hQ x y]
    _ = _ := by ring

/-- The factorized kernel is stochastic. -/
theorem factorizedMH_mem_rowStochastic (hg : ∀ j x, 0 ≤ g j x)
    (hQ : Q ∈ rowStochastic K α) :
    proposeAccept Q (factorizedAccept g t) ∈ rowStochastic K α :=
  proposeAccept_mem_rowStochastic hQ (factorizedAccept_nonneg hg) (factorizedAccept_le_one hg)

omit [Fintype α] [DecidableEq α] in
/-- **Unanimity accepts less often than a single judge who knows everything.**  The
product of the local acceptance probabilities is at most the acceptance probability
computed from the product of the weights. -/
theorem factorizedAccept_le (hg : ∀ j x, 0 ≤ g j x) (x y : α) :
    factorizedAccept g t x y ≤ min 1 ((∏ j ∈ t, g j y) / ∏ j ∈ t, g j x) := by
  refine le_min (factorizedAccept_le_one hg x y) ?_
  rw [← prod_div_distrib]
  exact prod_le_prod₀ (fun j _ => le_min zero_le_one (div_nonneg (hg j y) (hg j x)))
    fun j _ => min_le_right _ _

end Factorized

/-- **Unanimous and centralized acceptance differ.**  Two judges whose weights change by
the factors `2` and `1/2` accept jointly with probability `1/2`, while a single judge
with the product weight, which does not change, accepts with probability `1`. -/
theorem factorizedAccept_ne_central :
    factorizedAccept (fun (j : Bool) (x : Bool) => if j = x then (2 : ℚ) else 1) univ
        false true = 1 / 2 ∧
      min (1 : ℚ) ((∏ j : Bool, if j = true then (2 : ℚ) else 1) /
        ∏ j : Bool, if j = false then (2 : ℚ) else 1) = 1 := by
  refine ⟨?_, ?_⟩
  · norm_num [factorizedAccept]
  · norm_num

end SymbolEmergence
