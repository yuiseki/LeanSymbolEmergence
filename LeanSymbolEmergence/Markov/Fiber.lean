/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Markov.MetropolisHastings

/-!
# Kernels that update one block of a state and freeze the rest

Gibbs sampling, Metropolis-within-Gibbs and every "local update" of a multi-agent
protocol have the same shape: the state `x : S` is split by an equivalence
`e : S ≃ F × C` into a part `F` that is updated and a part `C` that is kept, and the
update of `F` is a kernel `P c` on `F` that may depend on the kept part `c`.

## Main definitions

* `liftFiber e P`: the kernel on `S` that keeps the `C`-part and moves the `F`-part by
  `P c`.
* `gibbsKernel g`: draw a fresh state from `normalize g`, ignoring the current one.

## Main statements

* `liftFiber_isReversible`, `liftFiber_isStationary`: if for every frozen value `c` the
  kernel `P c` is reversible (stationary) for the weight restricted to the fiber over
  `c`, then the lifted kernel is reversible (stationary) for the whole weight.
  This is the principle that makes Gibbs sampling and Metropolis-within-Gibbs correct:
  a step that is correct for each conditional distribution is correct for the joint.
* `liftFiber_mem_rowStochastic`.
* `liftFiber_isReversible_of_factor`, `liftFiber_isStationary_of_factor`: if on every
  fiber the weight is a "local" weight times a factor that is constant on the fiber,
  it is enough that the fiber kernel is correct for the local weight.  The factors that
  the update cannot change cancel.
* `gibbsKernel_isReversible`, `gibbsKernel_isStationary`: exact resampling from a
  conditional distribution leaves it invariant.
-/

namespace SymbolEmergence

open Finset Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S F C : Type*} [Fintype S] [Fintype F] [Fintype C]
  [DecidableEq S] [DecidableEq F] [DecidableEq C]

/-- The kernel on `S` that freezes the `C`-component of `e x` and moves the
`F`-component by the kernel `P c`, where `c` is the frozen component. -/
def liftFiber (e : S ≃ F × C) (P : C → Matrix F F K) : Matrix S S K :=
  Matrix.of fun x y => if (e x).2 = (e y).2 then P (e x).2 (e x).1 (e y).1 else 0

lemma liftFiber_apply (e : S ≃ F × C) (P : C → Matrix F F K) (x y : S) :
    liftFiber e P x y = if (e x).2 = (e y).2 then P (e x).2 (e x).1 (e y).1 else 0 := rfl

variable {e : S ≃ F × C} {P : C → Matrix F F K} {J : S → K}

/-- **Blockwise detailed balance.**  A kernel that is reversible on every fiber is
reversible on the whole space. -/
theorem liftFiber_isReversible
    (h : ∀ c, IsReversible (fun f => J (e.symm (f, c))) (P c)) :
    IsReversible J (liftFiber e P) := by
  intro x y
  rw [liftFiber_apply, liftFiber_apply]
  by_cases hc : (e x).2 = (e y).2
  · have key := h (e x).2 (e x).1 (e y).1
    have hx : e.symm ((e x).1, (e x).2) = x := by simp
    have hy : e.symm ((e y).1, (e x).2) = y := by rw [hc]; simp
    simp only [hx, hy] at key
    rw [hc] at key
    simp only [hc, ↓reduceIte]
    exact key
  · have hc' : ¬ (e y).2 = (e x).2 := fun h => hc h.symm
    simp only [hc, hc', ↓reduceIte, mul_zero]

/-- **Blockwise stationarity.**  A kernel that leaves the weight of every fiber
invariant leaves the whole weight invariant. -/
theorem liftFiber_isStationary
    (h : ∀ c, IsStationary (fun f => J (e.symm (f, c))) (P c)) :
    IsStationary J (liftFiber e P) := by
  funext y
  rw [vecMul_apply', ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [liftFiber_apply, Equiv.apply_symm_apply, mul_ite, mul_zero]
  calc ∑ f, ∑ c, (if c = (e y).2 then J (e.symm (f, c)) * P c f (e y).1 else 0)
      = ∑ f, J (e.symm (f, (e y).2)) * P (e y).2 f (e y).1 :=
        sum_congr rfl fun f _ => by rw [sum_ite_eq']; simp
    _ = J (e.symm ((e y).1, (e y).2)) := congrFun (h (e y).2) (e y).1
    _ = J y := by simp

omit [DecidableEq F] in
/-- Detailed balance does not see a factor that is constant on the state space. -/
theorem IsReversible.mul_of_const {L R : F → K} {P : Matrix F F K} (h : IsReversible L P)
    (hR : ∀ f f', R f = R f') : IsReversible (fun f => L f * R f) P := by
  intro x y
  calc L x * R x * P x y = R x * (L x * P x y) := by ring
    _ = R y * (L y * P y x) := by rw [h x y, hR x y]
    _ = L y * R y * P y x := by ring

/-- Stationarity does not see a factor that is constant on the state space. -/
theorem IsStationary.mul_of_const {L R : F → K} {P : Matrix F F K} (h : IsStationary L P)
    (hR : ∀ f f', R f = R f') : IsStationary (fun f => L f * R f) P := by
  funext y
  have := congrFun h y
  simp only [vecMul_apply'] at this ⊢
  rw [← this, sum_mul]
  exact sum_congr rfl fun x _ => by rw [hR x y]; ring

/-- **Factors that the update cannot change cancel (detailed balance).**  Suppose that
on the fiber over every frozen value `c` the weight is `L · * R ·` with `R` constant on
the fiber.  Then a fiber kernel that is reversible for the local weight `L` alone lifts
to a kernel that is reversible for the whole weight. -/
theorem liftFiber_isReversible_of_factor {L R : S → K} (hJ : ∀ x, J x = L x * R x)
    (hR : ∀ c f f', R (e.symm (f, c)) = R (e.symm (f', c)))
    (h : ∀ c, IsReversible (fun f => L (e.symm (f, c))) (P c)) :
    IsReversible J (liftFiber e P) :=
  liftFiber_isReversible fun c => by
    simp only [hJ]
    exact (h c).mul_of_const (hR c)

/-- **Factors that the update cannot change cancel (stationarity).** -/
theorem liftFiber_isStationary_of_factor {L R : S → K} (hJ : ∀ x, J x = L x * R x)
    (hR : ∀ c f f', R (e.symm (f, c)) = R (e.symm (f', c)))
    (h : ∀ c, IsStationary (fun f => L (e.symm (f, c))) (P c)) :
    IsStationary J (liftFiber e P) :=
  liftFiber_isStationary fun c => by
    simp only [hJ]
    exact (h c).mul_of_const (hR c)

/-- A move inside a fiber has the probability the fiber kernel gives it. -/
lemma liftFiber_apply_of_eq {x y : S} (h : (e x).2 = (e y).2) :
    liftFiber e P x y = P (e x).2 (e x).1 (e y).1 := by
  simp only [liftFiber_apply, h, ↓reduceIte]

/-- The lifted kernel has non-negative entries when every fiber kernel has. -/
lemma liftFiber_nonneg (h : ∀ c f f', 0 ≤ P c f f') (x y : S) : 0 ≤ liftFiber e P x y := by
  rw [liftFiber_apply]
  split_ifs
  · exact h _ _ _
  · exact le_rfl

/-- The lifted kernel is stochastic when every fiber kernel is. -/
theorem liftFiber_mem_rowStochastic (h : ∀ c, P c ∈ rowStochastic K F) :
    liftFiber e P ∈ rowStochastic K S := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [liftFiber_apply]
    split_ifs
    · exact nonneg_of_mem_rowStochastic (h _)
    · exact le_rfl
  · rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [liftFiber_apply, Equiv.apply_symm_apply]
    calc ∑ f, ∑ c, (if (e x).2 = c then P (e x).2 (e x).1 f else 0)
        = ∑ f, P (e x).2 (e x).1 f := sum_congr rfl fun f _ => by rw [sum_ite_eq]; simp
      _ = 1 := sum_row_of_mem_rowStochastic (h _) _

/-- Within a fiber, the lifted kernel is the fiber kernel. -/
lemma liftFiber_apply_symm (c : C) (f f' : F) :
    liftFiber e P (e.symm (f, c)) (e.symm (f', c)) = P c f f' := by
  simp [liftFiber_apply]

/-! ### Exact resampling -/

/-- The Gibbs kernel for a weight `g`: forget the current state and draw a new one from
`normalize g`. -/
def gibbsKernel (g : F → K) : Matrix F F K := indepKernel (normalize g)

omit [DecidableEq F] in
/-- Exact resampling is reversible for the weight it resamples from. -/
theorem gibbsKernel_isReversible (g : F → K) : IsReversible g (gibbsKernel g) := by
  intro x y
  simp only [gibbsKernel, indepKernel_apply, normalize_apply]
  ring

lemma gibbsKernel_mem_rowStochastic {g : F → K} (hg : ∀ f, 0 ≤ g f) (hpos : 0 < mass g) :
    gibbsKernel g ∈ rowStochastic K F :=
  indepKernel_mem_rowStochastic (isPMF_normalize hg hpos)

/-- Exact resampling leaves the weight invariant. -/
theorem gibbsKernel_isStationary {g : F → K} (hg : ∀ f, 0 ≤ g f) (hpos : 0 < mass g) :
    IsStationary g (gibbsKernel g) :=
  (gibbsKernel_isReversible g).isStationary (gibbsKernel_mem_rowStochastic hg hpos)

/-- Stationarity does not see a constant factor of the weight. -/
theorem IsStationary.const_mul {π : F → K} {P : Matrix F F K} (h : IsStationary π P) (c : K) :
    IsStationary (fun f => c * π f) P := by
  funext y
  have := congrFun h y
  simp only [vecMul_apply'] at this ⊢
  rw [← this, mul_sum]
  exact sum_congr rfl fun x _ => by ring

end SymbolEmergence
