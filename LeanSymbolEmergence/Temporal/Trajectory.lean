/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Temporal.Filter

/-!
# Trajectories, filtering, smoothing and prediction

A world evolves through states `x₀, x₁, …, xₙ` of a finite type.  Time step `k` is a
`Step`: the transition kernel into time `k` and the likelihood of what is observed at
time `k`.  Both may depend on `k` (time-dependent dynamics and observation models).

The joint weight of a whole trajectory and the observation history is

  `trajWeight μ ss x₀ [x₁, …, xₙ] = μ x₀ * ∏ k, trans k x_{k-1} x_k * lik k x_k`.

## Main definitions

* `Step`, `pathWeight`, `trajWeight`: the trajectory model.
* `sumPaths n f`: the sum of `f` over all state sequences of length `n`.
* `fwd μ ss`: the forward variable; `bwd ss`: the backward variable.
* `filterS μ ss`: the sequential Bayes filter with time-dependent steps.
* `predictObs obs ν`: the predictive distribution of an observation.

## Main statements

* `fwd_eq_sum_paths`: the forward variable at the last time is the sum of the
  trajectory weight over all trajectories ending in the given state.
* `filterS_eq_normalize_fwd`, `filterS_eq_trajectory_marginal`: the sequential filter
  is the marginal, on the current state, of the posterior over whole trajectories.
* `sumPaths_pathWeight`: the backward variable is the total weight of the futures of a
  state.
* `smoothing`: for a history split into past `pre` and future `post`, the sum of the
  trajectory weight over all trajectories whose state at the split time is `y` equals
  `fwd μ pre y * bwd post y`.  Forward–backward smoothing is marginalization of whole
  trajectories.
* `sum_fwd_mul_bwd`: the total `∑ y, fwd μ pre y * bwd post y` is the same for every
  split; it is the probability of the observation history.
* `isPMF_smoothed`, `isPMF_predictObs`, `isPMF_predict_pow`: smoothed, predicted-state and
  predicted-observation distributions are probability distributions.
* `filter_eq_filterS`, `forward_eq_fwd`: the time-homogeneous filter of
  `Temporal/Filter.lean` is the special case of equal kernels.

These are the classical forward–backward identities of hidden Markov models.
-/

namespace SymbolEmergence

open Finset Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type*} [Fintype α]

/-- One time step: the transition into the next time and the likelihood of what is
observed there. -/
structure Step (K : Type*) (α : Type*) where
  /-- `trans x y`: probability of moving from `x` to `y`. -/
  trans : Matrix α α K
  /-- Likelihood of the observation made after the move, as a function of the new
  state. -/
  lik : α → K

/-- The weight of the states `ys` visited after `x`, along the steps `ss`. -/
def pathWeight : α → List (Step K α) → List α → K
  | _, [], [] => 1
  | x, s :: ss, y :: ys => s.trans x y * s.lik y * pathWeight y ss ys
  | _, [], _ :: _ => 0
  | _, _ :: _, [] => 0

/-- The joint weight of a trajectory `x₀ :: ys` and the observation history. -/
def trajWeight (μ : α → K) (ss : List (Step K α)) (x₀ : α) (ys : List α) : K :=
  μ x₀ * pathWeight x₀ ss ys

/-- The sum of `f` over all state sequences of length `n`. -/
def sumPaths : ℕ → (List α → K) → K
  | 0, f => f []
  | n + 1, f => ∑ y, sumPaths n fun ys => f (y :: ys)

/-- The forward variable: unnormalized law of the current state given the history. -/
def fwd : (α → K) → List (Step K α) → α → K
  | μ, [] => μ
  | μ, s :: ss => fwd (fun y => (∑ x, μ x * s.trans x y) * s.lik y) ss

/-- The backward variable: probability of the future observations given the current
state. -/
def bwd : List (Step K α) → α → K
  | [] => fun _ => 1
  | s :: ss => fun x => ∑ y, s.trans x y * s.lik y * bwd ss y

/-! ### Sums over paths -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sumPaths_congr {n : ℕ} {f g : List α → K} (h : ∀ ys, ys.length = n → f ys = g ys) :
    sumPaths n f = sumPaths n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    exact sum_congr rfl fun y _ => ih fun ys hys => h (y :: ys) (by simp [hys])

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sumPaths_mul_left (n : ℕ) (c : K) (f : List α → K) :
    sumPaths n (fun ys => c * f ys) = c * sumPaths n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sumPaths, ih, mul_sum]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sumPaths_mul_right (n : ℕ) (c : K) (f : List α → K) :
    sumPaths n (fun ys => f ys * c) = sumPaths n f * c := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sumPaths, ih, sum_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype α] in
lemma sumPaths_sum_comm [Fintype α] {β : Type*} (s : Finset β) (n : ℕ) (f : β → List α → K) :
    sumPaths n (fun ys => ∑ b ∈ s, f b ys) = ∑ b ∈ s, sumPaths n (f b) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sumPaths, ih]
    exact sum_comm

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A sum over sequences of length `k + m` is a sum over a prefix of length `k` and a
suffix of length `m`. -/
lemma sumPaths_add (k m : ℕ) (f : List α → K) :
    sumPaths (k + m) f = sumPaths k fun a => sumPaths m fun b => f (a ++ b) := by
  induction k generalizing f with
  | zero => simp [sumPaths]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [sumPaths]
    exact sum_congr rfl fun y _ => ih _

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The backward variable is the total weight of the futures of a state.** -/
theorem sumPaths_pathWeight (x : α) (ss : List (Step K α)) :
    sumPaths ss.length (pathWeight x ss) = bwd ss x := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.length_cons, sumPaths, pathWeight, bwd]
    exact sum_congr rfl fun y _ => by rw [sumPaths_mul_left, ih]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype α] in
/-- The weight of a path through `pre ++ post` is the weight of its part through `pre`
times the weight of its part through `post`, started where the first part ended. -/
lemma pathWeight_append (x : α) (pre post : List (Step K α)) (a b : List α)
    (h : a.length = pre.length) :
    pathWeight x (pre ++ post) (a ++ b) =
      pathWeight x pre a * pathWeight (a.getLastD x) post b := by
  induction pre generalizing x a with
  | nil =>
    obtain rfl : a = [] := List.length_eq_zero_iff.1 h
    simp [pathWeight]
  | cons s pre ih =>
    cases a with
    | nil => simp at h
    | cons y a =>
      simp only [List.cons_append, pathWeight, List.getLastD_cons]
      rw [ih y a (by simpa using h)]
      ring

/-! ### Filtering is marginalization of trajectories -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The forward variable is a sum over trajectories.**  `fwd μ ss y` is the total
weight of the trajectories that are in state `y` at the last time. -/
theorem fwd_eq_sum_paths [DecidableEq α] (μ : α → K) (ss : List (Step K α)) (y : α) :
    fwd μ ss y = ∑ x₀, sumPaths ss.length fun ys =>
      trajWeight μ ss x₀ ys * if ys.getLastD x₀ = y then 1 else 0 := by
  induction ss generalizing μ with
  | nil => simp [fwd, sumPaths, trajWeight, pathWeight]
  | cons s ss ih =>
    simp only [fwd, List.length_cons, sumPaths, List.getLastD_cons]
    rw [ih, sum_comm]
    refine sum_congr rfl fun y₁ _ => ?_
    rw [← sumPaths_sum_comm]
    refine sumPaths_congr fun ys _ => ?_
    simp only [trajWeight, pathWeight, sum_mul]
    exact sum_congr rfl fun x₀ _ => by ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma fwd_append (μ : α → K) (pre post : List (Step K α)) :
    fwd μ (pre ++ post) = fwd (fwd μ pre) post := by
  induction pre generalizing μ with
  | nil => rfl
  | cons s pre ih => simp only [List.cons_append, fwd, ih]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The probability of the observation history, computed forwards or backwards. -/
theorem sum_fwd_eq_sum_bwd (μ : α → K) (ss : List (Step K α)) :
    ∑ y, fwd μ ss y = ∑ x, μ x * bwd ss x := by
  induction ss generalizing μ with
  | nil => simp [fwd, bwd]
  | cons s ss ih =>
    simp only [fwd, bwd]
    rw [ih]
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Every split gives the same total.**  `∑ y, fwd μ pre y * bwd post y` is the
probability of the whole observation history, wherever the history is split. -/
theorem sum_fwd_mul_bwd (μ : α → K) (pre post : List (Step K α)) :
    ∑ y, fwd μ pre y * bwd post y = ∑ y, fwd μ (pre ++ post) y := by
  rw [fwd_append, sum_fwd_eq_sum_bwd]

/-! ### Smoothing -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Forward–backward smoothing is marginalization of whole trajectories.**  Split the
history into the steps `pre` up to some time and the steps `post` after it.  The total
weight of the trajectories that are in state `y` at the split time is the product of
the forward variable of the past and the backward variable of the future. -/
theorem smoothing [DecidableEq α] (μ : α → K) (pre post : List (Step K α)) (y : α) :
    (∑ x₀, sumPaths (pre.length + post.length) fun ys =>
      trajWeight μ (pre ++ post) x₀ ys *
        if (ys.take pre.length).getLastD x₀ = y then 1 else 0) =
      fwd μ pre y * bwd post y := by
  rw [fwd_eq_sum_paths, sum_mul]
  refine sum_congr rfl fun x₀ _ => ?_
  rw [sumPaths_add, ← sumPaths_mul_right]
  refine sumPaths_congr fun a ha => ?_
  have h1 : ∀ b : List α, trajWeight μ (pre ++ post) x₀ (a ++ b) *
      (if ((a ++ b).take pre.length).getLastD x₀ = y then 1 else 0) =
      (trajWeight μ pre x₀ a * if a.getLastD x₀ = y then 1 else 0) *
        pathWeight (a.getLastD x₀) post b := by
    intro b
    rw [← ha, List.take_left' rfl, trajWeight, pathWeight_append x₀ pre post a b ha, trajWeight]
    ring
  simp only [h1]
  rw [sumPaths_mul_left, sumPaths_pathWeight]
  by_cases hy : a.getLastD x₀ = y
  · rw [hy]
  · simp only [hy, ↓reduceIte]; ring

/-- The smoothed distribution of the state at the split time. -/
def smoothed (μ : α → K) (pre post : List (Step K α)) : α → K :=
  normalize fun y => fwd μ pre y * bwd post y

lemma fwd_nonneg {μ : α → K} (hμ : ∀ x, 0 ≤ μ x) {ss : List (Step K α)}
    (hT : ∀ s ∈ ss, ∀ x y, 0 ≤ s.trans x y) (hl : ∀ s ∈ ss, ∀ x, 0 ≤ s.lik x) (y : α) :
    0 ≤ fwd μ ss y := by
  induction ss generalizing μ with
  | nil => exact hμ y
  | cons s ss ih =>
    refine ih (fun y => mul_nonneg (sum_nonneg fun x _ => mul_nonneg (hμ x)
      (hT s (by simp) x y)) (hl s (by simp) y)) (fun s' hs' => hT s' (by simp [hs']))
      fun s' hs' => hl s' (by simp [hs'])

lemma bwd_nonneg {ss : List (Step K α)} (hT : ∀ s ∈ ss, ∀ x y, 0 ≤ s.trans x y)
    (hl : ∀ s ∈ ss, ∀ x, 0 ≤ s.lik x) (x : α) : 0 ≤ bwd ss x := by
  induction ss generalizing x with
  | nil => exact zero_le_one
  | cons s ss ih =>
    exact sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hT s (by simp) x y) (hl s (by simp) y))
      (ih (fun s' hs' => hT s' (by simp [hs'])) (fun s' hs' => hl s' (by simp [hs'])) y)

/-- **The smoothed distribution is a probability distribution** whenever the observation
history has positive probability. -/
theorem isPMF_smoothed {μ : α → K} (hμ : ∀ x, 0 ≤ μ x) {pre post : List (Step K α)}
    (hT : ∀ s ∈ pre ++ post, ∀ x y, 0 ≤ s.trans x y) (hl : ∀ s ∈ pre ++ post, ∀ x, 0 ≤ s.lik x)
    (hZ : 0 < ∑ y, fwd μ (pre ++ post) y) : IsPMF (smoothed μ pre post) :=
  isPMF_normalize
    (fun y => mul_nonneg
      (fwd_nonneg hμ (fun s hs => hT s (List.mem_append_left _ hs))
        (fun s hs => hl s (List.mem_append_left _ hs)) y)
      (bwd_nonneg (fun s hs => hT s (List.mem_append_right _ hs))
        (fun s hs => hl s (List.mem_append_right _ hs)) y))
    (by rw [mass, sum_fwd_mul_bwd]; exact hZ)

/-! ### The sequential filter with time-dependent steps -/

/-- The sequential Bayes filter: at every step predict with that step's kernel and
condition on that step's observation. -/
def filterS : (α → K) → List (Step K α) → α → K
  | μ, [] => μ
  | μ, s :: ss => filterS (posterior (μ ᵥ* s.trans) s.lik) ss

/-- Every evidence met by the filter is non-zero. -/
def EvidS : (α → K) → List (Step K α) → Prop
  | _, [] => True
  | μ, s :: ss => evidence (μ ᵥ* s.trans) s.lik ≠ 0 ∧ EvidS (posterior (μ ᵥ* s.trans) s.lik) ss

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma fwd_const_mul (c : K) (μ : α → K) (ss : List (Step K α)) :
    fwd (fun x => c * μ x) ss = fun x => c * fwd μ ss x := by
  induction ss generalizing μ with
  | nil => rfl
  | cons s ss ih =>
    have h : (fun y => (∑ x, c * μ x * s.trans x y) * s.lik y) =
        fun y => c * ((∑ x, μ x * s.trans x y) * s.lik y) := by
      funext y
      simp only [mul_sum, sum_mul]
      exact sum_congr rfl fun x _ => by ring
    simp only [fwd]
    rw [h, ih]

/-- **The sequential filter is the normalized forward variable**, for time-dependent
kernels and observation models. -/
theorem filterS_eq_normalize_fwd {μ : α → K} {ss : List (Step K α)} (hμ : mass μ = 1)
    (h : EvidS μ ss) : filterS μ ss = normalize (fwd μ ss) := by
  induction ss generalizing μ with
  | nil => simp only [filterS, fwd]; exact (normalize_eq_self hμ).symm
  | cons s ss ih =>
    obtain ⟨h1, h2⟩ := h
    have hmass : mass (posterior (μ ᵥ* s.trans) s.lik) = 1 := mass_normalize h1
    have hstep : posterior (μ ᵥ* s.trans) s.lik =
        fun y => (evidence (μ ᵥ* s.trans) s.lik)⁻¹ * ((∑ x, μ x * s.trans x y) * s.lik y) := by
      funext y
      rw [posterior_apply, vecMul_apply', div_eq_mul_inv]
      ring
    simp only [filterS, fwd]
    rw [ih hmass h2, hstep, fwd_const_mul, normalize_const_mul (inv_ne_zero h1)]

/-- **Sequential filtering is the marginal of the trajectory posterior.**  The filter's
output is the normalization, over the current state `y`, of the total weight of all
trajectories ending in `y`. -/
theorem filterS_eq_trajectory_marginal [DecidableEq α] {μ : α → K} {ss : List (Step K α)}
    (hμ : mass μ = 1) (h : EvidS μ ss) :
    filterS μ ss = normalize fun y => ∑ x₀, sumPaths ss.length fun ys =>
      trajWeight μ ss x₀ ys * if ys.getLastD x₀ = y then 1 else 0 := by
  rw [filterS_eq_normalize_fwd hμ h]
  congr 1
  funext y
  exact fwd_eq_sum_paths μ ss y

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The time-homogeneous forward recursion is the special case of equal kernels. -/
theorem forward_eq_fwd (T : Matrix α α K) (μ : α → K) (ls : List (α → K)) :
    forward T μ ls = fwd μ (ls.map fun l => ⟨T, l⟩) := by
  induction ls generalizing μ with
  | nil => rfl
  | cons l ls ih =>
    simp only [forward, List.map_cons, fwd]
    rw [ih]
    rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The time-homogeneous filter is the special case of equal kernels. -/
theorem filter_eq_filterS (T : Matrix α α K) (μ : α → K) (ls : List (α → K)) :
    filter T μ ls = filterS μ (ls.map fun l => ⟨T, l⟩) := by
  induction ls generalizing μ with
  | nil => rfl
  | cons l ls ih =>
    simp only [filter, List.map_cons, filterS]
    rw [ih]
    rfl

/-! ### Prediction -/

/-- The predictive distribution of an observation with channel `obs`, when the state has
law `ν`. -/
def predictObs {O : Type*} (obs : α → O → K) (ν : α → K) : O → K :=
  fun o => ∑ y, ν y * obs y o

/-- **The posterior predictive distribution of a future observation is a probability
distribution.** -/
theorem isPMF_predictObs {O : Type*} [Fintype O] {obs : α → O → K} {ν : α → K} (hν : IsPMF ν)
    (hobs : ∀ y, IsPMF (obs y)) : IsPMF (predictObs obs ν) := by
  refine ⟨fun o => sum_nonneg fun y _ => mul_nonneg (hν.1 y) ((hobs y).1 o), ?_⟩
  simp only [predictObs]
  rw [sum_comm]
  simp only [← mul_sum, (hobs _).2, mul_one, hν.2]

/-- **Prediction is a step without observation.**  Appending a step with likelihood `1`
to the history and normalizing gives the one-step prediction from the filtering
distribution. -/
theorem normalize_fwd_predict [DecidableEq α] {T : Matrix α α K} (hT : T ∈ rowStochastic K α)
    (μ : α → K) (ss : List (Step K α)) :
    normalize (fwd μ (ss ++ [⟨T, fun _ => 1⟩])) = predict T (normalize (fwd μ ss)) := by
  have hmass : mass (fwd μ (ss ++ [⟨T, fun _ => 1⟩])) = mass (fwd μ ss) := by
    rw [fwd_append]
    simp only [mass, fwd, mul_one]
    rw [sum_comm]
    simp only [← mul_sum, sum_row_of_mem_rowStochastic hT, mul_one]
  funext y
  rw [normalize_apply, hmass, fwd_append]
  simp only [fwd, mul_one, predict, vecMul_apply', normalize_apply, sum_div]
  exact sum_congr rfl fun x _ => by ring

/-- **The posterior predictive distribution of the state `k` steps ahead is a
probability distribution.** -/
theorem isPMF_predict_pow [DecidableEq α] {T : Matrix α α K} (hT : T ∈ rowStochastic K α)
    {ν : α → K} (hν : IsPMF ν) (k : ℕ) : IsPMF (predict (T ^ k) ν) :=
  isPMF_predict (pow_mem hT k) hν

end SymbolEmergence
