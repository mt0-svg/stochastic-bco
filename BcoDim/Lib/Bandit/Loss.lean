/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Play
public import BcoDim.Lib.Bandit.N3.Restrict

@[expose] public section

/-!
# Losses of the ball, the retraction, the excess, feeding a finite history

* `LossB`: a loss of `LossB D` takes values within `2` of each other on the ball, is bounded below there and
  continuous; its excess and its physical bill lie in `[0, 2]`; its physical oracle and bill are measurable.
* `retr` maps into the closed unit ball and is continuous.
* `feed_congr`, `Machine.measurable_feed`, `Machine.traj_congr_noise`, `Machine.playN_congr_noise`: the state after
  `t` reads depends measurably on the start and the observations, and only on the noise before `t`.
-/

open MeasureTheory ProbabilityTheory Metric

namespace BcoDim.Lib.Bandit

variable {D : ℕ}

/-! ### Losses of the ball, the retraction, the excess -/

lemma norm_retr_le (x : Euc D) : ‖retr x‖ ≤ 1 := by
  have hm : 0 < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [retr, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm.le), inv_mul_le_iff₀ hm, mul_one]
  exact le_max_right _ _

lemma retr_mem (x : Euc D) : retr x ∈ closedBall (0 : Euc D) 1 := mem_closedBall_zero_iff.2 (norm_retr_le x)

lemma continuous_retr : Continuous (retr : Euc D → Euc D) :=
  ((continuous_const.max continuous_norm).inv₀ fun _ => ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _))).smul
    continuous_id

section LossB

variable {f : Euc D → ℝ} (hf : f ∈ LossB D)
include hf

lemma LossB.le_add {x y : Euc D} (hx : x ∈ closedBall (0 : Euc D) 1) (hy : y ∈ closedBall (0 : Euc D) 1) :
    f x ≤ f y + 2 := by
  have h1 := hf.2.dist_le_mul x hx y hy
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at h1
  have h2 : dist x y ≤ 2 := by
    calc dist x y ≤ dist x 0 + dist y 0 := dist_triangle_right x y 0
      _ ≤ 1 + 1 := add_le_add hx hy
      _ = 2 := by norm_num
  have h3 := le_abs_self (f x - f y)
  linarith

lemma LossB.bddBelow : BddBelow (f '' closedBall (0 : Euc D) 1) :=
  ⟨f 0 - 2, by
    rintro _ ⟨x, hx, rfl⟩
    have := LossB.le_add hf (mem_closedBall_self zero_le_one) hx
    linarith⟩

lemma LossB.minB_le {x : Euc D} (hx : x ∈ closedBall (0 : Euc D) 1) : minB f ≤ f x :=
  csInf_le (LossB.bddBelow hf) ⟨x, hx, rfl⟩

lemma LossB.le_minB_add {x : Euc D} (hx : x ∈ closedBall (0 : Euc D) 1) : f x ≤ minB f + 2 := by
  have : f x - 2 ≤ minB f :=
    le_csInf ⟨f x, x, hx, rfl⟩ (by
      rintro _ ⟨y, hy, rfl⟩
      have := LossB.le_add hf hx hy
      linarith)
  linarith

lemma LossB.excess_nonneg (x : Euc D) : 0 ≤ excess f x := sub_nonneg.2 (LossB.minB_le hf (retr_mem x))

lemma LossB.excess_le_two (x : Euc D) : excess f x ≤ 2 := by
  have := LossB.le_minB_add hf (retr_mem x)
  unfold excess
  linarith

lemma LossB.physBill_le_two (x : Euc D) : physBill f x ≤ 2 := by
  unfold physBill
  rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal (LossB.excess_le_two hf x)

lemma LossB.continuous_physOracle : Continuous (physOracle f) :=
  hf.2.continuousOn.comp_continuous continuous_retr retr_mem

lemma LossB.measurable_physOracle : Measurable (physOracle f) := (LossB.continuous_physOracle hf).measurable

lemma LossB.measurable_physBill : Measurable (physBill f) :=
  ENNReal.measurable_ofReal.comp ((LossB.measurable_physOracle hf).sub_const _)

end LossB

/-! ### Feeding a finite history -/

lemma feed_congr {S : Type} {step : S → ℝ → S} {halt : Set S} {s : S} {y y' : ℕ → ℝ} :
    ∀ t, (∀ u < t, y u = y' u) → feed step halt s y t = feed step halt s y' t
  | 0, _ => rfl
  | t + 1, h => by
    have ih : feed step halt s y t = feed step halt s y' t := feed_congr t fun u hu => h u (by omega)
    by_cases hm : feed step halt s y t ∈ halt
    · rw [feed_succ_of_mem hm, feed_succ_of_mem (ih ▸ hm), ih]
    · rw [feed_succ_of_not_mem hm, feed_succ_of_not_mem (ih ▸ hm), ih, h t (by omega)]

namespace Machine

variable {X ι α : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α]

lemma measurable_feed (M : Machine X ι α) :
    ∀ t, Measurable fun p : M.S × (ℕ → ℝ) => feed M.step M.halt p.1 p.2 t
  | 0 => measurable_fst
  | t + 1 => by
    classical
    have ih := measurable_feed M t
    have h2 : Measurable fun p : M.S × (ℕ → ℝ) => M.step (feed M.step M.halt p.1 p.2 t) (p.2 t) :=
      M.measurable_step.comp (ih.prodMk ((measurable_pi_apply t).comp measurable_snd))
    have h3 : Measurable fun p : M.S × (ℕ → ℝ) => if feed M.step M.halt p.1 p.2 t ∈ M.halt then
        feed M.step M.halt p.1 p.2 t else M.step (feed M.step M.halt p.1 p.2 t) (p.2 t) :=
      Measurable.ite (M.measurableSet_halt.preimage ih) ih h2
    have heq : (fun p : M.S × (ℕ → ℝ) => feed M.step M.halt p.1 p.2 (t + 1)) = fun p =>
        if feed M.step M.halt p.1 p.2 t ∈ M.halt then feed M.step M.halt p.1 p.2 t
        else M.step (feed M.step M.halt p.1 p.2 t) (p.2 t) := by
      funext p
      by_cases h : feed M.step M.halt p.1 p.2 t ∈ M.halt
      · simp only [h, ↓reduceIte, feed_succ_of_mem h]
      · simp only [h, ↓reduceIte, feed_succ_of_not_mem h]
    rw [heq]; exact h3

variable {ℓ : X → ℝ} {b : X → ENNReal}

/-- The trajectory up to `t` reads the noise before `t` only. -/
lemma traj_congr_noise (M : Machine X ι α) (s : M.S) {z z' : ℕ → ℝ} :
    ∀ t, (∀ u < t, z u = z' u) → M.traj ℓ s z t = M.traj ℓ s z' t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := traj_congr_noise M s t fun u hu => h u (by omega)
    by_cases hm : M.traj ℓ s z t ∈ M.halt
    · rw [traj_succ_of_mem hm, traj_succ_of_mem (ih ▸ hm), ih]
    · rw [traj_succ_of_not_mem hm, traj_succ_of_not_mem (ih ▸ hm), ih, h t (by omega)]

lemma playN_congr_noise (M : Machine X ι X) (s : M.S) {z z' : ℕ → ℝ} {k : ℕ} (h : ∀ u < k, z u = z' u) :
    M.playN ℓ b k s z = M.playN ℓ b k s z' :=
  Finset.sum_congr rfl fun t ht =>
    by rw [traj_congr_noise M s t fun u hu => h u (by have := Finset.mem_range.1 ht; omega)]

end Machine

end BcoDim.Lib.Bandit
