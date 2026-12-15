/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.SpecClipErr
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# The error of the radial clip

For `c > 0`, `clipBall c b = (min 1 (c/‖b‖)) • b` has norm `min ‖b‖ c`, and moves `b` by
`(‖b‖ - c)₊ ≤ ‖b‖²/(4c)`, since `4c (‖b‖ - c) ≤ ‖b‖²` is `(‖b‖ - 2c)² ≥ 0`. The clip is a
measurable map: a measurable scalar function of `x` times the identity.
-/

public section

open MeasureTheory

namespace BcoDim.Lib

private lemma norm_clipBall_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 0 < c) (b : E) : ‖clipBall c b‖ = min ‖b‖ c := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [clipBall, hc.le]
  have hn : 0 < ‖b‖ := norm_pos_iff.2 hb
  rw [clipBall, norm_smul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hc.le hn.le))]
  rcases le_total ‖b‖ c with h | h
  · have h1 : 1 ≤ c / ‖b‖ := (one_le_div₀ hn).2 h
    rw [min_eq_left h1, one_mul, min_eq_left h]
  · have h1 : c / ‖b‖ ≤ 1 := (div_le_one hn).2 h
    rw [min_eq_right h1, min_eq_right h, div_mul_cancel₀ c hn.ne']

private lemma clipBall_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 0 < c) (b : E) : ‖clipBall c b - b‖ ≤ ‖b‖ ^ 2 / (4 * c) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [clipBall]
  have hn : 0 < ‖b‖ := norm_pos_iff.2 hb
  rcases le_total ‖b‖ c with h | h
  · have h1 : 1 ≤ c / ‖b‖ := (one_le_div₀ hn).2 h
    have h2 : clipBall c b = b := by rw [clipBall, min_eq_left h1, one_smul]
    rw [h2, sub_self, norm_zero]
    positivity
  · have hs : c / ‖b‖ ≤ 1 := (div_le_one hn).2 h
    have h2 : clipBall c b - b = (c / ‖b‖ - 1) • b := by
      rw [clipBall, min_eq_right hs, sub_smul, one_smul]
    have h3 : ‖clipBall c b - b‖ = (1 - c / ‖b‖) * ‖b‖ := by
      rw [h2, norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
    have h4 : (1 - c / ‖b‖) * ‖b‖ = ‖b‖ - c := by
      rw [sub_mul, one_mul, div_mul_cancel₀ c hn.ne']
    rw [h3, h4, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖b‖ - 2 * c)]

private lemma measurable_clipBall_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (c : ℝ) :
    Measurable (fun x : E => min 1 (c / ‖x‖)) := by
  fun_prop

/-- The clip at a positive radius does not increase the norm, lands in the ball, and moves a point by at most
`‖b‖²/(4c)`. -/
theorem norm_clipBall_le_and_sub_le : ClipBallErrSpec := by
  intro E _ _ c b hc
  refine ⟨?_, ?_, clipBall_sub_le hc b⟩
  · rw [norm_clipBall_eq hc b]
    exact min_le_left _ _
  · rw [norm_clipBall_eq hc b]
    exact min_le_right _ _

/-- The clip is measurable. -/
theorem measurable_clipBall : MeasurableClipBallSpec := by
  intro E _ _ _ _ _ c
  unfold clipBall
  exact (measurable_clipBall_scalar c).smul measurable_id

end BcoDim.Lib
