/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.Spec
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The radial clip lands in the ball and does not move points away from it

`clipBall ρ x` is `x` when `‖x‖ ≤ ρ`, and the point of norm `ρ` on the ray of `x` otherwise. The
clip lands in the closed ball of radius `ρ`, and for every `Y` of that ball it is no farther from
`Y` than `x` is: the radial clip is the metric projection onto the ball.
-/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

private lemma clipBall_eq_self_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} {x : E} (h : ‖x‖ ≤ ρ) : clipBall ρ x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [clipBall]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 : 1 ≤ ρ / ‖x‖ := (one_le_div₀ hpos).2 h
    rw [clipBall, min_eq_left h1, one_smul]

private lemma norm_clipBall_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} {x : E} (h0 : 0 ≤ ρ) (h : ρ < ‖x‖) : ‖clipBall ρ x‖ = ρ := by
  have hpos : 0 < ‖x‖ := lt_of_le_of_lt h0 h
  have hc1 : ρ / ‖x‖ ≤ 1 := (div_le_one₀ hpos).2 h.le
  rw [clipBall, min_eq_right hc1, norm_smul, Real.norm_of_nonneg (div_nonneg h0 hpos.le),
    div_mul_cancel₀ ρ hpos.ne']

private lemma norm_clipBall_sub_le_of_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} {x Y : E} (h0 : 0 ≤ ρ) (h : ρ < ‖x‖) (hY : ‖Y‖ ≤ ρ) :
    ‖clipBall ρ x - Y‖ ≤ ‖x - Y‖ := by
  have hpos : 0 < ‖x‖ := lt_of_le_of_lt h0 h
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ρ / ‖x‖ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ div_nonneg h0 hpos.le
  have hc1 : c ≤ 1 := hc ▸ (div_le_one₀ hpos).2 h.le
  have hρ : ρ = c * ‖x‖ := by rw [hc, div_mul_cancel₀ ρ hpos.ne']
  have hcl : clipBall ρ x = c • x := by rw [clipBall, ← hc, min_eq_right hc1]
  rw [hcl]
  have hI : ⟪x, Y⟫ ≤ ‖x‖ * ρ :=
    le_trans (real_inner_le_norm x Y) (mul_le_mul_of_nonneg_left hY (norm_nonneg x))
  have hXρ : ‖x‖ * ρ = c * ‖x‖ ^ 2 := by rw [hρ]; ring
  have e1 : ‖c • x - Y‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 - 2 * c * ⟪x, Y⟫ + ‖Y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hc0, real_inner_smul_left]
    ring
  have e2 : ‖x - Y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, Y⟫ + ‖Y‖ ^ 2 := norm_sub_sq_real x Y
  have h1c : 0 ≤ 1 - c := by linarith
  have hK : 0 ≤ (1 + c) * ‖x‖ ^ 2 - 2 * ⟪x, Y⟫ := by
    nlinarith [mul_nonneg h1c (sq_nonneg ‖x‖)]
  have hsq : ‖c • x - Y‖ ^ 2 ≤ ‖x - Y‖ ^ 2 := by
    rw [e1, e2]
    nlinarith [mul_nonneg h1c hK]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- The radial clip lands in the closed ball of radius `ρ`, and for a point `Y` of that ball it
does not move `x` away from `Y`. -/
theorem norm_clipBall_le_and_norm_sub_le : ClipBallSpec := by
  intro E _ _ ρ x Y hρ hY
  rcases le_or_gt ‖x‖ ρ with h | h
  · rw [clipBall_eq_self_of_norm_le h]
    exact ⟨h, le_rfl⟩
  · exact ⟨(norm_clipBall_of_lt hρ h).le, norm_clipBall_sub_le_of_lt hρ h hY⟩

end BcoDim.Lib
