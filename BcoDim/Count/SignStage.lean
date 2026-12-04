/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Frame
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Lemma

/-! # Lemma 7.10 of the paper: the sign term of the solve's output against the exact one

For the output `T = Y + sb + sc` and `‖θ - 2Y‖ ≤ Γ`, the inner product `⟪θ - T, T⟫` splits into the
exact part `⟪θ - Y, Y⟫`, the cross term `⟪θ - 2Y - 2sb, sc⟫` and the squared weights, and the
remaining cross term `⟪θ - 2Y, sb⟫` is bounded below by `-Γ‖sb‖` (`SignStageSpec`).
-/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Count

/-- The exact expansion of `⟪θ - T, T⟫` with `T = Y + sb + sc`. -/
private lemma signStage_identity {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ Y sb sc : E) :
    ⟪θ - (Y + sb + sc), Y + sb + sc⟫ =
      ⟪θ - Y, Y⟫ + ⟪θ - (2 : ℝ) • Y, sb⟫ - ‖sb‖ ^ 2 +
        ⟪θ - (2 : ℝ) • Y - (2 : ℝ) • sb, sc⟫ - ‖sc‖ ^ 2 := by
  have hYb : ⟪sb, Y⟫ = ⟪Y, sb⟫ := real_inner_comm _ _
  have hYc : ⟪sc, Y⟫ = ⟪Y, sc⟫ := real_inner_comm _ _
  have hbc : ⟪sc, sb⟫ = ⟪sb, sc⟫ := real_inner_comm _ _
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left]
  linarith

/-- The cross term `⟪θ - 2Y, sb⟫` is at least `-Γ‖sb‖` when `‖θ - 2Y‖ ≤ Γ`. -/
private lemma signStage_cross_ge {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ Y sb : E) (Γ : ℝ) (hΓ : ‖θ - (2 : ℝ) • Y‖ ≤ Γ) :
    -(Γ * ‖sb‖) ≤ ⟪θ - (2 : ℝ) • Y, sb⟫ := by
  have h1 := real_inner_le_norm (-(θ - (2 : ℝ) • Y)) sb
  rw [inner_neg_left, norm_neg] at h1
  have h2 : ‖θ - (2 : ℝ) • Y‖ * ‖sb‖ ≤ Γ * ‖sb‖ :=
    mul_le_mul_of_nonneg_right hΓ (norm_nonneg _)
  linarith

/-- The norm `‖θ - 2Y - 2sb‖` is at most `Γ + 2‖sb‖`. -/
private lemma signStage_norm_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ Y sb : E) (Γ : ℝ) (hΓ : ‖θ - (2 : ℝ) • Y‖ ≤ Γ) :
    ‖θ - (2 : ℝ) • Y - (2 : ℝ) • sb‖ ≤ Γ + 2 * ‖sb‖ := by
  have h1 := norm_sub_le (θ - (2 : ℝ) • Y) ((2 : ℝ) • sb)
  have h2 : ‖(2 : ℝ) • sb‖ = 2 * ‖sb‖ := by
    rw [norm_smul]
    norm_num
  linarith

/-- Lemma 7.10 of the paper with `ω = 0`. -/
theorem inner_sub_ge_of_split : SignStageSpec := by
  intro E _ _ θ Y sb sc Γ hΓ
  have hid := signStage_identity θ Y sb sc
  have hcs := signStage_cross_ge θ Y sb Γ hΓ
  have hN := signStage_norm_le θ Y sb Γ hΓ
  exact ⟨by linarith, hN⟩

end BcoDim.Count
