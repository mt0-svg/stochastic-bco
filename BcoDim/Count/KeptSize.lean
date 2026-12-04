/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Sign
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.Style

/-!
# The range of the weighted partial minimum and Lemma H.4 of the paper

For `ψ ≥ m` and `ε ≥ 0`, the weighted partial minimum `BcoDim.Lib.partialMin S ψ ε w₀` is at least `m`
everywhere, and at `0` it is at most `ψ 0 + (ε/2)‖w₀‖²` (`PeelRangeSpec`). For two proximal points
`x` at `a` and `x₀` at `0` of a function on a subspace, whose value at `0` exceeds its values by at most
`m`, the distance `‖x - x₀‖` is at most `‖a‖`, `‖x₀‖` at most `√m` and `‖x‖` at most `‖a‖ + √m`
(`KeptSizeSpec`).
-/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Count

/-- The family `w ↦ ψ (y + w) + (ε/2)‖w - w₀‖²` over `S` is bounded below by `m`. -/
private lemma peelRange_bddBelow {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (ψ : E → ℝ) (ε m : ℝ) (w₀ y : E) (hε : 0 ≤ ε) (hψ : ∀ z, m ≤ ψ z) :
    BddBelow (Set.range fun w : S => ψ (y + (w : E)) + ε / 2 * ‖(w : E) - w₀‖ ^ 2) := by
  refine ⟨m, ?_⟩
  rintro _ ⟨w, rfl⟩
  have h1 := hψ (y + (w : E))
  have h2 : 0 ≤ ε / 2 * ‖(w : E) - w₀‖ ^ 2 :=
    mul_nonneg (div_nonneg hε (by norm_num)) (sq_nonneg _)
  show m ≤ ψ (y + (w : E)) + ε / 2 * ‖(w : E) - w₀‖ ^ 2
  linarith

/-- The weighted partial minimum at `0` is at most its value at `w = 0`, which is `ψ 0 + (ε/2)‖w₀‖²`. -/
private lemma peelRange_le_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (ψ : E → ℝ) (ε m : ℝ) (w₀ : E) (hε : 0 ≤ ε) (hψ : ∀ z, m ≤ ψ z) :
    BcoDim.Lib.partialMin S ψ ε w₀ 0 ≤ ψ 0 + ε / 2 * ‖w₀‖ ^ 2 := by
  unfold BcoDim.Lib.partialMin
  refine le_trans (ciInf_le (peelRange_bddBelow S ψ ε m w₀ 0 hε hψ) (0 : S)) ?_
  simp

/-- The weighted partial minimum is at least `m` at every point. -/
private lemma peelRange_lower {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (ψ : E → ℝ) (ε m : ℝ) (w₀ y : E) (hε : 0 ≤ ε) (hψ : ∀ z, m ≤ ψ z) :
    m ≤ BcoDim.Lib.partialMin S ψ ε w₀ y := by
  unfold BcoDim.Lib.partialMin
  have : Nonempty S := ⟨0⟩
  refine le_ciInf fun w => ?_
  have h1 := hψ (y + (w : E))
  have h2 : 0 ≤ ε / 2 * ‖(w : E) - w₀‖ ^ 2 :=
    mul_nonneg (div_nonneg hε (by norm_num)) (sq_nonneg _)
  show m ≤ ψ (y + (w : E)) + ε / 2 * ‖(w : E) - w₀‖ ^ 2
  linarith

/-- The range of the weighted partial minimum of a function bounded below. -/
theorem partialMin_range : PeelRangeSpec := by
  intro E _ _ S ψ ε m w₀ hε hψ
  exact ⟨peelRange_le_zero S ψ ε m w₀ hε hψ, fun y => peelRange_lower S ψ ε m w₀ y hε hψ⟩

/-- The inner product identity behind Lemma H.4 of the paper, after `x₀ - x = -(x - x₀)`: both sides expand to
`‖x - x₀‖² - ⟪a, x - x₀⟫`. -/
private lemma keptSize_inner_identity {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a x x₀ : E) :
    ⟪a - x, x₀ - x⟫ + ⟪-x₀, x - x₀⟫ = ‖x - x₀‖ ^ 2 - ⟪a, x - x₀⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  have hu : x₀ - x = -(x - x₀) := (neg_sub _ _).symm
  rw [hu]
  simp only [inner_neg_right, inner_neg_left, inner_sub_left, inner_sub_right]
  ring

/-- Step one of Lemma H.4 of the paper: `‖x - x₀‖ ≤ ‖a‖`. -/
private lemma keptSize_dist_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) (Ψ : E → ℝ) (a x x₀ : E) (hx : x ∈ V) (hx₀ : x₀ ∈ V)
    (h1 : ∀ y ∈ V, Ψ x + ⟪a - x, y - x⟫ ≤ Ψ y)
    (h2 : ∀ y ∈ V, Ψ x₀ + ⟪-x₀, y - x₀⟫ ≤ Ψ y) :
    ‖x - x₀‖ ≤ ‖a‖ := by
  have e1 := h1 x₀ hx₀
  have e2 := h2 x hx
  have key := keptSize_inner_identity a x x₀
  have hsq : ‖x - x₀‖ ^ 2 ≤ ⟪a, x - x₀⟫ := by linarith
  have hcs : ⟪a, x - x₀⟫ ≤ ‖a‖ * ‖x - x₀‖ := real_inner_le_norm a (x - x₀)
  have ht := norm_nonneg (x - x₀)
  have ha := norm_nonneg a
  nlinarith

/-- Step two of Lemma H.4 of the paper: `‖x₀‖ ≤ √m`. -/
private lemma keptSize_sqrt_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) (Ψ : E → ℝ) (x₀ : E) (m : ℝ) (hx₀ : x₀ ∈ V)
    (h2 : ∀ y ∈ V, Ψ x₀ + ⟪-x₀, y - x₀⟫ ≤ Ψ y)
    (h3 : ∀ y ∈ V, Ψ 0 ≤ Ψ y + m) :
    ‖x₀‖ ≤ Real.sqrt m := by
  have e2 := h2 0 V.zero_mem
  have e3 := h3 x₀ hx₀
  have hz : ⟪-x₀, (0 : E) - x₀⟫ = ‖x₀‖ ^ 2 := by
    rw [zero_sub, inner_neg_right, inner_neg_left, neg_neg, real_inner_self_eq_norm_sq]
  rw [hz] at e2
  have hsq : ‖x₀‖ ^ 2 ≤ m := by linarith
  calc ‖x₀‖ = Real.sqrt (‖x₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt m := Real.sqrt_le_sqrt hsq

/-- Lemma H.4 of the paper: two proximal points `x` at `a` and `x₀` at `0` on a subspace satisfy
`‖x - x₀‖ ≤ ‖a‖`, `‖x₀‖ ≤ √m` and `‖x‖ ≤ ‖a‖ + √m`. -/
theorem norm_sub_le_of_prox_pair : KeptSizeSpec := by
  intro E _ _ V Ψ a x x₀ m hx hx₀ h1 h2 h3
  have hd := keptSize_dist_le V Ψ a x x₀ hx hx₀ h1 h2
  have h0 := keptSize_sqrt_le V Ψ x₀ m hx₀ h2 h3
  have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
    have := norm_add_le (x - x₀) x₀
    rwa [sub_add_cancel] at this
  exact ⟨hd, h0, by linarith⟩

end BcoDim.Count
