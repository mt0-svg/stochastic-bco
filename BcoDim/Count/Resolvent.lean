/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Frame
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Lemma

/-! # Lemma R: the reflected resolvent is nonexpansive

For `y₁` the proximal point at `θ + q` and `y₂` the proximal point at `q` of a function on a subspace,
`‖θ - 2 y₁‖ ≤ ‖θ‖ + 2‖y₂‖` (`ReflectProxSpec`). Firm nonexpansiveness gives `‖y₁ - y₂‖² ≤ ⟪θ, y₁ - y₂⟫`,
which makes the map sending `θ` to `θ - 2(y₁ - y₂)` nonexpansive. -/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Count

/-- The inner product identity behind firm nonexpansiveness, with `u = y₁ - y₂` and `w = q - y₂`. -/
private lemma reflect_inner_identity {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ u w : E) :
    ⟪(θ - u) + w, -u⟫ + ⟪w, u⟫ = ‖u‖ ^ 2 - ⟪θ, u⟫ := by
  rw [inner_neg_right, inner_add_left, inner_sub_left, ← real_inner_self_eq_norm_sq]
  ring

/-- Step one of Lemma R: `‖y₁ - y₂‖² ≤ ⟪θ, y₁ - y₂⟫`, from the two subgradient inequalities added. -/
private lemma reflect_firm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) (Ψ : E → ℝ) (θ q y₁ y₂ : E) (hy₂ : y₂ ∈ V) (hy₁ : y₁ ∈ V)
    (hp₁ : ∀ y ∈ V, Ψ y₁ + ⟪θ + q - y₁, y - y₁⟫ ≤ Ψ y)
    (hp₂ : ∀ y ∈ V, Ψ y₂ + ⟪q - y₂, y - y₂⟫ ≤ Ψ y) :
    ‖y₁ - y₂‖ ^ 2 ≤ ⟪θ, y₁ - y₂⟫ := by
  have e1 := hp₁ y₂ hy₂
  have e2 := hp₂ y₁ hy₁
  have hA : θ + q - y₁ = (θ - (y₁ - y₂)) + (q - y₂) := by abel
  have hB : y₂ - y₁ = -(y₁ - y₂) := by abel
  rw [hA, hB] at e1
  have key := reflect_inner_identity θ (y₁ - y₂) (q - y₂)
  linarith

/-- Step two of Lemma R: `‖y₁ - y₂‖² ≤ ⟪θ, y₁ - y₂⟫` gives `‖θ - 2 (y₁ - y₂)‖ ≤ ‖θ‖`. -/
private lemma reflect_reflect_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ u : E) (h : ‖u‖ ^ 2 ≤ ⟪θ, u⟫) :
    ‖θ - (2 : ℝ) • u‖ ≤ ‖θ‖ := by
  have hn2 : ‖(2 : ℝ)‖ = 2 := by norm_num
  have hsq : ‖θ - (2 : ℝ) • u‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hn2]
    nlinarith [h]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Lemma R: `y₁` is the proximal point at `θ + q` and `y₂` the proximal point at `q` of `Ψ` on the subspace
`V`; then `‖θ - 2 y₁‖ ≤ ‖θ‖ + 2‖y₂‖`. -/
theorem norm_sub_two_smul_prox_le : ReflectProxSpec := by
  intro E _ _ V Ψ θ q y₁ y₂ hy₁ hy₂ hp₁ hp₂
  have hf := reflect_firm V Ψ θ q y₁ y₂ hy₂ hy₁ hp₁ hp₂
  have hR := reflect_reflect_le θ (y₁ - y₂) hf
  have hsplit : θ - (2 : ℝ) • y₁ = (θ - (2 : ℝ) • (y₁ - y₂)) - (2 : ℝ) • y₂ := by
    rw [smul_sub]
    abel
  have hs : ‖(2 : ℝ) • y₂‖ = 2 * ‖y₂‖ := by
    rw [norm_smul]
    norm_num
  calc ‖θ - (2 : ℝ) • y₁‖ = ‖(θ - (2 : ℝ) • (y₁ - y₂)) - (2 : ℝ) • y₂‖ := by rw [hsplit]
    _ ≤ ‖θ - (2 : ℝ) • (y₁ - y₂)‖ + ‖(2 : ℝ) • y₂‖ := norm_sub_le _ _
    _ ≤ ‖θ‖ + 2 * ‖y₂‖ := by rw [hs]; linarith

end BcoDim.Count
