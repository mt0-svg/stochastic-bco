/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.SpecSubgrad
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Lemma

/-!
# A function with a subgradient at every point is convex and continuous

If `ψ y + ⟪G y, z - y⟫ ≤ ψ z` for all `y, z`, the function `ψ` is convex: at the point `z₀ = a x + b y` the two
subgradient inequalities at `x` and at `y`, weighted by `a` and `b`, add to Jensen's inequality, the inner products
cancelling since `a (x - z₀) + b (y - z₀) = 0`. On a finite-dimensional space a convex function is continuous on
the interior of its domain, here the whole space.
-/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

private lemma subgrad_jensen_step {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ψ : E → ℝ)
    (G : E → E) (h : ∀ y z, ψ y + ⟪G y, z - y⟫ ≤ ψ z) (x y : E) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : ψ (a • x + b • y) ≤ a * ψ x + b * ψ y := by
  have hb' : b = 1 - a := by linarith
  have hsum : a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) = 0 := by
    rw [hb']
    module
  have hinner : a * ⟪G (a • x + b • y), x - (a • x + b • y)⟫
      + b * ⟪G (a • x + b • y), y - (a • x + b • y)⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hsum, inner_zero_right]
  have h1 := h (a • x + b • y) x
  have h2 := h (a • x + b • y) y
  have e1 := mul_le_mul_of_nonneg_left h1 ha
  have e2 := mul_le_mul_of_nonneg_left h2 hb
  have e3 : a * (ψ (a • x + b • y) + ⟪G (a • x + b • y), x - (a • x + b • y)⟫)
      + b * (ψ (a • x + b • y) + ⟪G (a • x + b • y), y - (a • x + b • y)⟫) = ψ (a • x + b • y) := by
    linear_combination (ψ (a • x + b • y)) * hab + hinner
  linarith

/-- A function with a subgradient at every point is convex. -/
theorem convexOn_of_subgradient : ConvexOnOfSubgradientSpec := by
  intro E _ _ ψ G h
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  exact subgrad_jensen_step ψ G h x y a b ha hb hab

/-- On a finite-dimensional space, a function with a subgradient at every point is continuous. -/
theorem continuous_of_subgradient : ContinuousOfSubgradientSpec := by
  intro E _ _ _ ψ G h
  have hc : ConvexOn ℝ Set.univ ψ := convexOn_of_subgradient E ψ G h
  have hi := hc.continuousOn_interior
  rw [interior_univ] at hi
  exact continuousOn_univ.1 hi

end BcoDim.Lib
