/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.RunParts

/-!
# A function with a first-order description is continuous

Proof of `FirstOrderContSpec` (Spec/RunParts.lean). At a base point `x`, the convexity field of `FirstOrder Φ g L`
gives the lower bound of the increment `Φ y - Φ x` and the descent field the upper bound, both through the
Cauchy-Schwarz inequality for `⟪g x, y - x⟫`: `|Φ y - Φ x| ≤ ‖g x‖ ‖y - x‖ + |L| / 2 ‖y - x‖²`. The right-hand side
is a continuous function of `y` that vanishes at `x`, so `Φ` is continuous at `x` by squeezing the distance
`dist (Φ y) (Φ x)` against it.
-/

public section

open scoped RealInnerProductSpace
open Filter Topology

namespace BcoDim.Count

/-- At a base point `x`, the increment of a first-order function is bounded by `‖g x‖ ‖y - x‖ + |L| / 2 ‖y - x‖²`. -/
private lemma firstOrder_abs_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Φ : E → ℝ} {g : E → E} {L : ℝ} (h : FirstOrder Φ g L) (x y : E) :
    |Φ y - Φ x| ≤ ‖g x‖ * ‖y - x‖ + |L| / 2 * ‖y - x‖ ^ 2 := by
  have h1 := h.convex x y
  have h2 := h.descent x y
  have hc : |⟪g x, y - x⟫| ≤ ‖g x‖ * ‖y - x‖ := abs_real_inner_le_norm (g x) (y - x)
  have hn : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
  have hL : L / 2 * ‖y - x‖ ^ 2 ≤ |L| / 2 * ‖y - x‖ ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hn
    linarith [le_abs_self L]
  have hpos : 0 ≤ |L| / 2 * ‖y - x‖ ^ 2 := by positivity
  rw [abs_le]
  constructor
  · linarith [neg_abs_le ⟪g x, y - x⟫]
  · linarith [le_abs_self ⟪g x, y - x⟫]

/-- A function with a first-order description (`FirstOrder`) is continuous. -/
theorem firstOrder_continuous : FirstOrderContSpec := by
  intro E _ _ Φ g L h
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hcont : Continuous fun y : E => ‖g x‖ * dist y x + |L| / 2 * dist y x ^ 2 := by
    fun_prop
  have hlim : Tendsto (fun y : E => ‖g x‖ * dist y x + |L| / 2 * dist y x ^ 2) (𝓝 x) (𝓝 0) := by
    convert hcont.tendsto x using 2
    simp
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun y => dist_nonneg) (fun y => ?_) hlim
  show dist (Φ y) (Φ x) ≤ ‖g x‖ * dist y x + |L| / 2 * dist y x ^ 2
  rw [Real.dist_eq, dist_eq_norm]
  exact firstOrder_abs_sub_le h x y

end BcoDim.Count
