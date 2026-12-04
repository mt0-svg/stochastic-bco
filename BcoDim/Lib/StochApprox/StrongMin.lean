/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecDescentStep
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Lemma

/-!
# Growth away from the minimiser: proof

Proves `StrongMinSpec` of `BcoDim.Lib.StochApprox.SpecDescentStep`: a strongly convex, smooth function whose
minimiser is `y` grows at least like `μ/2 ‖z - y‖²` away from `y`. The field vanishes at `y` by the smoothness
bound at `y` along the step `y - t • G y` with `t = 1/(|β_Φ| + 1)`, and the strong convexity bound at `y` then
reads `Φ y + μ/2 ‖z - y‖² ≤ Φ z`.
-/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- At a minimiser `y` of a function with the upper quadratic bound, the field vanishes: the smoothness bound along
the step `y - t • G y` gives `t ‖G y‖² (2 - β_Φ t) ≤ 0`, and `2 - β_Φ t > 0` for `t = 1/(|β_Φ| + 1)`. -/
private lemma field_zero_at_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : E → ℝ)
    (G : E → E) (βΦ : ℝ) (y : E)
    (hsmooth : ∀ u z, Φ z ≤ Φ u + ⟪G u, z - u⟫ + βΦ / 2 * ‖z - u‖ ^ 2)
    (hmin : ∀ z, Φ y ≤ Φ z) : G y = 0 := by
  have hpos : 0 < |βΦ| + 1 := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (|βΦ| + 1) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have htt : t * (|βΦ| + 1) = 1 := by rw [ht]; exact one_div_mul_cancel hpos.ne'
  have hbt : |βΦ| * t = 1 - t := by linear_combination htt
  have hle : βΦ * t ≤ |βΦ| * t := mul_le_mul_of_nonneg_right (le_abs_self βΦ) ht0.le
  have hkey : 0 < t * (2 - βΦ * t) / 2 := by
    apply div_pos (mul_pos ht0 _) two_pos
    linarith
  have h2 := hsmooth y (y - t • G y)
  have h3 := hmin (y - t • G y)
  have hinner : ⟪G y, y - t • G y - y⟫ = -(t * ‖G y‖ ^ 2) := by
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖y - t • G y - y‖ ^ 2 = t ^ 2 * ‖G y‖ ^ 2 := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
  rw [hinner, hnorm] at h2
  have hprod : t * (2 - βΦ * t) / 2 * ‖G y‖ ^ 2 ≤ 0 := by linarith
  have hN : ‖G y‖ ^ 2 ≤ 0 := by
    by_contra hc
    have := mul_pos hkey (not_le.mp hc)
    linarith
  have h0 : ‖G y‖ ^ 2 = 0 := le_antisymm hN (sq_nonneg _)
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0)

/-- The growth of a strongly convex smooth function away from a minimiser: `μ/2 ‖z - y‖² ≤ Φ z - Φ y`. -/
theorem strong_min_growth : StrongMinSpec := by
  intro E _ _ Φ G μ βΦ y hstrong hsmooth hmin z
  have hv : G y = 0 := field_zero_at_min Φ G βΦ y hsmooth hmin
  have h1 := hstrong y z
  rw [hv, inner_zero_left] at h1
  linarith

end BcoDim.Lib
