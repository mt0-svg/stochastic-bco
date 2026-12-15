/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.SpecOracle
public import BcoDim.Stage.BatchUla.Moments
public import BcoDim.Count.Smooth

/-!
# The oracle's mean is the gradient of a convex function

`oracleAnti_grad : OracleAntiGradSpec`. With `M = F_s = smoothed φ s`, convex (`convexOn_smoothed`) and of
gradient `steinGrad φ s` (`hasGradientAt_smoothed`), the first-order inequality (`convex_ineq`) at `q₀ + A y`
in the direction `A (z - y)`, the adjoint relation `⟪T u, v⟫ = ⟪u, A v⟫`, and the factor `2 s c ≥ 0`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Solve

open BcoDim.Count BcoDim.Stage

/-- The mean of the antithetic oracle is the gradient of the convex `z ↦ 2 s c F_s(q₀ + A z)`. -/
theorem oracleAnti_grad : OracleAntiGradSpec := by
  intro E F _ _ _ _ _ _ _ φ q₀ A T s c Λ hs hc hΛ hlip hconv hadj y z
  have hC : ConvexOn ℝ Set.univ (smoothed φ s) := convexOn_smoothed hΛ hlip hconv s
  have hG : ∀ x, HasGradientAt (smoothed φ s) (steinGrad φ s x) x :=
    fun x => hasGradientAt_smoothed hΛ hlip hs x
  have h1 := convex_ineq (g := steinGrad φ s) hC hG (q₀ + A y) (q₀ + A z)
  have hA : q₀ + A z - (q₀ + A y) = A (z - y) := by
    rw [add_sub_add_left_eq_sub, map_sub]
  have hI : ⟪steinGrad φ s (q₀ + A y), A (z - y)⟫
      = ⟪T (steinGrad φ s (q₀ + A y)), z - y⟫ :=
    (hadj _ (z - y)).symm
  rw [hA, hI] at h1
  have hk : 0 ≤ 2 * s * c := mul_nonneg (mul_nonneg (by norm_num) hs.le) hc
  have h2 := mul_le_mul_of_nonneg_left h1 hk
  rw [real_inner_smul_left]
  nlinarith [h2]

end BcoDim.Solve
