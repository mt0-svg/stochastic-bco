/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.Spec
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The lead inequality for a subgradient selection and a random cloud

Let `ξ` be a subgradient selection of a convex function `F` (`F z ≥ F x + ⟪ξ x, z - x⟫` for all
`x, z`) and `W` a random vector. At each sample the subgradient inequality at `y + rW`, applied at
`u` and at `o + 2rW` and added, gives
`⟪ξ (y + rW), u - o⟫ - 2⟪ξ (y + rW), y - o⟫ ≤ F u + F (o + 2rW) - 2 F (y + rW)`, since
`u + (o + 2rW) - 2(y + rW) = (u - o) - 2(y - o)`. Integrating gives the lead inequality with
`g = E ξ (y + rW)`.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The lead inequality: for a subgradient selection `ξ` of `F` and an integrable cloud `W`,
`⟪g, u - o⟫ ≤ 2⟪g, y - o⟫ + F u + E F(o + 2rW) - 2 E F(y + rW)` with `g = E ξ(y + rW)`. -/
theorem inner_integral_le_lead : Lead2Spec := by
  intro Ω _ μ _ E _ _ _ F ξ W r y o u hsub hξ hF1 hF2
  set v : E := (u - o) - (2 : ℝ) • (y - o) with hv
  -- the pointwise inequality
  have hpt : ∀ ω, ⟪ξ (y + r • W ω), v⟫ ≤
      F u + F (o + (2 * r) • W ω) - 2 * F (y + r • W ω) := by
    intro ω
    have h1 := hsub (y + r • W ω) u
    have h2 := hsub (y + r • W ω) (o + (2 * r) • W ω)
    have hsum : (u - (y + r • W ω)) + (o + (2 * r) • W ω - (y + r • W ω)) = v := by
      rw [hv, mul_smul, two_smul, two_smul]; abel
    have := add_le_add h1 h2
    rw [add_add_add_comm, ← inner_add_right, hsum] at this
    linarith
  -- integrate
  have hint : Integrable (fun ω => ⟪ξ (y + r • W ω), v⟫) μ := hξ.inner_const v
  have hA : Integrable (fun ω => F u + F (o + (2 * r) • W ω)) μ := (integrable_const _).add hF2
  have hB : Integrable (fun ω => 2 * F (y + r • W ω)) μ := hF1.const_mul 2
  have hR : Integrable (fun ω => F u + F (o + (2 * r) • W ω) - 2 * F (y + r • W ω)) μ :=
    hA.sub hB
  have hmono := integral_mono hint hR hpt
  rw [integral_sub hA hB, integral_add (integrable_const _) hF2, integral_const_mul,
    integral_const] at hmono
  have hinner : ∫ ω, ⟪ξ (y + r • W ω), v⟫ ∂μ = ⟪∫ ω, ξ (y + r • W ω) ∂μ, v⟫ := by
    simp_rw [real_inner_comm v]
    exact integral_inner hξ v
  rw [hinner] at hmono
  have hsplit : ⟪∫ ω, ξ (y + r • W ω) ∂μ, v⟫ =
      ⟪∫ ω, ξ (y + r • W ω) ∂μ, u - o⟫ - 2 * ⟪∫ ω, ξ (y + r • W ω) ∂μ, y - o⟫ := by
    rw [hv, inner_sub_right, real_inner_smul_right]
  simp only [probReal_univ, one_smul] at hmono
  linarith

end BcoDim.Lib
