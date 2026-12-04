/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.Spec

/-!
# The dilation of a sublevel set about one of its points

A convex sublevel set `{M ≤ M o + b₀}` is star-shaped about `o`, so the point
`o + (x - o)/t` lies in it when `t ≥ (M x - M o)/b₀` and `t ≥ 1`. Hence a linear form bounded
by `N` on that set cut at radius `R` about `o` is bounded by
`N max (1, (M x - M o)/b₀, |x - o|/R)` at every `x`.
-/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The dilation of a sublevel set about one of its points. -/
theorem abs_inner_le_mul_max_of_convexOn : SublevelDilationSpec := by
  intro E _ _ M o p b₀ R N hM hb₀ hR hN x
  set t := max (max 1 ((M x - M o) / b₀)) (‖x - o‖ / R) with ht_def
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht1
  have hlev : (M x - M o) / b₀ ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  have hrad : ‖x - o‖ / R ≤ t := le_max_right _ _
  -- the dilated point `x' = o + t⁻¹ (x - o)`
  set x' : E := o + t⁻¹ • (x - o) with hx'
  have hx'o : x' - o = t⁻¹ • (x - o) := by rw [hx']; abel
  have hmem : M x' ≤ M o + b₀ := by
    have ha : (0 : ℝ) ≤ 1 - t⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ ht1)
    have hconv := hM.2 (Set.mem_univ o) (Set.mem_univ x) ha (inv_nonneg.2 htpos.le)
      (by ring)
    have hpt : (1 - t⁻¹) • o + t⁻¹ • x = x' := by
      rw [hx', smul_sub, sub_smul, one_smul]; abel
    rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
    have h1 : (M x - M o) ≤ t * b₀ := by
      rw [div_le_iff₀ hb₀] at hlev; linarith
    have h2 : t⁻¹ * (M x - M o) ≤ b₀ := by
      rw [inv_mul_le_iff₀ htpos]; linarith
    nlinarith
  have hball : ‖x' - o‖ ≤ R := by
    rw [hx'o, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htpos), inv_mul_le_iff₀ htpos]
    rw [div_le_iff₀ hR] at hrad; linarith
  have hb := hN x' hmem hball
  rw [hx'o, inner_smul_right, abs_mul, abs_of_pos (inv_pos.2 htpos)] at hb
  have : |⟪p, x - o⟫| ≤ t * N := by
    rw [inv_mul_le_iff₀ htpos] at hb; exact hb
  linarith [mul_comm t N]

end BcoDim.Lib
