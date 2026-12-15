/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Saddle.Spec
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The projected step of the perspective solve: proofs

The three closed statements of `BcoDim.Lib.StochApprox.Saddle.Spec` are proved here, without probability.
`coneProj_z_ge` (`ConeProjZSpec`): a nearest point of the cone `perspCone K lam` to `y` has `z` at least `y.2`,
since raising its `z` to `y.2` stays in the cone (`K` is convex and holds `0`) and costs less.
`recip_step` (`RecipStepSpec`): the reciprocal step `1/z₊ - 1/z ≤ a/z² + a²/λ³`, in the cases `λ ≤ z - a` and
`z - a < λ`, proved in `BcoDim.Lib.SaddleAux`.
`cap_step` (`CapSpec`): the multiplier's projected step stays in `[0, 2]`.
-/

namespace BcoDim.Lib

namespace SaddleAux

/-- The reciprocal step when `λ ≤ z - a`: the new point `z₊` is at least `z - a ≥ λ`, and `1/(z - a) - 1/z`
splits as `a/z² + a²/(z²(z - a))`. -/
theorem recip_caseA (lam z zp a : ℝ) (hlam : 0 < lam) (hlz : lam ≤ z) (hza : z - a ≤ zp)
    (hA : lam ≤ z - a) : 1 / zp - 1 / z ≤ a / z ^ 2 + a ^ 2 / lam ^ 3 := by
  have hz : 0 < z := lt_of_lt_of_le hlam hlz
  have hza0 : 0 < z - a := lt_of_lt_of_le hlam hA
  have hza' : z - a ≠ 0 := hza0.ne'
  have hz' : z ≠ 0 := hz.ne'
  have h1 : 1 / zp ≤ 1 / (z - a) := one_div_le_one_div_of_le hza0 hza
  have h2 : 1 / (z - a) - 1 / z = a / z ^ 2 + a ^ 2 / (z ^ 2 * (z - a)) := by
    field_simp
    ring
  have hl2 : lam ^ 2 ≤ z ^ 2 := by nlinarith
  have h3 : a ^ 2 / (z ^ 2 * (z - a)) ≤ a ^ 2 / lam ^ 3 := by
    refine div_le_div_of_nonneg_left (sq_nonneg a) (pow_pos hlam 3) ?_
    have hm := mul_le_mul hl2 hA hlam.le (sq_nonneg z)
    nlinarith
  linarith

/-- The reciprocal step when `z - a < λ`: `1/zp ≤ 1/λ`, and with `c = z - λ ∈ [0, a]`,
`1/λ - 1/z = c/z² + c²/(λ z²)`. -/
theorem recip_caseB (lam z zp a : ℝ) (hlam : 0 < lam) (hlz : lam ≤ z) (hlzp : lam ≤ zp)
    (hB : z - a < lam) : 1 / zp - 1 / z ≤ a / z ^ 2 + a ^ 2 / lam ^ 3 := by
  have hz : 0 < z := lt_of_lt_of_le hlam hlz
  have hc0 : 0 ≤ z - lam := sub_nonneg.mpr hlz
  have hca : z - lam ≤ a := by linarith
  have hlam' : lam ≠ 0 := hlam.ne'
  have hz' : z ≠ 0 := hz.ne'
  have h1 : 1 / zp ≤ 1 / lam := one_div_le_one_div_of_le hlam hlzp
  have h2 : 1 / lam - 1 / z = (z - lam) / z ^ 2 + (z - lam) ^ 2 / (lam * z ^ 2) := by
    field_simp
    ring
  have h3 : (z - lam) / z ^ 2 ≤ a / z ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h4 : (z - lam) ^ 2 / (lam * z ^ 2) ≤ a ^ 2 / (lam * z ^ 2) :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hl2 : lam ^ 2 ≤ z ^ 2 := by nlinarith
  have h5 : a ^ 2 / (lam * z ^ 2) ≤ a ^ 2 / lam ^ 3 := by
    refine div_le_div_of_nonneg_left (sq_nonneg a) (pow_pos hlam 3) ?_
    nlinarith
  linarith

end SaddleAux

theorem coneProj_z_ge : ConeProjZSpec := by
  intro E _ _ K lam W y xp hK h0 hlam hxp hmin
  by_contra hlt
  have hlt' : xp.2 < y.2 := not_le.mp hlt
  have hxp' : lam ≤ xp.2 ∧ xp.2⁻¹ • xp.1 ∈ K := hxp
  obtain ⟨hl, hu⟩ := hxp'
  have hxpos : 0 < xp.2 := lt_of_lt_of_le hlam hl
  have hypos : 0 < y.2 := lt_trans hxpos hlt'
  have hxne : xp.2 ≠ 0 := hxpos.ne'
  have hyne : y.2 ≠ 0 := hypos.ne'
  have hmem : y.2⁻¹ • xp.1 ∈ K := by
    have hsmul : (xp.2 / y.2) • (xp.2⁻¹ • xp.1) ∈ K :=
      hK.smul_mem_of_zero_mem h0 hu ⟨div_nonneg hxpos.le hypos.le, (div_le_one hypos).mpr hlt'.le⟩
    have heq : (xp.2 / y.2) • (xp.2⁻¹ • xp.1) = y.2⁻¹ • xp.1 := by
      rw [smul_smul]
      congr 1
      field_simp
    rw [← heq]
    exact hsmul
  have hmem' : (xp.1, y.2) ∈ perspCone K lam := by
    show lam ≤ y.2 ∧ y.2⁻¹ • xp.1 ∈ K
    exact ⟨by linarith, hmem⟩
  have hle : W (xp.1 - y.1) + (xp.2 - y.2) ^ 2 ≤ W (xp.1 - y.1) + (y.2 - y.2) ^ 2 :=
    hmin (xp.1, y.2) hmem'
  nlinarith [mul_pos (sub_pos.mpr hlt') (sub_pos.mpr hlt')]

theorem recip_step : RecipStepSpec := by
  intro lam z zp a hlam hlz hlzp hza
  by_cases hA : lam ≤ z - a
  · exact SaddleAux.recip_caseA lam z zp a hlam hlz hza hA
  · exact SaddleAux.recip_caseB lam z zp a hlam hlz hlzp (not_le.mp hA)

theorem cap_step : CapSpec := by
  intro dP q m B η z σ LP hq hc hσ _ hcap hm hP
  obtain ⟨hq0, hq2⟩ := hq
  have hc0 : 0 ≤ η * z / σ := div_nonneg hc hσ.le
  have hcL : η * z / σ * LP ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hσ]
    exact hcap
  refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
  by_cases hD : 0 ≤ m - B - dP q
  · have hDle : m - B - dP q ≤ LP * (2 - q) := by linarith
    have h1 : η * z / σ * (m - B - dP q) ≤ η * z / σ * (LP * (2 - q)) :=
      mul_le_mul_of_nonneg_left hDle hc0
    have h2 : η * z / σ * LP * (2 - q) ≤ 1 * (2 - q) :=
      mul_le_mul_of_nonneg_right hcL (by linarith)
    nlinarith
  · have h1 : η * z / σ * (m - B - dP q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc0 (not_le.mp hD).le
    linarith

end BcoDim.Lib
