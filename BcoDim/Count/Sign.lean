/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Sign
public import BcoDim.Lib.Convex.SublevelDilation
public import BcoDim.Count.CountStep

/-!
# The noise step and Lemma 7.7 of the paper

The noise step: the error `e` paired with a kept point `x` is bounded below through the dilation of the cut
sublevel set (`BcoDim.Lib.abs_inner_le_mul_max_of_convexOn`), the level `M (o + lam (x + w))` entering through its
positive part.

Lemma 7.7 of the paper: the sign term `⟪θs - x, x⟫` of a peel is bounded below by the two displays of the statement,
from the proximal inequality at `0`, the identity `⟪e, x⟫ = ⟪Sᗮ.starProjection e, x⟫` on `Sᗮ`, the noise step,
and the subgradient of `M` at `o` split over `S` and `Sᗮ`.
-/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Count

/-- The noise bound is nonnegative: the cut set contains `o`. -/
private lemma noiseStep_Ne_nonneg {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : E → ℝ) (o e : E) (b₀ R Ne : ℝ) (hb₀ : 0 < b₀) (hR : 0 < R)
    (hcut : ∀ y, M y ≤ M o + b₀ → ‖y - o‖ ≤ R → |⟪e, y - o⟫| ≤ Ne) : 0 ≤ Ne := by
  have h := hcut o (le_add_of_nonneg_right hb₀.le) (by rw [sub_self, norm_zero]; exact hR.le)
  simpa using h

/-- The arithmetic of the noise step, on reals. -/
private lemma noiseStep_real (lam Ne b₀ R P M0 ix jw pn wn V : ℝ) (hlam : 0 < lam) (hb₀ : 0 < b₀)
    (hP : Ne / (lam * b₀) = P) (hJ : jw ≤ pn * wn) (hV : V = lam * ix + lam * jw)
    (hbound : -(Ne * (1 + M0 / b₀ + lam * wn / R)) ≤ V) :
    -(Ne / lam) - P * M0 - (Ne / R + pn) * wn ≤ ix := by
  have hl0 : lam ≠ 0 := hlam.ne'
  have hb0 : b₀ ≠ 0 := hb₀.ne'
  have hNb : Ne / b₀ = lam * P := by
    rw [← hP]
    field_simp
  have h1 : Ne * (M0 / b₀) = lam * P * M0 := by
    rw [show Ne * (M0 / b₀) = M0 * (Ne / b₀) by ring, hNb]
    ring
  have h2 : Ne * (lam * wn / R) = lam * (Ne / R) * wn := by ring
  have hl : lam * (Ne / lam) = Ne := by field_simp
  have h3 : lam * jw ≤ lam * (pn * wn) := mul_le_mul_of_nonneg_left hJ hlam.le
  refine le_of_mul_le_mul_left ?_ hlam
  linarith

/-- The noise step of the sign lemma (`NoiseStepSpec`). -/
theorem neg_sub_le_inner_of_dilation : NoiseStepSpec := by
  intro E _ _ _ S M o e x w lam κf b₀ R Ne ρ hM hlam _ hb₀ hR hρ0 hcut hρdef hw hxR
  have hNe : 0 ≤ Ne := noiseStep_Ne_nonneg M o e b₀ R Ne hb₀ hR hcut
  have hdil := BcoDim.Lib.abs_inner_le_mul_max_of_convexOn E M o e b₀ R Ne hM hb₀ hR hcut
    (o + lam • (x + w))
  rw [add_sub_cancel_left] at hdil
  have hnorm : ‖lam • (x + w)‖ ≤ R + lam * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
    have h1 : lam * ‖x + w‖ ≤ lam * (‖x‖ + ‖w‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le x w) hlam.le
    linarith
  have hMpos : 0 ≤ max (M (o + lam • (x + w)) - M o) 0 / b₀ :=
    div_nonneg (le_max_right _ _) hb₀.le
  have hwR : 0 ≤ lam * ‖w‖ / R := div_nonneg (mul_nonneg hlam.le (norm_nonneg _)) hR.le
  have hvR : ‖lam • (x + w)‖ / R ≤ 1 + lam * ‖w‖ / R := by
    have h := div_le_div_of_nonneg_right hnorm hR.le
    rwa [add_div, div_self hR.ne'] at h
  have hmb : (M (o + lam • (x + w)) - M o) / b₀ ≤ max (M (o + lam • (x + w)) - M o) 0 / b₀ :=
    div_le_div_of_nonneg_right (le_max_left _ _) hb₀.le
  have hK : max (max 1 ((M (o + lam • (x + w)) - M o) / b₀)) (‖lam • (x + w)‖ / R)
      ≤ 1 + max (M (o + lam • (x + w)) - M o) 0 / b₀ + lam * ‖w‖ / R :=
    max_le (max_le (by linarith) (by linarith)) (by linarith)
  have hbound : -(Ne * (1 + max (M (o + lam • (x + w)) - M o) 0 / b₀ + lam * ‖w‖ / R))
      ≤ ⟪e, lam • (x + w)⟫ := by
    have h1 := (abs_le.1 hdil).1
    have h2 := mul_le_mul_of_nonneg_left hK hNe
    linarith
  have hsplit : ⟪e, lam • (x + w)⟫ = lam * ⟪e, x⟫ + lam * ⟪S.starProjection e, w⟫ := by
    rw [real_inner_smul_right, inner_add_right, mul_add, ← inner_proj_of_mem S e hw]
  have hJ : ⟪S.starProjection e, w⟫ ≤ ‖S.starProjection e‖ * ‖w‖ := real_inner_le_norm _ _
  exact noiseStep_real lam Ne b₀ R (ρ * (κf / lam ^ 2)) (max (M (o + lam • (x + w)) - M o) 0)
    ⟪e, x⟫ ⟪S.starProjection e, w⟫ ‖S.starProjection e‖ ‖w‖ ⟪e, lam • (x + w)⟫ hlam hb₀ hρdef hJ
    hsplit hbound

/-- The quadratic identity of the tilt: `ε/2 ‖w - ε⁻¹ c‖² - ε/2 ‖ε⁻¹ c‖² = ε/2 ‖w‖² - ⟪c, w⟫`. -/
private lemma signPathT_quad {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (w c : E) :
    ε / 2 * ‖w - ε⁻¹ • c‖ ^ 2 - ε / 2 * ‖ε⁻¹ • c‖ ^ 2 = ε / 2 * ‖w‖ ^ 2 - ⟪c, w⟫ := by
  have hε1 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have hcw : ⟪c, w⟫ = ⟪w, c⟫ := real_inner_comm w c
  rw [norm_sub_sq_real, real_inner_smul_right, hcw]
  linear_combination (-⟪w, c⟫) * hε1

/-- The level bound: `ℓ ≤ m` gives `ℓ - ρ |ℓ| ≤ m - ρ m₊` for `0 ≤ ρ ≤ 1`. -/
private lemma signPathT_level (m ℓ ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hmℓ : ℓ ≤ m) :
    ℓ - ρ * |ℓ| ≤ m - ρ * max m 0 := by
  have h1 : ℓ ≤ |ℓ| := le_abs_self ℓ
  have h2 : 0 ≤ ρ * (|ℓ| - ℓ) := mul_nonneg hρ0 (by linarith)
  rcases le_total 0 m with hm | hm
  · rw [max_eq_left hm]
    have h3 : 0 ≤ (1 - ρ) * (m - ℓ) := mul_nonneg (by linarith) (by linarith)
    linarith
  · rw [max_eq_right hm]
    have h4 : 0 ≤ ρ * |ℓ| := mul_nonneg hρ0 (abs_nonneg ℓ)
    linarith

/-- The tail of the proximal bound: `ε/2 t² - a t ≥ -a²/(2ε)` for every real `t`. -/
private lemma signPathT_tail (ε a t : ℝ) (hε : 0 < ε) :
    -(a ^ 2 / (2 * ε)) ≤ ε / 2 * t ^ 2 - a * t := by
  have hε0 : ε ≠ 0 := hε.ne'
  have hq : a ^ 2 / (2 * ε) * (2 * ε) = a ^ 2 := by field_simp
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * ε by positivity)
  nlinarith [sq_nonneg (ε * t - a)]

/-- Lemma 7.7 of the paper (`SignPathTSpec`): the sign term `⟪θs - x, x⟫` is at least both displays. -/
theorem le_inner_sub_of_prox_tilt : SignPathTSpec := by
  intro E _ _ _ S M Ψ o e q₀ c θs x w lam κf ε b₀ R Ne ρ hM hlam hκf hε hb₀ hR hρ0 hρ1 hcut hρdef
    hc hx hw hxR hq₀ hprox hΨx hΨ0
  have hl0 : lam ≠ 0 := hlam.ne'
  have hnoise := neg_sub_le_inner_of_dilation E S M o e x w lam κf b₀ R Ne ρ hM hlam hκf hb₀ hR hρ0
    hcut hρdef hw hxR
  -- the margin of the proximal inequality at `0 ∈ Sᗮ`
  have hmarg : Ψ x - Ψ 0 ≤ ⟪θs - Sᗮ.starProjection e - x, x⟫ := by
    have h := hprox 0 (Submodule.zero_mem _)
    rw [zero_sub, inner_neg_right] at h
    linarith
  -- the error on `Sᗮ` is the error itself, as `x ∈ Sᗮ`
  have hsx : ⟪θs - x, x⟫ = ⟪θs - Sᗮ.starProjection e - x, x⟫ + ⟪e, x⟫ := by
    rw [inner_proj_of_mem Sᗮ e hx, ← inner_add_left]
    congr 1
    abel
  have hquad := signPathT_quad ε hε w c
  unfold peelLevel at hΨx
  -- the first display
  have h1 : κf / lam ^ 2 * ((M (o + lam • (x + w)) - M o) - ρ * max (M (o + lam • (x + w)) - M o) 0)
      - Ne / lam + ε / 2 * ‖w‖ ^ 2 - ⟪c, w⟫ - (Ne / R + ‖S.starProjection e‖) * ‖w‖
      ≤ ⟪θs - x, x⟫ := by
    linarith
  refine ⟨h1, ?_⟩
  -- the second display, from the first one and the convexity of `M` at `o`
  have hκ0 : 0 ≤ κf := hκf.le
  have hβ : 0 ≤ κf / lam := div_nonneg hκ0 hlam.le
  have hG : 0 ≤ κf / lam ^ 2 := div_nonneg hκ0 (sq_nonneg lam)
  have hid : κf / lam ^ 2 * lam = κf / lam := by field_simp
  have hℓ : ⟪q₀, lam • (x + w)⟫ = lam * (⟪Sᗮ.starProjection q₀, x⟫ + ⟪S.starProjection q₀, w⟫) := by
    rw [real_inner_smul_right, inner_add_right, inner_proj_of_mem Sᗮ q₀ hx,
      inner_proj_of_mem S q₀ hw]
  have hconv := hq₀ (o + lam • (x + w))
  rw [add_sub_cancel_left] at hconv
  have hφ := signPathT_level (M (o + lam • (x + w)) - M o) ⟪q₀, lam • (x + w)⟫ ρ hρ0 hρ1
    (by linarith)
  have hGφ := mul_le_mul_of_nonneg_left hφ hG
  have hGℓ : κf / lam ^ 2 * ⟪q₀, lam • (x + w)⟫
      = κf / lam * (⟪Sᗮ.starProjection q₀, x⟫ + ⟪S.starProjection q₀, w⟫) := by
    rw [hℓ]
    linear_combination (⟪Sᗮ.starProjection q₀, x⟫ + ⟪S.starProjection q₀, w⟫) * hid
  have hPx : -(‖Sᗮ.starProjection q₀‖ * ‖x‖) ≤ ⟪Sᗮ.starProjection q₀, x⟫ :=
    neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  have habsℓ : |⟪q₀, lam • (x + w)⟫| ≤
      lam * (‖Sᗮ.starProjection q₀‖ * ‖x‖ + ‖S.starProjection q₀‖ * ‖w‖) := by
    rw [hℓ, abs_mul, abs_of_pos hlam]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    exact (abs_add_le _ _).trans
      (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  have hGabs : κf / lam ^ 2 * ρ * |⟪q₀, lam • (x + w)⟫| ≤
      ρ * (κf / lam) * (‖Sᗮ.starProjection q₀‖ * ‖x‖ + ‖S.starProjection q₀‖ * ‖w‖) := by
    have h := mul_le_mul_of_nonneg_left habsℓ (mul_nonneg hG hρ0)
    have e : κf / lam ^ 2 * ρ * (lam * (‖Sᗮ.starProjection q₀‖ * ‖x‖ + ‖S.starProjection q₀‖ * ‖w‖))
        = ρ * (κf / lam) * (‖Sᗮ.starProjection q₀‖ * ‖x‖ + ‖S.starProjection q₀‖ * ‖w‖) := by
      linear_combination (ρ * (‖Sᗮ.starProjection q₀‖ * ‖x‖ + ‖S.starProjection q₀‖ * ‖w‖)) * hid
    linarith
  have hβP := mul_le_mul_of_nonneg_left hPx hβ
  have hWc : -(‖c - (κf / lam) • S.starProjection q₀‖ * ‖w‖)
      ≤ κf / lam * ⟪S.starProjection q₀, w⟫ - ⟪c, w⟫ := by
    have h := abs_real_inner_le_norm (c - (κf / lam) • S.starProjection q₀) w
    rw [inner_sub_left, real_inner_smul_left] at h
    have h2 := (abs_le.1 h).2
    linarith
  have hfin := signPathT_tail ε
    (‖c - (κf / lam) • S.starProjection q₀‖ + ρ * (κf / lam) * ‖S.starProjection q₀‖
      + (Ne / R + ‖S.starProjection e‖)) ‖w‖ hε
  linarith

end BcoDim.Count
