/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Sign
public import BcoDim.Count.Sign
public import Mathlib.Tactic.Lemma

/-!
# The level of the exact resolvent's query at one stage (the levels lemma, per stage)

From the first display of the sign step with a tilt (`le_inner_sub_of_prox_tilt : SignPathTSpec`):
with `m̃ = M(y*) - M(o)`, `y* = o + λ'(x* + w*)`, `L = N_e/R + ‖Π_S e‖` and `ρ < 1`,
`M(y*) - M(o) ≤ λ'²/(κ_f (1 - ρ)) ((Z^ex)₊ + N_e/λ' + (‖ĉ‖ + L)²/(2ε))`, `Z^ex = ⟪θ* - x*, x*⟫`. The display gives
`(κ_f/λ'²)(m̃ - ρ m̃₊) ≤ Z^ex + N_e/λ' - (ε/2)‖w*‖² + ⟪ĉ, w*⟫ + L‖w*‖ ≤ (Z^ex)₊ + N_e/λ' + (‖ĉ‖ + L)²/(2ε)`; for
`m̃ ≥ 0` the left side is `(1 - ρ)(κ_f/λ'²) m̃`, and for `m̃ < 0` the bound is nonnegative (`N_e ≥ 0` from the cut
set's bound at `o`). Only `(Z^ex)₊` is not local to the stage: its sum over the run is bounded by the energy.
-/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Count

/-- The tilt's quadratic part: `ε/2 ‖w‖² - ⟪c, w⟫ - L ‖w‖ ≥ -(‖c‖ + L)²/(2ε)`. -/
private lemma peelLevel_tail {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε L : ℝ) (hε : 0 < ε) (c w : E) :
    -((‖c‖ + L) ^ 2 / (2 * ε)) ≤ ε / 2 * ‖w‖ ^ 2 - ⟪c, w⟫ - L * ‖w‖ := by
  have hε0 : ε ≠ 0 := hε.ne'
  have hcw : ⟪c, w⟫ ≤ ‖c‖ * ‖w‖ := real_inner_le_norm c w
  have hq : (‖c‖ + L) ^ 2 / (2 * ε) * (2 * ε) = (‖c‖ + L) ^ 2 := by field_simp
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * ε by positivity)
  nlinarith [sq_nonneg (ε * ‖w‖ - (‖c‖ + L)),
    mul_le_mul_of_nonneg_left hcw (show (0 : ℝ) ≤ 2 * ε by positivity)]

/-- The levels lemma at one stage: the level of the exact resolvent's query above the origin's. -/
theorem peel_level_le_of_sign {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Submodule ℝ E) (M Ψ : E → ℝ) (o e q₀ c θs x w : E) (lam κf ε b₀ R Ne ρ : ℝ)
    (hM : ConvexOn ℝ Set.univ M) (hlam : 0 < lam) (hκf : 0 < κf) (hε : 0 < ε) (hb₀ : 0 < b₀) (hR : 0 < R)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcut : ∀ y, M y ≤ M o + b₀ → ‖y - o‖ ≤ R → |⟪e, y - o⟫| ≤ Ne)
    (hρ : Ne / (lam * b₀) = ρ * (κf / lam ^ 2))
    (hc : c ∈ S) (hx : x ∈ Sᗮ) (hw : w ∈ S) (hxR : lam * ‖x‖ ≤ R)
    (hq₀ : ∀ z, M o + ⟪q₀, z - o⟫ ≤ M z)
    (hprox : ∀ y ∈ Sᗮ, Ψ x + ⟪(θs - Sᗮ.starProjection e) - x, y - x⟫ ≤ Ψ y)
    (hΨx : Ψ x = peelLevel M o lam κf (x + w) + ε / 2 * ‖w - ε⁻¹ • c‖ ^ 2)
    (hΨ0 : Ψ 0 ≤ ε / 2 * ‖ε⁻¹ • c‖ ^ 2) :
    M (o + lam • (x + w)) - M o ≤
      lam ^ 2 / (κf * (1 - ρ)) *
        (max ⟪θs - x, x⟫ 0 + Ne / lam + (‖c‖ + (Ne / R + ‖S.starProjection e‖)) ^ 2 / (2 * ε)) := by
  have hl0 : lam ≠ 0 := hlam.ne'
  have hNe : 0 ≤ Ne := by
    have h := hcut o (le_add_of_nonneg_right hb₀.le) (by rw [sub_self, norm_zero]; exact hR.le)
    simpa using h
  have hbase := (le_inner_sub_of_prox_tilt E S M Ψ o e q₀ c θs x w lam κf ε b₀ R Ne ρ hM hlam hκf hε
    hb₀ hR hρ0 hρ1.le hcut hρ hc hx hw hxR hq₀ hprox hΨx hΨ0).1
  have htail := peelLevel_tail ε (Ne / R + ‖S.starProjection e‖) hε c w
  have hQ : κf / lam ^ 2 * ((M (o + lam • (x + w)) - M o) - ρ * max (M (o + lam • (x + w)) - M o) 0)
      ≤ max ⟪θs - x, x⟫ 0 + Ne / lam + (‖c‖ + (Ne / R + ‖S.starProjection e‖)) ^ 2 / (2 * ε) := by
    have h0 := le_max_left ⟪θs - x, x⟫ 0
    linarith
  have hB0 : 0 ≤ max ⟪θs - x, x⟫ 0 + Ne / lam + (‖c‖ + (Ne / R + ‖S.starProjection e‖)) ^ 2 / (2 * ε) := by
    have h0 := le_max_right ⟪θs - x, x⟫ 0
    have h2 : 0 ≤ Ne / lam := div_nonneg hNe hlam.le
    have h3 : 0 ≤ (‖c‖ + (Ne / R + ‖S.starProjection e‖)) ^ 2 / (2 * ε) := by positivity
    linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have hRHS : 0 ≤ lam ^ 2 / (κf * (1 - ρ)) := div_nonneg (sq_nonneg _) (mul_pos hκf h1ρ).le
  rcases le_total (M (o + lam • (x + w)) - M o) 0 with hm | hm
  · exact le_trans hm (mul_nonneg hRHS hB0)
  · rw [max_eq_left hm] at hQ
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hκf h1ρ)]
    have hl2 : 0 < lam ^ 2 := by positivity
    have hkey := mul_le_mul_of_nonneg_left hQ hl2.le
    have hlam2 : lam ^ 2 * (κf / lam ^ 2) = κf := by field_simp
    have hpow : lam ^ 2 * (κf / lam ^ 2 * ((M (o + lam • (x + w)) - M o)
        - ρ * (M (o + lam • (x + w)) - M o))) = κf * (1 - ρ) * (M (o + lam • (x + w)) - M o) := by
      linear_combination ((M (o + lam • (x + w)) - M o) - ρ * (M (o + lam • (x + w)) - M o)) * hlam2
    nlinarith [hkey, hpow]

end BcoDim.Count
