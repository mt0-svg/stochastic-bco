/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Read.Point

/-!
# The screen holds off the five tails

`screen_good` (Lemma "One read" (c), Lemma F.6 of the paper): at a point `w` of the cut, if `|W|² < d + 2(dt)^{1/2} +
2t`, `|⟪W, u⟫| < (2t)^{1/2}` along the unit vectors of `s` and `w`, `|ζ₊ - ζ₋| < 2 t^{1/2}` and `|ζ₊ + ζ₋|/2 < t^{1/2}`,
then the screen holds: `|L W| ≤ ‖L‖ |W| ≤ 3/2 + t^{1/2}/4` (`d ≥ 64`), so `|Y₊ - Y₋| ≤ (5/2)|L W| + 2 t^{1/2} ≤ B₁`,
and `0 ≤ φ(R w ± W/2) - f⋆ ≤ (5/2)(C_E + |L W|/2 + 1)`, so `|½(Y₊ + Y₋) - f_ref| ≤ B₂`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Persp.ReadAux

lemma good_q_bounds {q d : ℝ} (hq : 0 ≤ q) (hd : 64 ≤ d) (h : q ≤ √(2 / d)) :
    q ^ 2 * d ≤ 2 ∧ q ^ 2 ≤ 1 / 32 := by
  have hd0 : 0 < d := by linarith
  have h2 : 0 ≤ 2 / d := by positivity
  have hq2 : q ^ 2 ≤ 2 / d := by
    have := pow_le_pow_left₀ hq h 2
    rwa [Real.sq_sqrt h2] at this
  have hqd : q ^ 2 * d ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hq2 hd0.le
    rwa [div_mul_cancel₀ _ hd0.ne'] at this
  refine ⟨hqd, ?_⟩
  have : 2 / d ≤ 2 / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
  linarith

lemma good_LW {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (L : E →L[ℝ] F) (W : E) (d t : ℝ) (hd : 64 ≤ d) (ht : 0 ≤ t)
    (hL : ‖L‖ ≤ √(2 / d)) (hW : ‖W‖ ≤ √d + √(2 * t)) :
    ‖L W‖ ≤ 3 / 2 + √t / 4 := by
  have hq0 : 0 ≤ ‖L‖ := norm_nonneg _
  obtain ⟨h1, h2⟩ := good_q_bounds hq0 hd hL
  have hd0 : 0 ≤ d := by linarith
  have hsd : √d ^ 2 = d := Real.sq_sqrt hd0
  have hsd0 : 0 ≤ √d := Real.sqrt_nonneg d
  have hs2t0 : 0 ≤ √(2 * t) := Real.sqrt_nonneg _
  have hst0 : 0 ≤ √t := Real.sqrt_nonneg t
  have hs2t : √(2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by linarith)
  have hst : √t ^ 2 = t := Real.sq_sqrt ht
  have A : ‖L‖ * √d ≤ 3 / 2 := by
    have hA0 : 0 ≤ ‖L‖ * √d := mul_nonneg hq0 hsd0
    have hA2 : (‖L‖ * √d) ^ 2 ≤ 2 := by
      rw [mul_pow, hsd]
      exact h1
    nlinarith
  have B : ‖L‖ * √(2 * t) ≤ √t / 4 := by
    have hB0 : 0 ≤ ‖L‖ * √(2 * t) := mul_nonneg hq0 hs2t0
    have hb0 : 0 ≤ √t / 4 := by positivity
    have hB2 : (‖L‖ * √(2 * t)) ^ 2 ≤ (√t / 4) ^ 2 := by
      rw [mul_pow, hs2t, div_pow, hst]
      nlinarith
    nlinarith
  have hWL : ‖L W‖ ≤ ‖L‖ * ‖W‖ := L.le_opNorm W
  have hLW : ‖L‖ * ‖W‖ ≤ ‖L‖ * (√d + √(2 * t)) := mul_le_mul_of_nonneg_left hW hq0
  have hsplit : ‖L‖ * (√d + √(2 * t)) = ‖L‖ * √d + ‖L‖ * √(2 * t) := mul_add _ _ _
  linarith

lemma good_shift {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (m : F) (L : E →L[ℝ] F) (u W : E) (r : ℝ) (hr : |r| ≤ 1 / 2) :
    ‖m + L (u + r • W)‖ ≤ ‖m + L u‖ + 1 / 2 * ‖L W‖ := by
  have e : m + L (u + r • W) = (m + L u) + r • L W := by
    rw [map_add, map_smul]
    abel
  rw [e]
  have h1 : ‖(m + L u) + r • L W‖ ≤ ‖m + L u‖ + ‖r • L W‖ := norm_add_le _ _
  have h2 : ‖r • L W‖ = |r| * ‖L W‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have h3 : |r| * ‖L W‖ ≤ 1 / 2 * ‖L W‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  linarith

theorem screen_good {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams) (φ : E → ℝ)
    (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F) (w : E) (hP : P.Valid) (hH : PSHyp P φ b fs i)
    (hw : w ∈ psCut P i.1 i.2.1) (ht : 0 ≤ P.t) (W : E) (z₁ z₂ : ℝ)
    (h1 : ‖W‖ ^ 2 < (P.d : ℝ) + 2 * √((P.d : ℝ) * P.t) + 2 * P.t)
    (h2 : |⟪W, ‖i.2.2.2.2‖⁻¹ • i.2.2.2.2⟫| < √(2 * P.t))
    (h3 : |⟪W, ‖w‖⁻¹ • w⟫| < √(2 * P.t))
    (h4 : |z₁ - z₂| < 2 * √P.t) (h5 : |(z₁ + z₂) / 2| < √P.t) :
    psScreenObs P i.2.2.1 i.2.2.2.2 w W (obsP φ (P.R • w) (W, z₁, z₂)) (obsM φ (P.R • w) (W, z₁, z₂)) := by
  obtain ⟨-, hwE⟩ := hw
  have hd : (64 : ℝ) ≤ (P.d : ℝ) := by exact_mod_cast hP.d_ge
  have hCE := hP.CE_ge
  have ht' : 0 ≤ √P.t := Real.sqrt_nonneg _
  have hdW : ‖W‖ ≤ √(P.d : ℝ) + √(2 * P.t) :=
    point_norm_le (x := ‖W‖) (d := (P.d : ℝ)) (t := P.t) (by linarith) h1.le
  have hLW : ‖i.2.1 W‖ ≤ 3 / 2 + √P.t / 4 :=
    good_LW i.2.1 W (P.d : ℝ) P.t hd ht hH.L_le hdW
  have hdiff : |φ (P.R • w + (1 / 2 : ℝ) • W) - φ (P.R • w - (1 / 2 : ℝ) • W)| ≤
      5 / 2 * (3 / 2 + √P.t / 4) := by
    have h := hH.lip (P.R • w + (1 / 2 : ℝ) • W) (P.R • w - (1 / 2 : ℝ) • W)
    have e : P.R • w + (1 / 2 : ℝ) • W - (P.R • w - (1 / 2 : ℝ) • W) = W := by
      module
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_left hLW (by norm_num))
  have hx : ‖i.1 + i.2.1 (P.R • w + (1 / 2 : ℝ) • W)‖ ≤ P.CE + 1 / 2 * (3 / 2 + √P.t / 4) := by
    have h := good_shift i.1 i.2.1 (P.R • w) W (1 / 2) (by norm_num)
    have h' := mul_le_mul_of_nonneg_left hLW (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have hy : ‖i.1 + i.2.1 (P.R • w - (1 / 2 : ℝ) • W)‖ ≤ P.CE + 1 / 2 * (3 / 2 + √P.t / 4) := by
    have e : P.R • w - (1 / 2 : ℝ) • W = P.R • w + (-(1 / 2 : ℝ)) • W := by
      rw [neg_smul, sub_eq_add_neg]
    have h := good_shift i.1 i.2.1 (P.R • w) W (-(1 / 2)) (by
      rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
    rw [← e] at h
    have h' := mul_le_mul_of_nonneg_left hLW (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have hA := hH.le (P.R • w + (1 / 2 : ℝ) • W)
  have hB := hH.le (P.R • w - (1 / 2 : ℝ) • W)
  have gA := hH.ge (P.R • w + (1 / 2 : ℝ) • W)
  have gB := hH.ge (P.R • w - (1 / 2 : ℝ) • W)
  have hfr := abs_le.mp hH.fref
  have hz := abs_lt.mp h5
  have hC4 : |(φ (P.R • w + (1 / 2 : ℝ) • W) + z₁) - (φ (P.R • w - (1 / 2 : ℝ) • W) + z₂)| ≤
      4 + 3 * √P.t := by
    have e : (φ (P.R • w + (1 / 2 : ℝ) • W) + z₁) - (φ (P.R • w - (1 / 2 : ℝ) • W) + z₂) =
        (φ (P.R • w + (1 / 2 : ℝ) • W) - φ (P.R • w - (1 / 2 : ℝ) • W)) + (z₁ - z₂) := by
      ring
    rw [e]
    have := abs_add_le (φ (P.R • w + (1 / 2 : ℝ) • W) - φ (P.R • w - (1 / 2 : ℝ) • W)) (z₁ - z₂)
    linarith
  have hC5 : |(φ (P.R • w + (1 / 2 : ℝ) • W) + z₁ + (φ (P.R • w - (1 / 2 : ℝ) • W) + z₂)) / 2 - i.2.2.1| ≤
      5 / 2 * P.CE + 7 + 3 / 2 * √P.t := by
    rw [abs_le]
    constructor <;> linarith
  simp only [psScreenObs, obsP, obsM, PSParams.B1, PSParams.B2]
  exact ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3, hC4, hC5⟩

end BcoDim.Persp.ReadAux
