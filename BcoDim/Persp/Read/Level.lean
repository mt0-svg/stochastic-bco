/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Read.Spec
public import BcoDim.Stage.Gauss.Transfer

/-!
# The level of the kernel on the cut

`level_spec : LevelSpec` ((S4), (S5), (S6) of Section 6 of the paper): on the cut `|F_{1/2}(R w) - F_{1/2}(0)| ≤
(5/2) |L (R w)| ≤ (5/2)(C_E + C_m)`, so `|M(w) - B| ≤ A_E/h + β_B = H_M`; and `-1/h ≤ M(0) ≤ B ≤ M(0) + β_B ≤
(γ_max h + 1)/h + β_B`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Persp.ReadAux

/-- The smoothed loss is at least the minimum of the loss. -/
theorem level_smoothed_ge {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {φ : E → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hlip : ∀ x y, |φ x - φ y| ≤ Λ * ‖x - y‖) {fs : ℝ} (hge : ∀ x, fs ≤ φ x) (y : E) :
    fs ≤ BcoDim.Count.smoothed φ (1 / 2) y := by
  unfold BcoDim.Count.smoothed
  calc fs = ∫ _, fs ∂stdGaussian E := by rw [integral_const]; simp
    _ ≤ _ := integral_mono (integrable_const _) (BcoDim.Stage.integrable_comp_affine hΛ hlip y (1 / 2))
        fun w => hge _

/-- The smoothed loss is controlled by the seminorm `‖ℓ ·‖` of the Lipschitz bound of the loss. -/
theorem level_smoothed_diff {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : E → ℝ}
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hlip : ∀ x y, |φ x - φ y| ≤ Λ * ‖x - y‖) (ℓ : E →L[ℝ] F) {K : ℝ}
    (hφ : ∀ x y, |φ x - φ y| ≤ K * ‖ℓ (x - y)‖) (x y : E) :
    |BcoDim.Count.smoothed φ (1 / 2) x - BcoDim.Count.smoothed φ (1 / 2) y| ≤ K * ‖ℓ (x - y)‖ := by
  unfold BcoDim.Count.smoothed
  have hix := BcoDim.Stage.integrable_comp_affine hΛ hlip x (1 / 2)
  have hiy := BcoDim.Stage.integrable_comp_affine hΛ hlip y (1 / 2)
  rw [← integral_sub hix hiy]
  have hc : ∀ w : E, |φ (x + (1 / 2 : ℝ) • w) - φ (y + (1 / 2 : ℝ) • w)| ≤ K * ‖ℓ (x - y)‖ := by
    intro w
    have h := hφ (x + (1 / 2 : ℝ) • w) (y + (1 / 2 : ℝ) • w)
    rwa [add_sub_add_right_eq_sub] at h
  calc _ ≤ ∫ w, |φ (x + (1 / 2 : ℝ) • w) - φ (y + (1 / 2 : ℝ) • w)| ∂stdGaussian E := abs_integral_le_integral_abs
    _ ≤ ∫ _, K * ‖ℓ (x - y)‖ ∂stdGaussian E :=
        integral_mono (hix.sub hiy).abs (integrable_const _) hc
    _ = K * ‖ℓ (x - y)‖ := by rw [integral_const]; simp

theorem level_spec : LevelSpec := by
  intro E F _ _ _ _ _ _ _ P φ b fs i w hP hH hw
  have hw' : ‖w‖ ≤ P.CK * P.K ∧ ‖i.1 + i.2.1 (P.R • w)‖ ≤ P.CE := hw
  have hw2 : ‖i.1 + i.2.1 (P.R • w)‖ ≤ P.CE := hw'.2
  have hh : 0 < P.h := hP.h_pos
  have hΛ : 0 ≤ 5 / 2 * ‖i.2.1‖ := by positivity
  have hlip : ∀ x y, |φ x - φ y| ≤ 5 / 2 * ‖i.2.1‖ * ‖x - y‖ := fun x y =>
    calc |φ x - φ y| ≤ 5 / 2 * ‖i.2.1 (x - y)‖ := hH.lip x y
      _ ≤ 5 / 2 * (‖i.2.1‖ * ‖x - y‖) := mul_le_mul_of_nonneg_left (i.2.1.le_opNorm _) (by norm_num)
      _ = _ := by ring
  -- the frame's read on the cut
  have hLw : ‖i.2.1 (P.R • w)‖ ≤ P.CE + P.Cm := by
    have e : i.1 + i.2.1 (P.R • w) - i.1 = i.2.1 (P.R • w) := by abel
    have h1 := norm_sub_le (i.1 + i.2.1 (P.R • w)) i.1
    rw [e] at h1
    linarith [hH.m_le]
  -- (S4): the smoothed loss moves by at most A_E on the cut
  have hD : |BcoDim.Count.smoothed φ (1 / 2) (P.R • w) - BcoDim.Count.smoothed φ (1 / 2) 0| ≤ P.AE := by
    have h := level_smoothed_diff hΛ hlip i.2.1 (K := 5 / 2) hH.lip (P.R • w) 0
    rw [sub_zero] at h
    unfold PSParams.AE
    calc _ ≤ 5 / 2 * ‖i.2.1 (P.R • w)‖ := h
      _ ≤ 5 / 2 * (P.CE + P.Cm) := mul_le_mul_of_nonneg_left hLw (by norm_num)
  have hpsM0 : psM P φ i.2.2.1 0 = (BcoDim.Count.smoothed φ (1 / 2) 0 - i.2.2.1) / P.h := by
    unfold psM
    rw [smul_zero]
  -- (S5): the kernel at w against its value at 0
  have hdiffM : |psM P φ i.2.2.1 w - psM P φ i.2.2.1 0| ≤ P.AE / P.h := by
    have e : psM P φ i.2.2.1 w - psM P φ i.2.2.1 0 =
        (BcoDim.Count.smoothed φ (1 / 2) (P.R • w) - BcoDim.Count.smoothed φ (1 / 2) 0) / P.h := by
      unfold psM
      rw [smul_zero]
      ring
    rw [e, abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right hD hh.le
  have hlevel : |psM P φ i.2.2.1 0 - P.B| ≤ P.βB := by
    rw [abs_le]
    constructor <;> linarith [hP.βB_nonneg, hH.level_le, hH.level_ge]
  have part1 : |psM P φ i.2.2.1 w - P.B| ≤ P.HM := by
    have h := abs_sub_le (psM P φ i.2.2.1 w) (psM P φ i.2.2.1 0) P.B
    unfold PSParams.HM
    linarith
  -- (S6): the anchor and the reference value bound the kernel at 0
  have hfs := level_smoothed_ge hΛ hlip hH.ge 0
  have hfref : -1 ≤ i.2.2.1 - fs ∧ i.2.2.1 - fs ≤ 1 := abs_le.mp hH.fref
  have hnum_lo : -1 ≤ BcoDim.Count.smoothed φ (1 / 2) 0 - i.2.2.1 := by
    linarith [hfref.2]
  have hnum_hi : BcoDim.Count.smoothed φ (1 / 2) 0 - i.2.2.1 ≤ 1 + P.γmax * P.h := by
    linarith [hH.anchor, hfref.1]
  have hdiv_lo : -(1 / P.h) ≤ psM P φ i.2.2.1 0 := by
    rw [hpsM0, ← neg_div]
    exact div_le_div_of_nonneg_right hnum_lo hh.le
  have hdiv_hi : psM P φ i.2.2.1 0 ≤ (1 + P.γmax * P.h) / P.h := by
    rw [hpsM0]
    exact div_le_div_of_nonneg_right hnum_hi hh.le
  have hone : 1 / P.h ≤ (1 + P.γmax * P.h) / P.h :=
    div_le_div_of_nonneg_right (by linarith [mul_nonneg hP.γmax_nonneg hh.le]) hh.le
  have part2 : |P.B| ≤ (1 + P.γmax * P.h) / P.h + P.βB := by
    rw [abs_le]
    constructor
    · linarith [hH.level_le, hdiv_lo, hone, hP.βB_nonneg]
    · linarith [hH.level_ge, hdiv_hi]
  exact ⟨part1, part2⟩

end BcoDim.Persp.ReadAux
