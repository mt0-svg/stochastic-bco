/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Read.Spec

/-!
# The almost sure bounds of the screened read

`point_spec : PointSpec` (Lemma "One read" (d), Lemma F.6 of the paper).
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace BcoDim.Persp.ReadAux

lemma point_norm_le {x d t : ℝ} (hd : 0 ≤ d)
    (h : x ^ 2 ≤ d + 2 * √(d * t) + 2 * t) : x ≤ √d + √(2 * t) := by
  have ha : √d ^ 2 = d := Real.sq_sqrt hd
  have ha0 : 0 ≤ √d := Real.sqrt_nonneg d
  have hb0 : 0 ≤ √(2 * t) := Real.sqrt_nonneg _
  have hab : √(d * t) ≤ √d * √(2 * t) := by
    rcases le_total 0 t with ht | ht
    · rw [Real.sqrt_mul hd t]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) ha0
    · have h1 : d * t ≤ 0 := by nlinarith
      have h2 : √(2 * t) = 0 := Real.sqrt_eq_zero'.mpr (by linarith)
      have h3 : √(d * t) = 0 := Real.sqrt_eq_zero'.mpr h1
      rw [h2, h3, mul_zero]
  have hbt : 2 * t ≤ √(2 * t) ^ 2 := by
    rcases le_total 0 t with ht | ht
    · exact le_of_eq (Real.sq_sqrt (by linarith)).symm
    · linarith [sq_nonneg (√(2 * t))]
  have hsq : x ^ 2 ≤ (√d + √(2 * t)) ^ 2 := by nlinarith
  nlinarith [add_nonneg ha0 hb0]

lemma point_B1_nonneg (P : PSParams) : 0 ≤ P.B1 := by
  unfold PSParams.B1
  positivity

lemma point_B2_nonneg (P : PSParams) (hP : P.Valid) : 0 ≤ P.B2 := by
  have h1 := hP.CE_ge
  have h2 := Real.sqrt_nonneg P.t
  unfold PSParams.B2
  linarith

lemma point_H1_nonneg (P : PSParams) (hP : P.Valid) : 0 ≤ P.H1 := by
  have h1 := point_B2_nonneg P hP
  have h2 : 0 ≤ P.γmax * P.h := mul_nonneg hP.γmax_nonneg hP.h_pos.le
  unfold PSParams.H1
  apply add_nonneg _ hP.βB_nonneg
  apply div_nonneg _ hP.h_pos.le
  linarith

lemma point_inner_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W w : E) {a : ℝ}
    (hw : |⟪W, ‖w‖⁻¹ • w⟫| ≤ a) : |⟪W, w⟫| ≤ a * ‖w‖ := by
  rcases eq_or_ne w 0 with hw0 | hw0
  · subst hw0
    simp
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have e : ⟪W, w⟫ = ‖w‖ * ⟪W, ‖w‖⁻¹ • w⟫ := by
      rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    rw [e, abs_mul, abs_of_nonneg (norm_nonneg w), mul_comm a]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg w)

theorem point_spec : PointSpec := by
  unfold PointSpec
  intro E _ _ _ _ _ P fref s w W Yp Ym hP hB
  have hh : 0 < P.h := hP.h_pos
  have hc : 0 ≤ P.R / P.h := div_nonneg (by linarith [hP.R_ge]) hh.le
  have hB1 := point_B1_nonneg P
  have hH1 := point_H1_nonneg P hP
  have hRHS : 0 ≤ P.R / P.h * P.B1 * (√(P.d : ℝ) + √(2 * P.t)) :=
    mul_nonneg (mul_nonneg hc hB1) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hRHS2 : 0 ≤ P.R / P.h * P.B1 * √(2 * P.t) :=
    mul_nonneg (mul_nonneg hc hB1) (Real.sqrt_nonneg _)
  have hRHS3 : 0 ≤ P.R / P.h * P.B1 * √(2 * P.t) * ‖w‖ := mul_nonneg hRHS2 (norm_nonneg _)
  by_cases hG : psScreenObs P fref s w W Yp Ym
  · have hread : psReadObs P fref s w W Yp Ym =
        (((Yp + Ym) / 2 - fref) / P.h, (P.R / P.h * (Yp - Ym)) • W) := by
      unfold psReadObs
      simp only [hG, ↓reduceIte]
    obtain ⟨hW, hs, hw, hY, hM⟩ := hG
    rw [hread]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : |((Yp + Ym) / 2 - fref) / P.h| ≤ P.B2 / P.h := by
        rw [abs_div, abs_of_pos hh]
        exact div_le_div_of_nonneg_right hM hh.le
      have h2 := abs_sub (((Yp + Ym) / 2 - fref) / P.h) P.B
      have h4 : P.B2 / P.h + ((1 + P.γmax * P.h) / P.h + P.βB) = P.H1 := by
        unfold PSParams.H1
        ring
      linarith [hB]
    · have hwn : ‖W‖ ≤ √(P.d : ℝ) + √(2 * P.t) :=
        point_norm_le (Nat.cast_nonneg _) hW
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
      have key : |Yp - Ym| * ‖W‖ ≤ P.B1 * (√(P.d : ℝ) + √(2 * P.t)) :=
        mul_le_mul hY hwn (norm_nonneg _) hB1
      have := mul_le_mul_of_nonneg_left key hc
      linarith
    · rw [real_inner_smul_left, abs_mul, abs_mul, abs_of_nonneg hc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hY hc) hs (abs_nonneg _) (mul_nonneg hc hB1)
    · rw [real_inner_smul_left, abs_mul, abs_mul, abs_of_nonneg hc]
      have hwW := point_inner_le W w hw
      have := mul_le_mul (mul_le_mul_of_nonneg_left hY hc) hwW (abs_nonneg _) (mul_nonneg hc hB1)
      have e : P.R / P.h * P.B1 * √(2 * P.t) * ‖w‖ = P.R / P.h * P.B1 * (√(2 * P.t) * ‖w‖) := by
        ring
      rw [e]
      exact this
  · have hread : psReadObs P fref s w W Yp Ym = (P.B, 0) := by
      unfold psReadObs
      simp only [hG, ↓reduceIte]
    rw [hread]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sub_self, abs_zero]
      exact hH1
    · rw [norm_zero]
      exact hRHS
    · rw [inner_zero_left, abs_zero]
      exact hRHS2
    · rw [inner_zero_left, abs_zero]
      exact hRHS3

end BcoDim.Persp.ReadAux
