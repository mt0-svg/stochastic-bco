/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.Spec.StepGood
public import BcoDim.PRun.Step
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import BcoDim.Lib.Convex.Clip

/-!
# One good step of the count, pathwise

`stepGood` proves `StepGoodSpec`. It starts from the one-step bound of the potential (`stepPot_main`) and
bounds its right side on the good event of the stage: the lead of the exact operation, (P1) on the
comparator `ū` and the held vector `s`, the sign of the exact operation at `ν = b^S_F + 2 b_U`, (P2) on the
projection of the output onto the held line, and the square `‖v + ε‖²`. The helpers are the bounds on the
projection onto the span of `s`, the sign bound on `S`, and the square bound.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.PRun

/-- The projection onto the span of `s` has norm at most `c` when `|⟪n, s⟫| ≤ c ‖s‖`. -/
theorem stepGood_proj_norm_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s n : E) (c : ℝ) (hc : 0 ≤ c) (h : |⟪n, s⟫| ≤ c * ‖s‖) :
    ‖(ℝ ∙ s).starProjection n‖ ≤ c := by
  have key : (ℝ ∙ s).starProjection n = (⟪s, n⟫ / ‖s‖ ^ 2) • s := by
    rw [Submodule.starProjection_singleton]
    simp
  rw [key, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖s‖)]
  rcases eq_or_ne s 0 with rfl | hs
  · simp [hc]
  · have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs
    have h' : |⟪s, n⟫| ≤ c * ‖s‖ := by
      rw [real_inner_comm]
      exact h
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h' hpos.le]

/-- The inner product of the projections of `n` and `a` onto the span of `s`. -/
theorem stepGood_inner_proj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s n a : E) (c : ℝ) (hc : 0 ≤ c) (h : |⟪n, s⟫| ≤ c * ‖s‖) :
    ⟪(ℝ ∙ s).starProjection n, (ℝ ∙ s).starProjection a⟫ ≤ c * ‖a‖ := by
  have h1 := stepGood_proj_norm_le s n c hc h
  have h2 : ‖(ℝ ∙ s).starProjection a‖ ≤ ‖a‖ :=
    stepGood_proj_norm_le s a ‖a‖ (norm_nonneg a) (abs_real_inner_le_norm a s)
  calc ⟪(ℝ ∙ s).starProjection n, (ℝ ∙ s).starProjection a⟫
      ≤ ‖(ℝ ∙ s).starProjection n‖ * ‖(ℝ ∙ s).starProjection a‖ := real_inner_le_norm _ _
    _ ≤ c * ‖a‖ := mul_le_mul h1 h2 (norm_nonneg _) hc

/-- The sign hypothesis of the exact operation: on `S`, the orthogonal part of `n` against `w` is at most
`b^S_F + 2 b_U`. -/
theorem stepGood_sign {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (K bSF bU : ℝ) (hK : 0 < K) (hbU : 0 ≤ bU) (s n : E)
    (hS : ∀ w ∈ S, ‖w‖ ≤ K) (hSF : ∀ w ∈ S, |⟪n, w⟫| ≤ bSF)
    (hns : |⟪n, s⟫| ≤ 2 * bU / K * ‖s‖) :
    ∀ w ∈ S, ⟪(ℝ ∙ s)ᗮ.starProjection n, w⟫ ≤ bSF + 2 * bU := by
  intro w hw
  have hc : 0 ≤ 2 * bU / K := div_nonneg (by linarith) hK.le
  have hPn := stepGood_proj_norm_le s n (2 * bU / K) hc hns
  have hcK : 2 * bU / K * K = 2 * bU := div_mul_cancel₀ _ hK.ne'
  have h1 : ⟪n, w⟫ ≤ bSF := (le_abs_self _).trans (hSF w hw)
  have h2 : ‖(ℝ ∙ s).starProjection n‖ * ‖w‖ ≤ 2 * bU / K * K :=
    mul_le_mul hPn (hS w hw) (norm_nonneg _) hc
  have h3 := neg_abs_le ⟪(ℝ ∙ s).starProjection n, w⟫
  have h4 := abs_real_inner_le_norm ((ℝ ∙ s).starProjection n) w
  rw [Submodule.starProjection_orthogonal_val, inner_sub_left]
  linarith

/-- (P1): `⟪n, ū - s⟫ ≥ -(2 b^S_F + 2 b_U)` from the two stage bounds. -/
theorem stepGood_p1 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n ub s : E) (bSF bU K : ℝ) (hK : 0 < K) (hbU : 0 ≤ bU) (hs : ‖s‖ ≤ K)
    (hhalf : |⟪n, (1 / 2 : ℝ) • ub⟫| ≤ bSF) (hns : |⟪n, s⟫| ≤ 2 * bU / K * ‖s‖) :
    -(2 * bSF + 2 * bU) ≤ ⟪n, ub - s⟫ := by
  have h1 : ⟪n, ub⟫ = 2 * ⟪n, (1 / 2 : ℝ) • ub⟫ := by
    rw [real_inner_smul_right]
    ring
  have h2 : 2 * bU / K * ‖s‖ ≤ 2 * bU := by
    calc 2 * bU / K * ‖s‖ ≤ 2 * bU / K * K :=
          mul_le_mul_of_nonneg_left hs (div_nonneg (by linarith) hK.le)
      _ = 2 * bU := div_mul_cancel₀ _ hK.ne'
  have h3 := (abs_le.mp hhalf).1
  have h4 := (abs_le.mp (hns.trans h2)).2
  rw [inner_sub_right, h1]
  linarith

/-- The square bound `‖v + ε‖² ≤ (3/2) ‖v‖² + 3 ‖ε‖²`. -/
theorem stepGood_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v ε : E) :
    ‖v + ε‖ ^ 2 ≤ 3 / 2 * ‖v‖ ^ 2 + 3 * ‖ε‖ ^ 2 := by
  rw [norm_add_sq_real]
  nlinarith [real_inner_le_norm v ε, sq_nonneg (‖v‖ - 2 * ‖ε‖)]

/-- One good step of the count: Lemma "One step" (ii) with the pathwise bounds (P1) and (P2), for the potential
`A J(ξ) + ‖s - ū‖²/2`. -/
theorem stepGood : StepGoodSpec := by
  intro E _ _ P J gJ S ub xi0 vOp hP hF hV A k ξ s y a vh hA hk hk2 hy hs ha hG
  obtain ⟨ε, rfl⟩ : ∃ ε, vh = vOp a s + ε := ⟨vh - vOp a s, by abel⟩
  obtain ⟨hSF, hsU, -⟩ := hG
  have hK : 0 < P.K := by linarith [hP.K_ge]
  have hbU : 0 ≤ P.bU := hP.bU_nonneg
  have hc : 0 ≤ 2 * P.bU / P.K := div_nonneg (by linarith) hK.le
  have hclip := BcoDim.Lib.norm_clipBall_le_and_norm_sub_le E P.K (s + k • (vOp a s + ε)) ub
    (by linarith [hP.K_ge]) hF.ub_le
  have hmain := stepPot_main J gJ hF.upper hF.lower A k ub s ξ y (vOp a s + ε) _ hA hk hy hclip.2
  have hP1 := stepGood_p1 (a + gJ y) ub s P.bSF P.bU P.K hK hbU hs (hSF _ hF.half_mem) hsU
  have hsign : ∀ w ∈ S, ⟪(ℝ ∙ s)ᗮ.starProjection (a - -gJ y), w⟫ ≤ P.bSF + 2 * P.bU := by
    intro w hw
    rw [sub_neg_eq_add]
    exact stepGood_sign S P.K P.bSF P.bU hK hbU s (a + gJ y) hF.S_le hSF hsU w hw
  have hsg := hV.sign a s (-gJ y) (P.bSF + 2 * P.bU) ha hs hsign hP.sign
  rw [sub_neg_eq_add] at hsg
  have hX' : ⟪(ℝ ∙ s).starProjection (a + gJ y), (ℝ ∙ s).starProjection a⟫ ≤ 2 * P.bU / P.K * P.aAb :=
    (stepGood_inner_proj s (a + gJ y) a (2 * P.bU / P.K) hc hsU).trans
      (mul_le_mul_of_nonneg_left ha hc)
  have hlead := hV.lead a s ha hs
  have hsq := stepGood_sq (vOp a s) ε
  have hD : (0 : ℝ) ≤ (A + k) / 2 := by linarith
  have hD4 : (0 : ℝ) ≤ (A + k) / 4 := by linarith
  have m1 := mul_le_mul_of_nonneg_left hlead hk.le
  have m2 := mul_le_mul_of_nonneg_left hP1 hk.le
  have m3 := mul_le_mul_of_nonneg_left hsg hD
  have m4 := mul_le_mul_of_nonneg_left hX' hD
  have m5 : ((A + k) / 8 + k ^ 2 / 2) * ‖vOp a s + ε‖ ^ 2 ≤ (A + k) / 4 * ‖vOp a s + ε‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have m6 := mul_le_mul_of_nonneg_left hsq hD4
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left,
    real_inner_smul_right, add_sub_cancel_left, div_eq_mul_inv, real_inner_self_eq_norm_sq,
    real_inner_comm (gJ y) ε] at hmain m1 m2 m3 m4 ⊢
  linarith

end BcoDim.PRun
