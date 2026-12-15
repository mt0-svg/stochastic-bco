/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.Spec.Step
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# One step of the count of the perspective run: the two step inequalities

`stepPot` proves item (i) of `BcoDim.PRun.Spec.Step` (`StepPotSpec`): the one-step bound of the potential
`A (J ξ - J ub) + |s - ub|² / 2`. `stepPotCrude` proves item (iii) (`StepPotCrudeSpec`), its crude form under
`k² ≤ (A + k) / 4`. Both use the two first-order inequalities of `J` (smoothness at `y` towards `y + vh / 2`,
convexity at `y` towards `ξ` and `ub`), the centre identity `(A + k) y = A ξ + k s` and the projection inequality
`‖sp - ub‖ ≤ ‖s + k vh - ub‖`, by inner product algebra. The part common to both is `stepPot_main`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.PRun

/-- Item (i) on an arbitrary real inner product space: the one-step bound of the potential. -/
theorem stepPot_main {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : E → ℝ) (gJ : E → E)
    (h1 : ∀ x x' : E, J x' ≤ J x + ⟪gJ x, x' - x⟫ + 1 / 2 * ‖x' - x‖ ^ 2)
    (h2 : ∀ x x' : E, J x + ⟪gJ x, x' - x⟫ ≤ J x')
    (A k : ℝ) (ub s ξ y vh sp : E) (hA : 0 < A) (hk : 0 < k) (hy : (A + k) • y = A • ξ + k • s)
    (hsp : ‖sp - ub‖ ≤ ‖s + k • vh - ub‖) :
    (A + k) * (J (y + (1 / 2 : ℝ) • vh) - J ub) + 1 / 2 * ‖sp - ub‖ ^ 2 -
        (A * (J ξ - J ub) + 1 / 2 * ‖s - ub‖ ^ 2) ≤
      k * ⟪-gJ y - vh, ub - s⟫ - (A + k) / 2 * ⟪-gJ y, vh⟫ + ((A + k) / 8 + k ^ 2 / 2) * ‖vh‖ ^ 2 := by
  -- smoothness at y towards y + vh / 2
  have hhalf : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have F1 : J (y + (1 / 2 : ℝ) • vh) ≤ J y + 1 / 2 * ⟪gJ y, vh⟫ + 1 / 8 * ‖vh‖ ^ 2 := by
    have h := h1 y (y + (1 / 2 : ℝ) • vh)
    have e : y + (1 / 2 : ℝ) • vh - y = (1 / 2 : ℝ) • vh := by abel
    rw [e, real_inner_smul_right, norm_smul, hhalf] at h
    linarith [h]
  -- convexity at y towards ξ and ub, weighted by A and k
  have hv : A • (ξ - y) + k • (ub - y) = k • (ub - s) := by
    have hy' : A • y + k • y = A • ξ + k • s := by
      rw [← add_smul]
      exact hy
    calc A • (ξ - y) + k • (ub - y) = (A • ξ + k • ub) - (A • y + k • y) := by
          simp only [smul_sub]
          abel
      _ = (A • ξ + k • ub) - (A • ξ + k • s) := by rw [hy']
      _ = k • (ub - s) := by
          simp only [smul_sub]
          abel
  have hinner : A * ⟪gJ y, ξ - y⟫ + k * ⟪gJ y, ub - y⟫ = k * ⟪gJ y, ub - s⟫ := by
    rw [← real_inner_smul_right (gJ y) (ξ - y) A, ← real_inner_smul_right (gJ y) (ub - y) k,
      ← inner_add_right, hv, real_inner_smul_right]
  have C1 : J y + ⟪gJ y, ξ - y⟫ ≤ J ξ := h2 y ξ
  have C2 : J y + ⟪gJ y, ub - y⟫ ≤ J ub := h2 y ub
  have F2 : (A + k) * J y ≤ A * J ξ + k * J ub - k * ⟪gJ y, ub - s⟫ := by
    have e1 := mul_le_mul_of_nonneg_left C1 hA.le
    have e2 := mul_le_mul_of_nonneg_left C2 hk.le
    linarith [e1, e2, hinner]
  -- the projection inequality, squared
  have F3 : ‖sp - ub‖ ^ 2 ≤ ‖ub - s‖ ^ 2 - 2 * (k * ⟪vh, ub - s⟫) + k ^ 2 * ‖vh‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hsp 2
    have e : s + k • vh - ub = k • vh - (ub - s) := by abel
    rw [e, norm_sub_sq_real (k • vh) (ub - s), real_inner_smul_left, norm_smul,
      Real.norm_of_nonneg hk.le, mul_pow] at hsq
    linarith [hsq]
  rw [inner_sub_left, inner_neg_left, inner_neg_left, norm_sub_rev s ub]
  have hA' : (0 : ℝ) ≤ A + k := by linarith
  linarith [mul_le_mul_of_nonneg_left F1 hA', F2, F3]

/-- Item (i) of the step lemma: the one-step bound of the potential. -/
theorem stepPot : StepPotSpec := by
  intro E iN iI J gJ h1 h2 A k ub s ξ y vh sp hA hk hy hsp
  exact stepPot_main J gJ h1 h2 A k ub s ξ y vh sp hA hk hy hsp

/-- Item (iii) of the step lemma: the crude bound, for `k² ≤ (A + k)/4`. -/
theorem stepPotCrude : StepPotCrudeSpec := by
  intro E iN iI J gJ h1 h2 A k ub s ξ y vh sp hA hk hk2 hy hsp
  have hmain := stepPot_main J gJ h1 h2 A k ub s ξ y vh sp hA hk hy hsp
  -- the cross term, Cauchy and Schwarz with the factor k
  have hCS : ⟪-gJ y - vh, ub - s⟫ ≤ ‖-gJ y - vh‖ * ‖ub - s‖ := real_inner_le_norm _ _
  have hC : k * ⟪-gJ y - vh, ub - s⟫ ≤ k * (‖-gJ y - vh‖ * ‖ub - s‖) :=
    mul_le_mul_of_nonneg_left hCS hk.le
  -- the quadratic term, using k² ≤ (A + k)/4
  have hQ : ((A + k) / 8 + k ^ 2 / 2) * ‖vh‖ ^ 2 ≤ (A + k) / 4 * ‖vh‖ ^ 2 := by
    have h8 : (A + k) / 8 + k ^ 2 / 2 ≤ (A + k) / 4 := by linarith
    exact mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
  -- completing the square in the force
  have hSq : -(A + k) / 2 * ⟪-gJ y, vh⟫ + (A + k) / 4 * ‖vh‖ ^ 2 ≤ (A + k) / 4 * ‖vh - -gJ y‖ ^ 2 := by
    have e := norm_sub_sq_real vh (-gJ y)
    have c := real_inner_comm (-gJ y) vh
    have h4 : (0 : ℝ) ≤ (A + k) / 4 := by linarith
    rw [e, c]
    linarith [mul_nonneg h4 (sq_nonneg ‖-gJ y‖)]
  linarith [hmain, hC, hQ, hSq]

end BcoDim.PRun
