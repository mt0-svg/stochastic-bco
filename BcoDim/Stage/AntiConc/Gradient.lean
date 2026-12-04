/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Gauss.Shift
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

/-!
# The gradient of a Gaussian smoothing in Stein form

For `φ` Lipschitz and `s > 0`, `f̂ = smoothed φ s` (`f̂ y = E φ(y + sW)`, Count/Defs.lean) has at every `y` the gradient
`steinGrad φ s y = s⁻¹ E[φ(y + sW) W]` (`hasGradientAt_smoothed`). The proof differentiates neither `φ` nor under the
integral: by the Cameron-Martin shift (Gauss/Shift.lean), with `v = h/s`,
`f̂(y + h) - f̂(y) - ⟪steinGrad φ s y, h⟫ = E[φ(y + sW) (e^{⟪v,W⟫ - ‖v‖²/2} - 1 - ⟪v,W⟫)]`, and
`0 ≤ e^t - 1 - t ≤ t² (1 + e^t)` (`exp_sub_one_sub_le`) bounds the bracket by `2‖v‖²(1 + ‖W‖)²(1 + e^{⟪v,W⟫ - ‖v‖²/2})`
when `‖v‖ ≤ 1` (`abs_shift_sub_le`); the factor `e^{⟪v,W⟫ - ‖v‖²/2}` is the density of the shift by `v`, so the
remainder is at most `18 A E(1 + ‖W‖)³ ‖h‖²/s²` (`smoothed_remainder_le`).
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped RealInnerProductSpace Topology

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim.Count

/-- `e^t - 1 - t ≤ t² (1 + e^t)` (and `0 ≤ e^t - 1 - t` by `Real.add_one_le_exp`). -/
theorem exp_sub_one_sub_le (t : ℝ) : Real.exp t - 1 - t ≤ t ^ 2 * (1 + Real.exp t) := by
  have he := Real.exp_pos t
  rcases le_or_gt |t| 1 with h | h
  · have h1 := Real.abs_exp_sub_one_sub_id_le h
    have h2 := le_abs_self (Real.exp t - 1 - t)
    nlinarith [mul_nonneg (sq_nonneg t) he.le]
  · rcases le_or_gt t 0 with ht | ht
    · have h1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht
      have h2 : 1 < -t := by rwa [abs_of_nonpos ht] at h
      nlinarith [mul_nonneg (sq_nonneg t) he.le]
    · have h2 : 1 < t := by rwa [abs_of_pos ht] at h
      nlinarith [mul_pos he (show (0 : ℝ) < t ^ 2 - 1 by nlinarith)]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `‖v‖ ≤ 1`: `|e^{⟪v,w⟫ - ‖v‖²/2} - 1 - ⟪v,w⟫| ≤ 2 ‖v‖² (1 + ‖w‖)² (1 + e^{⟪v,w⟫ - ‖v‖²/2})`. -/
theorem abs_shift_sub_le {v : E} (hv : ‖v‖ ≤ 1) (w : E) :
    |Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2) - 1 - ⟪v, w⟫| ≤
      2 * ‖v‖ ^ 2 * (1 + ‖w‖) ^ 2 * (1 + Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2)) := by
  have hlow : 0 ≤ Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2) - 1 - (⟪v, w⟫ - ‖v‖ ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2)]
  have hup := exp_sub_one_sub_le (⟪v, w⟫ - ‖v‖ ^ 2 / 2)
  have hV : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  have hab : |Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2) - 1 - ⟪v, w⟫| ≤
      (Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2) - 1 - (⟪v, w⟫ - ‖v‖ ^ 2 / 2)) + ‖v‖ ^ 2 / 2 := by
    rw [abs_le]; constructor <;> linarith
  have ha2 : ⟪v, w⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v w) 2
    rwa [sq_abs, mul_pow] at this
  have hv4 : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    nlinarith
  have ht2 : (⟪v, w⟫ - ‖v‖ ^ 2 / 2) ^ 2 ≤ ‖v‖ ^ 2 * (2 * ‖w‖ ^ 2 + 1 / 2) := by
    nlinarith [sq_nonneg (⟪v, w⟫ + ‖v‖ ^ 2 / 2)]
  set X := 1 + Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2) with hX
  have hX1 : 1 ≤ X := by rw [hX]; linarith [Real.exp_pos (⟪v, w⟫ - ‖v‖ ^ 2 / 2)]
  have hX0 : 0 ≤ X := by linarith
  have h4 := mul_le_mul_of_nonneg_right ht2 hX0
  have h7 : 0 ≤ ‖v‖ ^ 2 * X * ‖w‖ := mul_nonneg (mul_nonneg hV hX0) (norm_nonneg w)
  have h8 : 0 ≤ ‖v‖ ^ 2 * (X - 1) := mul_nonneg hV (by linarith)
  nlinarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The gradient of `smoothed φ s` in Stein form, `s⁻¹ E[φ(y + sW) W]`. -/
noncomputable def steinGrad (φ : E → ℝ) (s : ℝ) (y : E) : E :=
  s⁻¹ • ∫ w, φ (y + s • w) • w ∂stdGaussian E

/-- The remainder of the first-order expansion of `smoothed φ s` at `y`, for `‖h‖ ≤ s`. -/
theorem smoothed_remainder_le {φ : E → ℝ} {L s : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hs : 0 < s) (y h : E) (hh : ‖h‖ ≤ s) :
    |smoothed φ s (y + h) - smoothed φ s y - ⟪steinGrad φ s y, h⟫| ≤
      18 * ((|φ 0| + L) * (1 + ‖y‖) * (1 + |s|)) * (∫ w, (1 + ‖w‖) ^ 3 ∂stdGaussian E) / s ^ 2 * ‖h‖ ^ 2 := by
  have hA : 0 ≤ (|φ 0| + L) * (1 + ‖y‖) * (1 + |s|) := by positivity
  set A := (|φ 0| + L) * (1 + ‖y‖) * (1 + |s|) with hA_def
  set v : E := s⁻¹ • h with hv_def
  have hv : ‖v‖ ≤ 1 := by
    rw [hv_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs, mul_one]
    exact hh
  have hvn : ‖v‖ ^ 2 = ‖h‖ ^ 2 / s ^ 2 := by
    rw [hv_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, mul_pow, inv_pow, inv_mul_eq_div]
  -- integrability
  have hψ := integrable_comp_affine hL hφ y s
  have hshift : ∀ w : E, y + s • (w + v) = (y + h) + s • w := fun w => by
    rw [hv_def, smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]; abel
  have hI1 : Integrable (fun w => Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2) * φ (y + s • w)) (stdGaussian E) := by
    have h0 : Integrable (fun w => φ (y + s • (w + v))) (stdGaussian E) := by
      simp only [hshift]; exact integrable_comp_affine hL hφ (y + h) s
    exact (integrable_add_std_iff v (g := fun w => φ (y + s • w))).mp h0
  have hI3 : Integrable (fun w => φ (y + s • w) * ⟪v, w⟫) (stdGaussian E) := by
    refine ((integrable_comp_affine_smul hL hφ y s).const_inner v).congr
      (Eventually.of_forall fun w => ?_)
    simp only [inner_smul_right]
  have hI12 : Integrable (fun w => Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2) * φ (y + s • w) - φ (y + s • w))
      (stdGaussian E) := hI1.sub hψ
  -- the three terms
  have h1 : smoothed φ s (y + h) = ∫ w, Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2) * φ (y + s • w) ∂stdGaussian E := by
    have := integral_add_std v (fun w => φ (y + s • w))
    simp only [smul_eq_mul] at this
    rw [← this]
    unfold smoothed
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hshift]
  have h2 : ⟪steinGrad φ s y, h⟫ = ∫ w, φ (y + s • w) * ⟪v, w⟫ ∂stdGaussian E := by
    unfold steinGrad
    rw [real_inner_smul_left, real_inner_comm h,
      ← integral_inner (integrable_comp_affine_smul hL hφ y s) h, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hv_def, inner_smul_right, real_inner_smul_left]
    ring
  have hsm : smoothed φ s y = ∫ w, φ (y + s • w) ∂stdGaussian E := rfl
  have hR : smoothed φ s (y + h) - smoothed φ s y - ⟪steinGrad φ s y, h⟫ =
      ∫ w, φ (y + s • w) * (Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2) - 1 - ⟪v, w⟫) ∂stdGaussian E := by
    rw [h1, h2, hsm, ← integral_sub hI1 hψ, ← integral_sub hI12 hI3]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    ring
  -- the bound
  have hpow3 := integrable_one_add_norm_pow (E := E) 3
  have hshq : Integrable (fun w : E => (1 + ‖w + v‖) ^ 3) (stdGaussian E) := by
    refine integrable_of_norm_le_poly (by fun_prop) 8 3 fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : 1 + ‖w + v‖ ≤ 2 * (1 + ‖w‖) := by
      have := norm_add_le w v
      nlinarith [norm_nonneg w]
    calc (1 + ‖w + v‖) ^ 3 ≤ (2 * (1 + ‖w‖)) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
      _ = 8 * (1 + ‖w‖) ^ 3 := by ring
  have hex : Integrable (fun w : E => Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2) * (1 + ‖w‖) ^ 3) (stdGaussian E) :=
    (integrable_add_std_iff v (g := fun w : E => (1 + ‖w‖) ^ 3)).mp hshq
  have hG : Integrable (fun w : E => 2 * ‖v‖ ^ 2 * A *
      ((1 + ‖w‖) ^ 3 + Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2) * (1 + ‖w‖) ^ 3)) (stdGaussian E) :=
    (hpow3.add hex).const_mul _
  have hpt : ∀ w : E, ‖φ (y + s • w) * (Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2) - 1 - ⟪v, w⟫)‖ ≤
      2 * ‖v‖ ^ 2 * A * ((1 + ‖w‖) ^ 3 + Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2) * (1 + ‖w‖) ^ 3) := by
    intro w
    rw [Real.norm_eq_abs, abs_mul]
    have e1 : |φ (y + s • w)| ≤ A * (1 + ‖w‖) := abs_comp_affine_le hL hφ y s w
    have e2 := abs_shift_sub_le hv w
    calc |φ (y + s • w)| * |Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2) - 1 - ⟪v, w⟫|
        ≤ (A * (1 + ‖w‖)) * (2 * ‖v‖ ^ 2 * (1 + ‖w‖) ^ 2 * (1 + Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2))) :=
          mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hle := norm_integral_le_of_norm_le hG (Eventually.of_forall hpt)
  rw [Real.norm_eq_abs] at hle
  have hint : ∫ w : E, 2 * ‖v‖ ^ 2 * A *
      ((1 + ‖w‖) ^ 3 + Real.exp (⟪v, w⟫ - ‖v‖ ^ 2 / 2) * (1 + ‖w‖) ^ 3) ∂stdGaussian E =
      2 * ‖v‖ ^ 2 * A * ((∫ w : E, (1 + ‖w‖) ^ 3 ∂stdGaussian E) +
        ∫ w : E, (1 + ‖w + v‖) ^ 3 ∂stdGaussian E) := by
    rw [integral_const_mul, integral_add hpow3 hex]
    congr 2
    have := integral_add_std v (fun w : E => (1 + ‖w‖) ^ 3)
    simp only [smul_eq_mul] at this
    exact this.symm
  have hQ8 : ∫ w : E, (1 + ‖w + v‖) ^ 3 ∂stdGaussian E ≤ 8 * ∫ w : E, (1 + ‖w‖) ^ 3 ∂stdGaussian E := by
    rw [← integral_const_mul]
    refine integral_mono hshq (hpow3.const_mul 8) fun w => ?_
    have : 1 + ‖w + v‖ ≤ 2 * (1 + ‖w‖) := by
      have := norm_add_le w v
      nlinarith [norm_nonneg w]
    calc (1 + ‖w + v‖) ^ 3 ≤ (2 * (1 + ‖w‖)) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
      _ = 8 * (1 + ‖w‖) ^ 3 := by ring
  have hQ0 : 0 ≤ ∫ w : E, (1 + ‖w‖) ^ 3 ∂stdGaussian E := integral_nonneg fun w => by positivity
  rw [hR]
  rw [hint] at hle
  have hc : 0 ≤ 2 * ‖v‖ ^ 2 * A := by positivity
  have h9 := mul_le_mul_of_nonneg_left (add_le_add_left hQ8 (∫ w : E, (1 + ‖w‖) ^ 3 ∂stdGaussian E)) hc
  have e : 2 * ‖v‖ ^ 2 * A * ((∫ w : E, (1 + ‖w‖) ^ 3 ∂stdGaussian E) +
      8 * ∫ w : E, (1 + ‖w‖) ^ 3 ∂stdGaussian E) =
      18 * A * (∫ w, (1 + ‖w‖) ^ 3 ∂stdGaussian E) / s ^ 2 * ‖h‖ ^ 2 := by
    rw [hvn]; field_simp; ring
  linarith

/-- `smoothed φ s` has the gradient `steinGrad φ s y` at every `y`. -/
theorem hasGradientAt_smoothed {φ : E → ℝ} {L s : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hs : 0 < s) (y : E) : HasGradientAt (smoothed φ s) (steinGrad φ s y) y := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (IsBigO.of_bound (18 * ((|φ 0| + L) * (1 + ‖y‖) * (1 + |s|)) *
    (∫ w, (1 + ‖w‖) ^ 3 ∂stdGaussian E) / s ^ 2) ?_).trans_isLittleO
    (isLittleO_norm_pow_id (by norm_num : 1 < 2))
  filter_upwards [Metric.closedBall_mem_nhds (0 : E) hs] with h hh
  rw [Metric.mem_closedBall, dist_zero_right] at hh
  rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, norm_pow, norm_norm]
  exact smoothed_remainder_le hL hφ hs y h hh

end BcoDim.Stage
