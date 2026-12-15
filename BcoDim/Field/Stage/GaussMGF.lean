/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Read.ChiTail

@[expose] public section

/-!
# Moment generating function of a linear form and the centred chi-square bound

Under the standard Gaussian law `stdGaussian E` of a finite-dimensional real inner product space `E`:

* `integral_exp_inner_std_eq`: the law of `x ↦ ⟪v, x⟫` is the centred Gaussian of variance `‖v‖²`, so
  `E exp(t ⟪v, x⟫) = exp(t² ‖v‖² / 2)`;
* `integrable_exp_chi`: the centred chi-square `exp(u (‖x‖² - n))`, `n = dim E`, is integrable for `u < 1/2`;
* `integral_exp_chi_le`: its expectation is at most `exp(2 n u²)` for `0 ≤ u ≤ 1/4`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Stage

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

theorem integral_exp_inner_std_eq (v : E) (t : ℝ) :
    ∫ x, Real.exp (t * ⟪v, x⟫) ∂stdGaussian E = Real.exp (t ^ 2 * ‖v‖ ^ 2 / 2) := by
  let Lh : StrongDual ℝ E := innerSL ℝ v
  have hvar : ProbabilityTheory.variance Lh (stdGaussian E) = ‖v‖ ^ 2 := by
    rw [variance_dual_stdGaussian]
    simp only [Lh, innerSL_apply_norm]
  have hmap : (stdGaussian E).map Lh = gaussianReal 0 (‖v‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal Lh, integral_strongDual_stdGaussian, hvar]
  have hcont : Continuous fun y : ℝ => Real.exp (t * y) := by fun_prop
  have hint : ∫ x, Real.exp (t * ⟪v, x⟫) ∂stdGaussian E =
      ∫ y, Real.exp (t * y) ∂((stdGaussian E).map Lh) := by
    rw [integral_map Lh.continuous.aemeasurable hcont.aestronglyMeasurable]
    simp only [Lh, innerSL_apply_apply]
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := (‖v‖ ^ 2).toNNReal)) t
  simp only [mgf, id] at h
  rw [hint, hmap, h]
  congr 1
  rw [Real.coe_toNNReal (‖v‖ ^ 2) (sq_nonneg ‖v‖)]
  ring

theorem integrable_exp_chi (u : ℝ) (hu : u < 1 / 2) :
    Integrable (fun x : E => Real.exp (u * (‖x‖ ^ 2 - Module.finrank ℝ E))) (stdGaussian E) := by
  refine ((BcoDim.Persp.ReadAux.chiTail_integrable E hu).const_mul
    (Real.exp (-(u * Module.finrank ℝ E)))).congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

/-- The centred chi-square integral is the product of `exp (-u n)` and the chi-square moment generating function. -/
theorem gaussMGF_integral_chi {u : ℝ} (hu : u < 1 / 2) :
    ∫ x, Real.exp (u * (‖x‖ ^ 2 - Module.finrank ℝ E)) ∂stdGaussian E =
      Real.exp (-(u * Module.finrank ℝ E)) * ((1 - 2 * u) ^ (-(1 / 2 : ℝ))) ^ Module.finrank ℝ E := by
  have hfun : (fun x : E => Real.exp (u * (‖x‖ ^ 2 - Module.finrank ℝ E))) =
      fun x : E => Real.exp (-(u * Module.finrank ℝ E)) * Real.exp (u * ‖x‖ ^ 2) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun, integral_const_mul, BcoDim.Persp.ReadAux.chiTail_mgf E hu]

theorem integral_exp_chi_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 4) :
    ∫ x, Real.exp (u * (‖x‖ ^ 2 - Module.finrank ℝ E)) ∂stdGaussian E ≤
      Real.exp (2 * Module.finrank ℝ E * u ^ 2) := by
  have hq : 0 < 1 - 2 * u := by linarith
  have hd : 0 < 2 * (1 - 2 * u) := by linarith
  have hlog := BcoDim.Persp.ReadAux.chiTail_neg_log_le (u := 2 * u) (by linarith) (by linarith)
  have hquot : (2 * u) ^ 2 / (2 * (1 - 2 * u)) ≤ 4 * u ^ 2 := by
    rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg (sq_nonneg u) (by linarith : (0 : ℝ) ≤ 1 - 4 * u)]
  have hlin : Real.log (1 - 2 * u) * (-(1 / 2 : ℝ)) ≤ u + 2 * u ^ 2 := by
    linarith
  have hN : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  rw [gaussMGF_integral_chi (E := E) (by linarith : u < 1 / 2), Real.rpow_def_of_pos hq,
    ← Real.exp_natCast_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith [mul_le_mul_of_nonneg_left hlin hN]

end BcoDim.Stage
