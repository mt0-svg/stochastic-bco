/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import BcoDim.Vendor.AdversarialBco.Lemmas
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# The positive part of a Gaussian linear form

Under the standard Gaussian measure of a finite-dimensional real inner product space, the linear
form `⟪w, ·⟫` has law `N(0, ‖w‖²)`, and the mean of its positive part is `‖w‖/(2π)^{1/2}`
(half the mean absolute value `‖w‖ (2/π)^{1/2}`, since `max 0 x = (x + |x|)/2` and the mean is
`0`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma inner_fun_eq_innerSL (w : E) :
    (fun ξ : E => ⟪w, ξ⟫) = ⇑(innerSL ℝ w) :=
  funext fun ξ => (innerSL_apply_apply ℝ w ξ).symm

private lemma max_zero_eq_half_add_abs (x : ℝ) : max 0 x = (x + |x|) / 2 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h, abs_of_nonneg h]
    ring
  · rw [max_eq_left h, abs_of_nonpos h]
    ring

/-- The law of `⟪w, ·⟫` under the standard Gaussian measure is `N(0, ‖w‖²)`. -/
theorem map_inner_stdGaussian (w : E) :
    (stdGaussian E).map (fun ξ => ⟪w, ξ⟫) = gaussianReal 0 (‖w‖ ^ 2).toNNReal := by
  rw [inner_fun_eq_innerSL w, IsGaussian.map_eq_gaussianReal (innerSL ℝ w)]
  have hmean : (stdGaussian E)[⇑(innerSL ℝ w)] = 0 := integral_strongDual_stdGaussian _
  have hvar : Var[⇑(innerSL ℝ w); stdGaussian E] = ‖w‖ ^ 2 := by
    rw [variance_dual_stdGaussian, innerSL_apply_norm]
  rw [hmean, hvar]

/-- The mean of the positive part of `⟪w, ·⟫` under the standard Gaussian measure is
`‖w‖/(2π)^{1/2}`. -/
theorem integral_max_zero_inner_stdGaussian (w : E) :
    ∫ ξ, max 0 ⟪w, ξ⟫ ∂(stdGaussian E) = ‖w‖ / Real.sqrt (2 * Real.pi) := by
  have hφ : AEMeasurable (fun ξ : E => ⟪w, ξ⟫) (stdGaussian E) :=
    (by fun_prop : Measurable (fun ξ : E => ⟪w, ξ⟫)).aemeasurable
  have hfm : AEStronglyMeasurable (fun x : ℝ => max 0 x)
      ((stdGaussian E).map (fun ξ => ⟪w, ξ⟫)) :=
    (by fun_prop : Continuous (fun x : ℝ => max 0 x)).aestronglyMeasurable
  have h : ∫ y, max 0 y ∂((stdGaussian E).map (fun ξ => ⟪w, ξ⟫))
      = ∫ ξ, max 0 ⟪w, ξ⟫ ∂(stdGaussian E) := integral_map hφ hfm
  rw [← h, map_inner_stdGaussian]
  have hv : (((‖w‖ ^ 2).toNNReal : NNReal) : ℝ) = ‖w‖ ^ 2 :=
    Real.coe_toNNReal _ (by positivity)
  have hmem : MemLp (fun x : ℝ => x) 1 (gaussianReal 0 (‖w‖ ^ 2).toNNReal) := by
    have h1 := memLp_id_gaussianReal (μ := 0) (v := (‖w‖ ^ 2).toNNReal) 1
    rwa [ENNReal.coe_one] at h1
  have hid : Integrable (fun x : ℝ => x) (gaussianReal 0 (‖w‖ ^ 2).toNNReal) :=
    memLp_one_iff_integrable.1 hmem
  simp only [max_zero_eq_half_add_abs]
  rw [integral_div, integral_add hid hid.abs, integral_id_gaussianReal,
    BcoDim.Vendor.AdversarialBco.integral_abs_gaussianReal, hv]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hsq : 2 * ‖w‖ ^ 2 / Real.pi = (2 * ‖w‖ / Real.sqrt (2 * Real.pi)) ^ 2 := by
    rw [div_pow, mul_pow, hs]
    field_simp
  rw [zero_add, hsq, Real.sqrt_sq (by positivity)]
  ring

/-- The positive part of `⟪w, ·⟫` is integrable under the standard Gaussian measure. -/
theorem integrable_max_zero_inner_stdGaussian (w : E) :
    Integrable (fun ξ => max 0 ⟪w, ξ⟫) (stdGaussian E) := by
  have hf : Integrable (fun ξ : E => ⟪w, ξ⟫) (stdGaussian E) := by
    rw [inner_fun_eq_innerSL w]
    exact IsGaussian.integrable_dual _ _
  exact Integrable.congr hf.pos_part (Filter.Eventually.of_forall fun ξ => max_comm _ _)

end BcoDim.Lib
