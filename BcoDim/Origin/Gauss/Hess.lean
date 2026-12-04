/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Origin.Spec.Gauss
public import BcoDim.Lib.Probability.Gaussian.HalfNormal

/-!
# The Gaussian smoothing has a Lipschitz gradient, hence a quadratic upper bound

Proves `SteinGradLipSpec` (HESS, global part) and `SmoothUpperSpec` of `BcoDim.Origin.Spec.Gauss`. For an
`L`-Lipschitz `φ` and a scale `s > 0`, the gradient `steinGrad φ s` of the smoothing is `L (2/π)^{1/2}/s`-Lipschitz:
`s ‖∇F_s x - ∇F_s y‖² = ⟪∇F_s x - ∇F_s y, E[(φ(x + sW) - φ(y + sW)) W]⟫` and `E|⟪u, W⟫| = (2/π)^{1/2} ‖u‖`.
The quadratic upper bound is the descent lemma for a function with a Lipschitz gradient, applied to the smoothing.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Origin

open BcoDim.Count BcoDim.Stage

section Descent

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The descent lemma: if `f` has the gradient `g z` at every `z` and `g` is `β`-Lipschitz, then
`f y ≤ f x + ⟪g x, y - x⟫ + (β / 2) ‖y - x‖²`. -/
private lemma descent_of_lipschitz_grad {f : E → ℝ} {g : E → E} {β : ℝ} (hgrad : ∀ z, HasGradientAt f (g z) z)
    (hlip : ∀ z w, ‖g z - g w‖ ≤ β * ‖z - w‖) (x y : E) :
    f y ≤ f x + ⟪g x, y - x⟫ + β / 2 * ‖y - x‖ ^ 2 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := by
    intro t
    have h := ((hasDerivAt_id' t).smul_const (y - x)).const_add x
    rwa [one_smul] at h
  have hfl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • (y - x))) ⟪g (x + t • (y - x)), y - x⟫ t := by
    intro t
    have h1 : HasFDerivAt f (InnerProductSpace.toDual ℝ E (g (x + t • (y - x)))) (x + t • (y - x)) :=
      (hgrad (x + t • (y - x))).hasFDerivAt
    exact h1.comp_hasDerivAt t (hline t)
  let h : ℝ → ℝ := fun t => f (x + t • (y - x)) - t * ⟪g x, y - x⟫ - β / 2 * ‖y - x‖ ^ 2 * t ^ 2
  have hderiv : ∀ t : ℝ,
      HasDerivAt h (⟪g (x + t • (y - x)), y - x⟫ - ⟪g x, y - x⟫ - β * ‖y - x‖ ^ 2 * t) t := by
    intro t
    have h2 := ((hfl t).sub ((hasDerivAt_id' t).mul_const ⟪g x, y - x⟫)).sub
      ((hasDerivAt_pow 2 t).const_mul (β / 2 * ‖y - x‖ ^ 2))
    refine h2.congr_deriv ?_
    norm_num
    ring
  have hcont : ContinuousOn h (Set.Icc 0 1) := fun t _ => (hderiv t).continuousAt.continuousWithinAt
  have hanti : AntitoneOn h (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hcont
      (fun t _ => (hderiv t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := ht.1
    have hA : ‖g (x + t • (y - x)) - g x‖ ≤ β * (t * ‖y - x‖) := by
      have h1 := hlip (x + t • (y - x)) x
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le] at h1
    have hB : ⟪g (x + t • (y - x)) - g x, y - x⟫ ≤ ‖g (x + t • (y - x)) - g x‖ * ‖y - x‖ :=
      real_inner_le_norm _ _
    have hC : ‖g (x + t • (y - x)) - g x‖ * ‖y - x‖ ≤ β * (t * ‖y - x‖) * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    rw [inner_sub_left] at hB
    linarith
  have hmono : h 1 ≤ h 0 :=
    hanti (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) zero_le_one
  have e1 : x + (1 : ℝ) • (y - x) = y := by rw [one_smul, add_sub_cancel]
  have e0 : x + (0 : ℝ) • (y - x) = x := by rw [zero_smul, add_zero]
  simp only [h, e1, e0] at hmono
  linarith

end Descent

section AbsInner

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma abs_eq_max_zero_add (t : ℝ) : |t| = max 0 t + max 0 (-t) := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    ring
  · rw [abs_of_nonpos h, max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
    ring

private lemma abs_inner_eq_max (d w : E) : |⟪d, w⟫| = max 0 ⟪d, w⟫ + max 0 ⟪-d, w⟫ := by
  rw [inner_neg_left]
  exact abs_eq_max_zero_add _

end AbsInner

section Gauss

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

private lemma integrable_abs_inner_stdGaussian (d : E) :
    Integrable (fun w : E => |⟪d, w⟫|) (stdGaussian E) := by
  simp only [abs_inner_eq_max d]
  exact (BcoDim.Lib.integrable_max_zero_inner_stdGaussian d).add (BcoDim.Lib.integrable_max_zero_inner_stdGaussian (-d))

/-- The mean of `|⟪d, W⟫|` under the standard Gaussian measure is `‖d‖ (2/π)^{1/2}`. -/
private lemma integral_abs_inner_stdGaussian (d : E) :
    ∫ w, |⟪d, w⟫| ∂(stdGaussian E) = ‖d‖ * Real.sqrt (2 / Real.pi) := by
  have hpos : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (2 / Real.pi) = 2 / Real.sqrt (2 * Real.pi) := by
    rw [eq_div_iff hpos.ne', ← Real.sqrt_mul (show (0 : ℝ) ≤ 2 / Real.pi by positivity) (2 * Real.pi)]
    rw [show (2 : ℝ) / Real.pi * (2 * Real.pi) = 2 ^ 2 by
      rw [div_mul_eq_mul_div, div_eq_iff Real.pi_ne_zero]
      ring]
    exact Real.sqrt_sq (by norm_num)
  simp only [abs_inner_eq_max d]
  rw [integral_add (BcoDim.Lib.integrable_max_zero_inner_stdGaussian d) (BcoDim.Lib.integrable_max_zero_inner_stdGaussian (-d)),
    BcoDim.Lib.integral_max_zero_inner_stdGaussian d, BcoDim.Lib.integral_max_zero_inner_stdGaussian (-d), norm_neg,
    hsq]
  ring

/-- The Gaussian average of `(φ(x + sW) - φ(y + sW)) W` is `s` times the difference of the gradients. -/
private lemma smul_steinGrad_sub_eq {φ : E → ℝ} {L s : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hs : 0 < s) (x y : E) :
    s • (steinGrad φ s x - steinGrad φ s y) =
      ∫ w, (φ (x + s • w) - φ (y + s • w)) • w ∂(stdGaussian E) := by
  unfold steinGrad
  simp only [sub_smul, smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [integral_sub (integrable_comp_affine_smul hL hφ x s) (integrable_comp_affine_smul hL hφ y s)]

/-- HESS, global part: the gradient of the smoothing of an `L`-Lipschitz function at the scale `s > 0` is
`L (2/π)^{1/2}/s`-Lipschitz. -/
theorem norm_steinGrad_sub_le : SteinGradLipSpec := by
  intro E _ _ _ _ _ φ L s hL hs hφ x y
  have hs_d := smul_steinGrad_sub_eq hL hφ hs x y
  generalize hd : steinGrad φ s x - steinGrad φ s y = d at hs_d ⊢
  have hF : Integrable (fun w : E => (φ (x + s • w) - φ (y + s • w)) • w) (stdGaussian E) := by
    simp only [sub_smul]
    exact (integrable_comp_affine_smul hL hφ x s).sub (integrable_comp_affine_smul hL hφ y s)
  have hkey : s * ‖d‖ ^ 2 = ∫ w, (φ (x + s • w) - φ (y + s • w)) * ⟪d, w⟫ ∂(stdGaussian E) := by
    calc s * ‖d‖ ^ 2 = ⟪d, s • d⟫ := by rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      _ = ⟪d, ∫ w, (φ (x + s • w) - φ (y + s • w)) • w ∂(stdGaussian E)⟫ := by rw [hs_d]
      _ = ∫ w, ⟪d, (φ (x + s • w) - φ (y + s • w)) • w⟫ ∂(stdGaussian E) := (integral_inner hF d).symm
      _ = ∫ w, (φ (x + s • w) - φ (y + s • w)) * ⟪d, w⟫ ∂(stdGaussian E) := by
        simp only [real_inner_smul_right]
  have hI : Integrable (fun w : E => (φ (x + s • w) - φ (y + s • w)) * ⟪d, w⟫) (stdGaussian E) :=
    (hF.const_inner d).congr (Filter.Eventually.of_forall fun w => by simp only [real_inner_smul_right])
  have hJ : Integrable (fun w : E => L * ‖x - y‖ * |⟪d, w⟫|) (stdGaussian E) :=
    (integrable_abs_inner_stdGaussian d).const_mul _
  have hpt : ∀ w : E, (φ (x + s • w) - φ (y + s • w)) * ⟪d, w⟫ ≤ L * ‖x - y‖ * |⟪d, w⟫| := by
    intro w
    have h1 : |φ (x + s • w) - φ (y + s • w)| ≤ L * ‖x - y‖ := by
      have h0 := hφ (x + s • w) (y + s • w)
      rwa [add_sub_add_right_eq_sub] at h0
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hbound : ∫ w, (φ (x + s • w) - φ (y + s • w)) * ⟪d, w⟫ ∂(stdGaussian E) ≤
      L * ‖x - y‖ * ∫ w, |⟪d, w⟫| ∂(stdGaussian E) := by
    rw [← integral_const_mul]
    exact integral_mono hI hJ (fun w => hpt w)
  have hmain : ‖d‖ * s ≤ L * Real.sqrt (2 / Real.pi) * ‖x - y‖ := by
    have h2 : s * ‖d‖ ^ 2 ≤ L * ‖x - y‖ * (‖d‖ * Real.sqrt (2 / Real.pi)) := by
      rw [hkey, ← integral_abs_inner_stdGaussian d]
      exact hbound
    rcases (norm_nonneg d).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact mul_nonneg (mul_nonneg hL (Real.sqrt_nonneg _)) (norm_nonneg _)
    · refine le_of_mul_le_mul_left ?_ hpos
      nlinarith [h2]
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  exact hmain

/-- The smoothing of an `L`-Lipschitz function at the scale `s > 0` lies below its tangent plus
`(β/2) ‖y - x‖²`, `β = L (2/π)^{1/2}/s`. -/
theorem smoothed_le_add_inner_add_sq : SmoothUpperSpec := by
  intro E _ _ _ _ _ φ L s hL hs hφ x y
  exact descent_of_lipschitz_grad (f := smoothed φ s) (g := steinGrad φ s)
    (β := L * Real.sqrt (2 / Real.pi) / s) (fun z => hasGradientAt_smoothed hL hφ hs z)
    (fun z w => norm_steinGrad_sub_le E φ L s hL hs hφ z w) x y

end Gauss

end BcoDim.Origin
