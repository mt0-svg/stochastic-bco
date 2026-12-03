/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
Ported from adversarial-bco, https://github.com/mt0-svg/adversarial-bco, commit 12ea203c8d15d60c1bd81ac7d4e89d227705ea24, file AdversarialBco/Poly/Df2SIFactsCore.lean.
-/
module

public import BcoDim.Vendor.AdversarialBco.Poly.Df2SIFactsTools

@[expose] public section

/-!
# The smoothness and lower-bound facts on the generic surrogate

For `e` convex and `K`-Lipschitz with `K = 8/ε`, `A S` inverse to each other with `|v| ≤ (2σ²)^{1/2} |S v|`, and the
facts of the parameters:
* the smoothness bound in quadratic form (item X4): `λ² |S(x - y)|² ≤ 1/L` gives
  `s''(x)(v, v) ≤ 2 s''(y)(v, v) + δ |S v|²`, from `surr_sc` and the tail of the shift;
* the lower bound (item X3): `E e(μ + A g) - s(μ) ≤ (2/λ) E s''(μ)(A g, A g) + 2 δ d/λ`, from `surr_mean` at
  `ρ² = (2 - λ)/λ`, Taylor at `μ` with the smoothness bound near `μ` and the bound of `s''` off it.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

namespace BcoDim.Vendor.AdversarialBco.Poly.SIF

variable {d : ℕ}

/-- The second derivative of a convex `C²` function is nonnegative on the diagonal. -/
theorem hess_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) (hc : ConvexOn ℝ Set.univ f)
    (z v : EuclideanSpace ℝ (Fin d)) : 0 ≤ fderiv ℝ (fderiv ℝ f) z v v := by
  have h := (Layer2.gradM_hessM f z (WithLp.ofLp v)).2
  rw [WithLp.toLp_ofLp] at h
  rw [← h]
  exact Layer2.sq_nonneg_of_psd (Layer2.hess_psd f hf hc z) _

/-- `E ‖g‖² = d`. -/
theorem integral_norm_sq :
    ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = d := by
  have h := integral_sq_mulVec (d := d) 1 1
  simp only [Matrix.one_mulVec, Matrix.transpose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin,
    Layer2.sq_one] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show ‖g‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, dotProduct]
  simp only [pow_two]

end BcoDim.Vendor.AdversarialBco.Poly.SIF
