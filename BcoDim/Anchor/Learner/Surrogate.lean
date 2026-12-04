/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.Gauss
public import BcoDim.Vendor.AdversarialBco.Poly.Df2SIFactsSurr

@[expose] public section

/-!
# The surrogate of a cloud: the surrogate lemma (items (b), (c), (d), (g)) and the mean derivatives

The surrogate lemma of Lattimore and György (arXiv 2302.05371) for the surrogate `s = df2Surr e μ A λ` of
`BcoDim.Vendor.AdversarialBco.Poly` at the law `p = N(μ, A Aᵀ)`, with `S` the inverse of `A` and `Z = μ + β A g'`,
`β² = (2 - λ)/λ`:

* (b) `E s(Z) = E e(μ + A g)` (`surr_mean_beta`, from `BcoDim.Vendor.AdversarialBco.Poly.SIF.surr_mean`);
* (c) `E s'(Z) v = E[e(μ + A h) ⟪h, S v⟫]` (`surr_grad_mean`);
* (d) `E s''(Z)(w, v) = λ E[e(μ + A h)(⟪h, S v⟫ ⟪h, S w⟫ - ⟪S v, S w⟫)]` (`surr_hess_mean`);
* (g) `E s'(Z)(Z - μ) = (2 - λ) E[e(μ + A h)(‖h‖² - d)]` (`surr_grad_radial_mean`), which is
  `β² E tr(Σ s''(Z)) = λ β² tr M`.

Each is the Stein form of `BcoDim.Vendor.AdversarialBco.Poly.lemmaUBPrime_holds` at the point `Z`, where
`(1 - λ)(μ + A g) + λ Z = μ + A((1 - λ) g + λ β g')`, followed by a merge identity of `Learner/Gauss.lean`.
The cloud's mean gradient and Hessian of `Anchor/Defs.lean` are read through the same integrals
(`inner_cloudGrad`, `inner_cloudHess`).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

open BcoDim.Lib.Bandit

namespace BcoDim.Anchor

open BcoDim.Vendor.AdversarialBco.Poly BcoDim.Vendor.AdversarialBco.Poly.SIF

variable {d : ℕ}

/-! ## The inflation `β` -/

/-- `β = ((2 - λ)/λ)^{1/2}`, the inflation of the surrogate's law `q = N(μ, β² Σ)`. -/
noncomputable def betaS (lam : ℝ) : ℝ := √((2 - lam) / lam)

theorem betaS_nonneg (lam : ℝ) : 0 ≤ betaS lam := Real.sqrt_nonneg _

theorem betaS_sq {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : betaS lam ^ 2 = (2 - lam) / lam :=
  Real.sq_sqrt (div_nonneg (by linarith) h0.le)

theorem merge_coef {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    (1 - lam) ^ 2 + (lam * betaS lam) ^ 2 = 1 := by
  rw [mul_pow, betaS_sq h0 h1]
  field_simp
  ring

theorem abs_one_sub_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : |1 - lam| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith

theorem merge_point (μ : Euc d) (A : L d) (lam b : ℝ) (g g' : Euc d) :
    (1 - lam) • (μ + A g) + lam • (μ + b • A g') = μ + A ((1 - lam) • g + (lam * b) • g') := by
  simp only [map_add, map_smul, smul_add, smul_smul]
  module

/-- Linear growth of a Lipschitz function read through an affine map. -/
theorem lip_comp_growth {e : Euc d → ℝ} {K : ℝ≥0} (he : LipschitzWith K e) (μ : Euc d) (A : L d)
    (x : Euc d) : |e (μ + A x)| ≤ ((|e 0| + K) * (1 + ‖μ‖ + ‖A‖)) * (1 + ‖x‖) := by
  have h := lip_growth e K he (μ + A x)
  have h1 : ‖μ + A x‖ ≤ ‖μ‖ + ‖A‖ * ‖x‖ := (norm_add_le _ _).trans (by gcongr; exact A.le_opNorm x)
  have hK : (0 : ℝ) ≤ |e 0| + K := by positivity
  have n1 := norm_nonneg μ
  have n2 := norm_nonneg A
  have n3 := norm_nonneg x
  have h2 : 1 + ‖μ + A x‖ ≤ (1 + ‖μ‖ + ‖A‖) * (1 + ‖x‖) := by nlinarith
  calc |e (μ + A x)| ≤ (|e 0| + K) * (1 + ‖μ + A x‖) := h
    _ ≤ (|e 0| + K) * ((1 + ‖μ‖ + ‖A‖) * (1 + ‖x‖)) := by gcongr
    _ = _ := by ring

theorem continuous_comp_affine {e : Euc d → ℝ} {K : ℝ≥0} (he : LipschitzWith K e) (μ : Euc d) (A : L d) :
    Continuous fun x => e (μ + A x) :=
  he.continuous.comp (continuous_const.add A.continuous)

/-! ## The derivatives of the surrogate in Stein form -/

variable {e : Euc d → ℝ} {K : ℝ≥0} {A S : L d} {lam : ℝ}

/-- `s'(z) v = (1 - λ)⁻¹ E[e((1 - λ)(μ + A g) + λ z) ⟪g, S v⟫]`. -/
theorem surr_fderiv_eq (he : LipschitzWith K e) (μ : Euc d) (hAS : ∀ x, A (S x) = x)
    (hSA : ∀ x, S (A x) = x) (h0 : 0 < lam) (h1 : lam < 1) (z v : Euc d) :
    fderiv ℝ (df2Surr e μ A lam) z v =
      (1 - lam)⁻¹ * ∫ g, e ((1 - lam) • (μ + A g) + lam • z) * ⟪g, S v⟫ ∂(gam d) := by
  have h := ((lemmaUBPrime_holds d e μ A _ lam _ h0 h1
    he.continuous.measurable (lip_growth e K he) (pm_of_inv A S hAS hSA)).2 z v v).1
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have h1l : (1 - lam) ≠ 0 := by linarith
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, map_smul, hSA,
    real_inner_smul_left]
  field_simp

/-- `s''(z)(w, v) = λ (1 - λ)⁻² E[e((1 - λ)(μ + A g) + λ z)(⟪g, S v⟫ ⟪g, S w⟫ - ⟪S v, S w⟫)]`. -/
theorem surr_hess_eq' (he : LipschitzWith K e) (μ : Euc d) (hAS : ∀ x, A (S x) = x)
    (hSA : ∀ x, S (A x) = x) (h0 : 0 < lam) (h1 : lam < 1) (z w v : Euc d) :
    fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) z w v =
      lam * ((1 - lam) ^ 2)⁻¹ *
        ∫ g, e ((1 - lam) • (μ + A g) + lam • z) * (⟪g, S v⟫ * ⟪g, S w⟫ - ⟪S v, S w⟫) ∂(gam d) := by
  rw [surr_hess_eq e K he μ A S hAS hSA lam h0 h1 z w v, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  dsimp only
  rw [← surr_point]
  simp only [real_inner_smul_left, real_inner_smul_right]
  rw [← inv_pow]
  ring

/-! ## The surrogate lemma, items (b), (c), (d), (g) -/

/-- Item (b) of the surrogate lemma: `E s(μ + β A g') = E e(μ + A g)`. -/
theorem surr_mean_beta (he : LipschitzWith K e) (μ : Euc d) (A : L d) (h0 : 0 < lam) (h1 : lam < 1) :
    ∫ g', df2Surr e μ A lam (μ + betaS lam • A g') ∂(gam d) = ∫ g, e (μ + A g) ∂(gam d) :=
  surr_mean e K he μ A lam (betaS lam) h0 h1 (betaS_nonneg lam)
    (by rw [betaS_sq h0 h1]; field_simp; ring)

/-- Item (c) of the surrogate lemma: `E s'(μ + β A g') v = E[e(μ + A h) ⟪h, S v⟫]`. -/
theorem surr_grad_mean (he : LipschitzWith K e) (μ : Euc d) (hAS : ∀ x, A (S x) = x)
    (hSA : ∀ x, S (A x) = x) (h0 : 0 < lam) (h1 : lam < 1) (v : Euc d) :
    ∫ g', fderiv ℝ (df2Surr e μ A lam) (μ + betaS lam • A g') v ∂(gam d) =
      ∫ h, e (μ + A h) * ⟪h, S v⟫ ∂(gam d) := by
  have h1l : (1 - lam) ≠ 0 := by linarith
  have hb0 : 0 ≤ lam * betaS lam := mul_nonneg h0.le (betaS_nonneg lam)
  have key := integral_merge_one (abs_one_sub_le h0 h1) hb0 (merge_coef h0 h1)
    (continuous_comp_affine he μ A) (lip_comp_growth he μ A) (S v)
  simp_rw [surr_fderiv_eq he μ hAS hSA h0 h1, merge_point]
  rw [integral_const_mul, key, ← mul_assoc, inv_mul_cancel₀ h1l, one_mul]

/-- Item (d) of the surrogate lemma: `E s''(μ + β A g')(w, v) = λ E[e(μ + A h)(⟪h, S v⟫ ⟪h, S w⟫ - ⟪S v, S w⟫)]`. -/
theorem surr_hess_mean (he : LipschitzWith K e) (μ : Euc d) (hAS : ∀ x, A (S x) = x)
    (hSA : ∀ x, S (A x) = x) (h0 : 0 < lam) (h1 : lam < 1) (w v : Euc d) :
    ∫ g', fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) (μ + betaS lam • A g') w v ∂(gam d) =
      lam * ∫ h, e (μ + A h) * (⟪h, S v⟫ * ⟪h, S w⟫ - ⟪S v, S w⟫) ∂(gam d) := by
  have h1l : (1 - lam) ≠ 0 := by linarith
  have hb0 : 0 ≤ lam * betaS lam := mul_nonneg h0.le (betaS_nonneg lam)
  have key := integral_merge_two (abs_one_sub_le h0 h1) hb0 (merge_coef h0 h1)
    (continuous_comp_affine he μ A) (lip_comp_growth he μ A) (S v) (S w)
  simp_rw [surr_hess_eq' he μ hAS hSA h0 h1, merge_point]
  rw [integral_const_mul, key]
  field_simp

/-- Item (g) of the surrogate lemma: `E s'(μ + β A g')(β A g') = (2 - λ) E[e(μ + A h)(‖h‖² - d)]`. -/
theorem surr_grad_radial_mean (he : LipschitzWith K e) (μ : Euc d) (hAS : ∀ x, A (S x) = x)
    (hSA : ∀ x, S (A x) = x) (h0 : 0 < lam) (h1 : lam < 1) :
    ∫ g', fderiv ℝ (df2Surr e μ A lam) (μ + betaS lam • A g') (betaS lam • A g') ∂(gam d) =
      (2 - lam) * ∫ h, e (μ + A h) * (‖h‖ ^ 2 - d) ∂(gam d) := by
  have h1l : (1 - lam) ≠ 0 := by linarith
  have hb0 : 0 ≤ lam * betaS lam := mul_nonneg h0.le (betaS_nonneg lam)
  have key := integral_merge_cross (abs_one_sub_le h0 h1) hb0 (merge_coef h0 h1)
    (continuous_comp_affine he μ A) (lip_comp_growth he μ A)
  have hin : ∀ g', fderiv ℝ (df2Surr e μ A lam) (μ + betaS lam • A g') (betaS lam • A g') =
      (1 - lam)⁻¹ * betaS lam *
        ∫ g, e (μ + A ((1 - lam) • g + (lam * betaS lam) • g')) * ⟪g, g'⟫ ∂(gam d) := by
    intro g'
    rw [surr_fderiv_eq he μ hAS hSA h0 h1, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [merge_point, map_smul, hSA, real_inner_smul_right]
    ring
  simp_rw [hin]
  rw [integral_const_mul, key]
  have hb2 := betaS_sq h0 h1
  have h0' : lam ≠ 0 := h0.ne'
  calc (1 - lam)⁻¹ * betaS lam * ((1 - lam) * (lam * betaS lam) *
        ∫ h, e (μ + A h) * (‖h‖ ^ 2 - d) ∂(gam d)) =
        lam * betaS lam ^ 2 * ∫ h, e (μ + A h) * (‖h‖ ^ 2 - d) ∂(gam d) := by
        field_simp
    _ = (2 - lam) * ∫ h, e (μ + A h) * (‖h‖ ^ 2 - d) ∂(gam d) := by
        rw [hb2]; field_simp

/-! ## The cloud's mean gradient and Hessian, read through the same integrals -/

theorem integrable_cloud_vec {φ : Euc d → ℝ} (hφ : LipschitzWith K φ) (s : LGState d) (T : L d) :
    Integrable (fun h => φ (s.play h) • T h) (gam d) := by
  set B := (|φ 0| + K) * (1 + ‖s.mu‖ + ‖s.A‖)
  refine Integrable.mono' ((integrable_one_add_norm_pow (d := d) 2).const_mul (B * ‖T‖)) ?_
    (Filter.Eventually.of_forall fun h => ?_)
  · exact ((continuous_comp_affine hφ s.mu s.A).smul T.continuous).aestronglyMeasurable
  · have hg := lip_comp_growth hφ s.mu s.A h
    have hT := T.le_opNorm h
    have n1 := norm_nonneg h
    have hB : 0 ≤ B := by positivity
    rw [norm_smul, Real.norm_eq_abs]
    calc |φ (s.play h)| * ‖T h‖ ≤ (B * (1 + ‖h‖)) * (‖T‖ * ‖h‖) :=
          mul_le_mul hg hT (norm_nonneg _) (by positivity)
      _ ≤ B * ‖T‖ * (1 + ‖h‖) ^ 2 := by
          have : 0 ≤ B * ‖T‖ := by positivity
          nlinarith [mul_nonneg this n1]

/-- `⟪ḡ, v⟫ = E[φ(μ + A h) ⟪h, S v⟫]`. -/
theorem inner_cloudGrad {φ : Euc d → ℝ} (hφ : LipschitzWith K φ) (s : LGState d) (v : Euc d) :
    ⟪cloudGrad φ s, v⟫ = ∫ h, φ (s.play h) * ⟪h, s.S v⟫ ∂(gam d) := by
  rw [cloudGrad, real_inner_comm, ← integral_inner (integrable_cloud_vec hφ s _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  simp only [real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  rw [real_inner_comm]

theorem integrable_cloudHess_integrand {φ : Euc d → ℝ} (hφ : LipschitzWith K φ) (s : LGState d) :
    Integrable (fun w => φ (s.play w) • (ContinuousLinearMap.adjoint s.S).comp
      ((InnerProductSpace.rankOne ℝ w w - ContinuousLinearMap.id ℝ (Euc d)).comp s.S)) (gam d) := by
  set B := (|φ 0| + K) * (1 + ‖s.mu‖ + ‖s.A‖)
  set C := ‖ContinuousLinearMap.adjoint s.S‖ * ‖s.S‖
  refine Integrable.mono' ((integrable_one_add_norm_pow (d := d) 3).const_mul (B * C)) ?_
    (Filter.Eventually.of_forall fun h => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine (continuous_comp_affine hφ s.mu s.A).smul ?_
    refine continuous_const.clm_comp ((Continuous.sub ?_ continuous_const).clm_comp continuous_const)
    rw [continuous_clm_apply]
    intro z
    simp only [InnerProductSpace.rankOne_apply]
    fun_prop
  · have hg := lip_comp_growth hφ s.mu s.A h
    have n1 := norm_nonneg h
    have hB : 0 ≤ B := by positivity
    have hC : 0 ≤ C := by positivity
    have hR : ‖InnerProductSpace.rankOne ℝ h h - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ ‖h‖ ^ 2 + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [InnerProductSpace.norm_rankOne, sq]
      gcongr
      exact ContinuousLinearMap.norm_id_le
    have hop : ‖(ContinuousLinearMap.adjoint s.S).comp
        ((InnerProductSpace.rankOne ℝ h h - ContinuousLinearMap.id ℝ (Euc d)).comp s.S)‖ ≤
        C * (‖h‖ ^ 2 + 1) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc ‖ContinuousLinearMap.adjoint s.S‖ *
            ‖(InnerProductSpace.rankOne ℝ h h - ContinuousLinearMap.id ℝ (Euc d)).comp s.S‖ ≤
          ‖ContinuousLinearMap.adjoint s.S‖ * ((‖h‖ ^ 2 + 1) * ‖s.S‖) := by
            gcongr
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
        _ = C * (‖h‖ ^ 2 + 1) := by ring
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ (B * (1 + ‖h‖)) * (C * (‖h‖ ^ 2 + 1)) := mul_le_mul hg hop (norm_nonneg _) (by positivity)
      _ ≤ B * C * (1 + ‖h‖) ^ 3 := by
          have hBC : 0 ≤ B * C := by positivity
          have : ‖h‖ ^ 2 + 1 ≤ (1 + ‖h‖) ^ 2 := by nlinarith
          calc (B * (1 + ‖h‖)) * (C * (‖h‖ ^ 2 + 1)) = B * C * ((1 + ‖h‖) * (‖h‖ ^ 2 + 1)) := by ring
            _ ≤ B * C * ((1 + ‖h‖) * (1 + ‖h‖) ^ 2) := by gcongr
            _ = B * C * (1 + ‖h‖) ^ 3 := by ring

/-- `⟪x, H̄ y⟫ = E[φ(μ + A h)(⟪h, S x⟫ ⟪h, S y⟫ - ⟪S x, S y⟫)]`. -/
theorem inner_cloudHess {φ : Euc d → ℝ} (hφ : LipschitzWith K φ) (s : LGState d) (x y : Euc d) :
    ⟪x, cloudHess φ s y⟫ =
      ∫ h, φ (s.play h) * (⟪h, s.S x⟫ * ⟪h, s.S y⟫ - ⟪s.S x, s.S y⟫) ∂(gam d) := by
  have hI := integrable_cloudHess_integrand hφ s
  rw [cloudHess, ContinuousLinearMap.integral_apply hI, ← integral_inner (hI.apply_continuousLinearMap y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, sub_apply, InnerProductSpace.rankOne_apply,
    ContinuousLinearMap.id_apply, inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm (s.S x) h]
  ring

end BcoDim.Anchor
