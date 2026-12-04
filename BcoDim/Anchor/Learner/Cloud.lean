/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.FocusY

@[expose] public section

/-!
# The cloud's mean Hessian (`CloudFacts` of P1)

For a convex `1`-Lipschitz `φ` and a state with `S A = I`: `H̄ ⪰ 0`, `|y|²_{H̄} ≤ (2/π)^{1/2} ‖y‖ ‖S y‖`, and
`|x|²_M = |A x|²_{H̄}`. Both bounds go through the surrogate `s_λ` of BcoDim.Vendor.AdversarialBco (`df2Surr`): its mean Hessian
over `μ + β_λ A g'` is `λ H̄` (`surr_hess_mean`, item (d) of the surrogate lemma); it is convex, so its Hessian is nonnegative
(`hess_nonneg`); and its gradient `s_λ'(z) y = (1 - λ)⁻¹ E[φ((1 - λ)(μ + A g) + λ z) ⟪g, S y⟫]` (`surr_fderiv_eq`) is
`λ (1 - λ)⁻¹ ‖y‖ E|⟪g, S y⟫|`-Lipschitz along `y`, which bounds `s_λ''(z)(y, y)`. With
`E|⟪g, u⟫| = (2/π)^{1/2} ‖u‖` (`BcoDim.Vendor.AdversarialBco.Body.integral_abs_inner`) this gives
`|y|²_{H̄} ≤ (1 - λ)⁻¹ (2/π)^{1/2} ‖y‖ ‖S y‖` for every `λ ∈ (0, 1)`, and `λ → 0` closes it.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

open BcoDim.Vendor.AdversarialBco.Poly BcoDim.Vendor.AdversarialBco.Poly.SIF

variable {d : ℕ}

/-- `⟪x, M x⟫ = E[φ(μ + A h)(⟪h, x⟫² - ‖x‖²)]`. -/
theorem inner_cloudM {K : ℝ≥0} {φ : Euc d → ℝ} (hφ : LipschitzWith K φ) (s : LGState d) (x : Euc d) :
    ⟪x, cloudM φ s x⟫ = ∫ h, φ (s.play h) * (⟪h, x⟫ * ⟪h, x⟫ - ⟪x, x⟫) ∂(gam d) := by
  have hI := integrable_cloudM_integrand hφ s
  rw [cloudM, ContinuousLinearMap.integral_apply hI, ← integral_inner (hI.apply_continuousLinearMap x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  simp only [smul_apply, real_inner_smul_right, sub_apply, InnerProductSpace.rankOne_apply,
    ContinuousLinearMap.id_apply, inner_sub_right, real_inner_comm h x]

/-- `|x|²_M = |A x|²_{H̄}` when `S A = I`. -/
theorem inner_cloudM_eq {K : ℝ≥0} {φ : Euc d → ℝ} (hφ : LipschitzWith K φ) (s : LGState d)
    (hSA : ∀ x, s.S (s.A x) = x) (x : Euc d) :
    ⟪x, cloudM φ s x⟫ = ⟪s.A x, cloudHess φ s (s.A x)⟫ := by
  rw [inner_cloudM hφ, inner_cloudHess hφ, hSA]

/-- A Lipschitz function of an affine image of `g`, times `⟪g, u⟫`, is integrable under `γ`. -/
theorem integrable_lip_affine_mul_inner {K : ℝ≥0} {e : Euc d → ℝ} (he : LipschitzWith K e) (a : Euc d)
    (T : L d) (u : Euc d) : Integrable (fun g => e (a + T g) * ⟪g, u⟫) (gam d) := by
  set B := (|e 0| + K) * (1 + ‖a‖ + ‖T‖)
  refine Integrable.mono' ((integrable_one_add_norm_pow (d := d) 2).const_mul (B * ‖u‖)) ?_
    (Filter.Eventually.of_forall fun g => ?_)
  · exact ((continuous_comp_affine he a T).mul (continuous_id.inner continuous_const)).aestronglyMeasurable
  · have hg := lip_comp_growth he a T g
    have hi : |⟪g, u⟫| ≤ ‖u‖ * (1 + ‖g‖) :=
      (abs_real_inner_le_norm g u).trans (by nlinarith [norm_nonneg g, norm_nonneg u])
    rw [Real.norm_eq_abs, abs_mul]
    calc |e (a + T g)| * |⟪g, u⟫| ≤ (B * (1 + ‖g‖)) * (‖u‖ * (1 + ‖g‖)) :=
          mul_le_mul hg hi (abs_nonneg _) (by positivity)
      _ = B * ‖u‖ * (1 + ‖g‖) ^ 2 := by ring

/-- `E|⟪g, u⟫| = (2/π)^{1/2} ‖u‖` under `γ`. -/
theorem integral_abs_inner_gam (u : Euc d) : ∫ g, |⟪g, u⟫| ∂(gam d) = ‖u‖ * √(2 / π) := by
  rw [← BcoDim.Vendor.AdversarialBco.Body.integral_abs_inner u]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => by dsimp only; rw [real_inner_comm])

/-- The Hessian of the surrogate along `y`: `s_λ''(z)(y, y) ≤ λ (1 - λ)⁻¹ ‖y‖ ‖S y‖ (2/π)^{1/2}`. -/
theorem surr_hess_le {φ : Euc d → ℝ} (hφ : LipschitzWith 1 φ) (μ : Euc d) {A S : L d}
    (hAS : ∀ x, A (S x) = x) (hSA : ∀ x, S (A x) = x) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (z y : Euc d) :
    fderiv ℝ (fderiv ℝ (df2Surr φ μ A lam)) z y y ≤ lam / (1 - lam) * (‖y‖ * (‖S y‖ * √(2 / π))) := by
  set f := df2Surr φ μ A lam with hf
  have hs2 : ContDiff ℝ 2 f := surr_contDiff φ 1 hφ μ A S hAS hSA lam h0 h1
  have hdiff : Differentiable ℝ (fderiv ℝ f) := (hs2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hl1 : 0 < 1 - lam := by linarith
  -- the derivative of `t ↦ s_λ'(z + t y) y` at `0`
  have hpath : HasDerivAt (fun t : ℝ => z + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add z
  have hder : HasDerivAt (fun t : ℝ => fderiv ℝ f (z + t • y) y) (fderiv ℝ (fderiv ℝ f) z y y) 0 := by
    have hE : HasFDerivAt (fun v => ContinuousLinearMap.apply ℝ ℝ y (fderiv ℝ f v))
        ((ContinuousLinearMap.apply ℝ ℝ y).comp (fderiv ℝ (fderiv ℝ f) (z + (0 : ℝ) • y))) (z + (0 : ℝ) • y) :=
      (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp _ (hdiff _).hasFDerivAt
    have h := hE.comp_hasDerivAt (0 : ℝ) hpath
    simp only [Function.comp_def, zero_smul, add_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] at h
    exact h
  -- the Lipschitz bound along `y`
  set m := ‖S y‖ * √(2 / π) with hm
  set C := lam / (1 - lam) * (‖y‖ * m) with hC
  have hm0 : 0 ≤ m := by positivity
  have hC0 : 0 ≤ C := mul_nonneg (div_nonneg h0.le hl1.le) (mul_nonneg (norm_nonneg _) hm0)
  set P : ℝ → Euc d → Euc d := fun t g => (1 - lam) • (μ + A g) + lam • (z + t • y) with hP
  have hPa : ∀ t g, P t g = ((1 - lam) • μ + lam • (z + t • y)) + ((1 - lam) • A) g := by
    intro t g
    simp only [hP, smul_apply]
    module
  have hI : ∀ t, Integrable (fun g => φ (P t g) * ⟪g, S y⟫) (gam d) := by
    intro t
    simp only [hPa]
    exact integrable_lip_affine_mul_inner hφ _ _ _
  have hG : ∀ t, fderiv ℝ f (z + t • y) y = (1 - lam)⁻¹ * ∫ g, φ (P t g) * ⟪g, S y⟫ ∂(gam d) :=
    fun t => surr_fderiv_eq hφ μ hAS hSA h0 h1 (z + t • y) y
  have hlip : ∀ t : ℝ, ‖fderiv ℝ f (z + t • y) y - fderiv ℝ f (z + (0 : ℝ) • y) y‖ ≤ C * ‖t - 0‖ := by
    intro t
    rw [hG, hG, ← mul_sub, ← integral_sub (hI t) (hI 0)]
    have hpt : ∀ g, ‖(φ (P t g) * ⟪g, S y⟫ - φ (P 0 g) * ⟪g, S y⟫)‖ ≤ lam * |t| * ‖y‖ * |⟪g, S y⟫| := by
      intro g
      have hd : dist (P t g) (P 0 g) = lam * |t| * ‖y‖ := by
        rw [dist_eq_norm]
        have e : P t g - P 0 g = lam • t • y := by
          simp only [hP, zero_smul, add_zero]
          module
        rw [e, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0, mul_assoc]
      have hl := hφ.dist_le_mul (P t g) (P 0 g)
      rw [hd, NNReal.coe_one, one_mul, Real.dist_eq] at hl
      rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
    have hbi : Integrable (fun g => lam * |t| * ‖y‖ * |⟪g, S y⟫|) (gam d) :=
      (integrable_inner_gam (S y)).abs.const_mul _
    have hint := norm_integral_le_of_norm_le hbi (Filter.Eventually.of_forall hpt)
    rw [integral_const_mul, integral_abs_inner_gam] at hint
    calc ‖(1 - lam)⁻¹ * ∫ g, (φ (P t g) * ⟪g, S y⟫ - φ (P 0 g) * ⟪g, S y⟫) ∂(gam d)‖
        = (1 - lam)⁻¹ * ‖∫ g, (φ (P t g) * ⟪g, S y⟫ - φ (P 0 g) * ⟪g, S y⟫) ∂(gam d)‖ := by
          rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hl1.le)]
      _ ≤ (1 - lam)⁻¹ * (lam * |t| * ‖y‖ * (‖S y‖ * √(2 / π))) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hl1.le)
      _ = C * ‖t - 0‖ := by
          rw [sub_zero, Real.norm_eq_abs, hC, hm]
          ring
  have hb := hder.le_of_lip' hC0 (Filter.Eventually.of_forall hlip)
  rw [Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans hb

/-- `0 ≤ |y|²_{H̄} ≤ (2/π)^{1/2} ‖y‖ ‖S y‖` for a convex `1`-Lipschitz `φ` and `S A = I`. -/
theorem cloudHess_bounds {φ : Euc d → ℝ} (hc : ConvexOn ℝ Set.univ φ) (hφ : LipschitzWith 1 φ) (s : LGState d)
    (hSA : ∀ x, s.S (s.A x) = x) (y : Euc d) :
    0 ≤ ⟪y, cloudHess φ s y⟫ ∧ ⟪y, cloudHess φ s y⟫ ≤ ‖y‖ * (‖s.S y‖ * √(2 / π)) := by
  have hAS : ∀ x, s.A (s.S x) = x := fun x => apply_apply_of_left_inv hSA x
  set a := ⟪y, cloudHess φ s y⟫ with ha
  set b := ‖y‖ * (‖s.S y‖ * √(2 / π)) with hb
  have hb0 : 0 ≤ b := by positivity
  -- at every `λ ∈ (0, 1)`: `0 ≤ λ a ≤ λ (1 - λ)⁻¹ b`
  have key : ∀ lam : ℝ, 0 < lam → lam < 1 → 0 ≤ lam * a ∧ lam * a ≤ lam / (1 - lam) * b := by
    intro lam h0 h1
    have hmean := surr_hess_mean hφ s.mu hAS hSA h0 h1 y y
    have hcl : lam * a = ∫ g', fderiv ℝ (fderiv ℝ (df2Surr φ s.mu s.A lam)) (s.mu + betaS lam • s.A g') y y
        ∂(gam d) := by
      rw [hmean, ha, inner_cloudHess hφ]
      rfl
    have hs2 : ContDiff ℝ 2 (df2Surr φ s.mu s.A lam) := surr_contDiff φ 1 hφ s.mu s.A s.S hAS hSA lam h0 h1
    have hsc : ConvexOn ℝ Set.univ (df2Surr φ s.mu s.A lam) := surr_convex φ 1 hφ hc s.mu s.A lam h0
    have hnn : ∀ g', 0 ≤ fderiv ℝ (fderiv ℝ (df2Surr φ s.mu s.A lam)) (s.mu + betaS lam • s.A g') y y :=
      fun g' => hess_nonneg _ hs2 hsc _ _
    refine ⟨by rw [hcl]; exact integral_nonneg hnn, ?_⟩
    rw [hcl]
    calc _ ≤ ∫ _g', lam / (1 - lam) * b ∂(gam d) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) (integrable_const _)
            (Filter.Eventually.of_forall fun g' => surr_hess_le hφ s.mu hAS hSA h0 h1 _ y)
      _ = lam / (1 - lam) * b := by simp
  refine ⟨?_, ?_⟩
  · have h := (key (1 / 2) (by norm_num) (by norm_num)).1
    linarith
  · -- `λ → 0`: `a ≤ (1 - λ)⁻¹ b` for every `λ ∈ (0, 1)`
    by_contra hlt
    rw [not_le] at hlt
    have ha0 : 0 < a := lt_of_le_of_lt hb0 hlt
    obtain ⟨lam, hlam⟩ : ∃ l : ℝ, l = (a - b) / (2 * a) := ⟨_, rfl⟩
    have h0 : 0 < lam := by
      rw [hlam]
      exact div_pos (by linarith) (by linarith)
    have h1 : lam < 1 := by
      rw [hlam, div_lt_one (by linarith)]
      linarith
    have hl1 : 0 < 1 - lam := by linarith
    have h' : lam * a ≤ lam * (b / (1 - lam)) := by
      rw [show lam * (b / (1 - lam)) = lam / (1 - lam) * b by ring]
      exact (key lam h0 h1).2
    have h2 : a ≤ b / (1 - lam) := le_of_mul_le_mul_left h' h0
    rw [le_div_iff₀ hl1, hlam, mul_sub, mul_one, mul_div_assoc', mul_comm a (a - b),
      mul_div_mul_right _ _ ha0.ne'] at h2
    linarith

/-- **CloudFacts** of P1: the cloud's mean Hessian is nonnegative, `|x|²_{H̄} ≤ (2/π)^{1/2} ‖S‖ |x|²` and
`|x|²_M ≤ (2/π)^{1/2} ‖A‖ |x|²`. -/
theorem cloudFacts : Width.CloudFacts := by
  intro d φ hc hφ s hSA
  refine ⟨fun x => (cloudHess_bounds hc hφ s hSA x).1, fun x => ?_, fun x => ?_⟩
  · have h := (cloudHess_bounds hc hφ s hSA x).2
    have h2 : ‖s.S x‖ ≤ ‖s.S‖ * ‖x‖ := s.S.le_opNorm x
    calc ⟪x, cloudHess φ s x⟫ ≤ ‖x‖ * (‖s.S x‖ * √(2 / π)) := h
      _ ≤ ‖x‖ * (‖s.S‖ * ‖x‖ * √(2 / π)) := by gcongr
      _ = √(2 / π) * ‖s.S‖ * ‖x‖ ^ 2 := by ring
  · have h := (cloudHess_bounds hc hφ s hSA (s.A x)).2
    rw [hSA] at h
    have h2 : ‖s.A x‖ ≤ ‖s.A‖ * ‖x‖ := s.A.le_opNorm x
    rw [inner_cloudM_eq hφ s hSA]
    calc ⟪s.A x, cloudHess φ s (s.A x)⟫ ≤ ‖s.A x‖ * (‖x‖ * √(2 / π)) := h
      _ ≤ ‖s.A‖ * ‖x‖ * (‖x‖ * √(2 / π)) := by gcongr
      _ = √(2 / π) * ‖s.A‖ * ‖x‖ ^ 2 := by ring

end BcoDim.Anchor
