/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.Hess2
public import BcoDim.Anchor.Spec.P1
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The focus lemma on a stable cloud (`FocusY`)

`focus_core` of `Learner/Hess2.lean` at `K = 1` on a cloud of the anchor's run: on `StabAB`,
`‖x‖ ≤ 2^{1/2} σ₁ ‖S x‖` (`norm_le_of_stab`); at the focus level `q = (log 2)²/L_P` a point of whitened depth at most
`3.31 D₁` satisfies `κ² ρ² ≤ q` by `R5` and `R6` of `LGConst.Valid` (`kapS_sq_mul_le`); the remainders are at most `focusErr ≤ 2/n`
(condition `Pc` of `LGPar.SizeOK`). The trace term: `tr M = E[φ(μ + A h)(‖h‖² - d)]` (`trL_cloudM`) is nonnegative for
a convex `φ` (`radial_nonneg`, from item (g) of the surrogate lemma and the monotonicity of the surrogate's gradient), so
`(2 - λ) tr M ≤ 2 tr M`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

open BcoDim.Vendor.AdversarialBco.Poly BcoDim.Vendor.AdversarialBco.Poly.SIF

variable {d : ℕ}

/-! ## Linear algebra of a cloud -/

/-- In finite dimension a left inverse is a right inverse. -/
theorem apply_apply_of_left_inv {A S : L d} (hSA : ∀ x, S (A x) = x) (x : Euc d) : A (S x) = x := by
  have hinj : Function.Injective (A : Euc d →ₗ[ℝ] Euc d) := fun a b hab => by
    have h : A a = A b := hab
    rw [← hSA a, ← hSA b, h]
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hinj x
  have hy' : A y = x := hy
  rw [← hy', hSA]

/-- `Σ ⪯ 2 σ₁² I` in the form of `StabAB` gives `‖x‖ ≤ 2^{1/2} σ₁ ‖S x‖`. -/
theorem norm_le_of_stab {A S : L d} (hAS : ∀ x, A (S x) = x) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ x, ‖ContinuousLinearMap.adjoint A x‖ ^ 2 ≤ 2 * c ^ 2 * ‖x‖ ^ 2) (x : Euc d) :
    ‖x‖ ≤ (√2 * c) * ‖S x‖ := by
  have hAt : ∀ z, ‖ContinuousLinearMap.adjoint A z‖ ≤ √2 * c * ‖z‖ := fun z => by
    have h2 : (√2 * c * ‖z‖) ^ 2 = 2 * c ^ 2 * ‖z‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    have hpos : 0 ≤ √2 * c * ‖z‖ := by positivity
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hpos two_ne_zero).mp (by rw [h2]; exact hA z)
  have hAy : ∀ y, ‖A y‖ ≤ √2 * c * ‖y‖ := fun y => by
    have h1 : ‖A y‖ ^ 2 = ⟪ContinuousLinearMap.adjoint A (A y), y⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    have h2 : ⟪ContinuousLinearMap.adjoint A (A y), y⟫ ≤ ‖ContinuousLinearMap.adjoint A (A y)‖ * ‖y‖ :=
      real_inner_le_norm _ _
    have h3 := hAt (A y)
    rcases eq_or_lt_of_le (norm_nonneg (A y)) with h0 | h0
    · rw [← h0]; positivity
    · have h4 : ‖A y‖ * ‖A y‖ ≤ (√2 * c * ‖y‖) * ‖A y‖ := by
        have := mul_le_mul_of_nonneg_right h3 (norm_nonneg y)
        nlinarith
      exact le_of_mul_le_mul_right h4 h0
  calc ‖x‖ = ‖A (S x)‖ := by rw [hAS]
    _ ≤ √2 * c * ‖S x‖ := hAy _

/-! ## The trace of the whitened mean Hessian -/

theorem integrable_cloudM_integrand {K : ℝ≥0} {φ : Euc d → ℝ} (hφ : LipschitzWith K φ) (s : LGState d) :
    Integrable (fun w => φ (s.play w) •
      (InnerProductSpace.rankOne ℝ w w - ContinuousLinearMap.id ℝ (Euc d))) (gam d) := by
  set B := (|φ 0| + K) * (1 + ‖s.mu‖ + ‖s.A‖)
  refine Integrable.mono' ((integrable_one_add_norm_pow (d := d) 3).const_mul B) ?_
    (Filter.Eventually.of_forall fun h => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine (continuous_comp_affine hφ s.mu s.A).smul (Continuous.sub ?_ continuous_const)
    rw [continuous_clm_apply]
    intro z
    simp only [InnerProductSpace.rankOne_apply]
    fun_prop
  · have hg := lip_comp_growth hφ s.mu s.A h
    have n1 := norm_nonneg h
    have hB : 0 ≤ B := by positivity
    have hR : ‖InnerProductSpace.rankOne ℝ h h - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ ‖h‖ ^ 2 + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [InnerProductSpace.norm_rankOne, sq]
      gcongr
      exact ContinuousLinearMap.norm_id_le
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ (B * (1 + ‖h‖)) * (‖h‖ ^ 2 + 1) := mul_le_mul hg hR (norm_nonneg _) (by positivity)
      _ ≤ B * (1 + ‖h‖) ^ 3 := by
          have : ‖h‖ ^ 2 + 1 ≤ (1 + ‖h‖) ^ 2 := by nlinarith
          calc (B * (1 + ‖h‖)) * (‖h‖ ^ 2 + 1) = B * ((1 + ‖h‖) * (‖h‖ ^ 2 + 1)) := by ring
            _ ≤ B * ((1 + ‖h‖) * (1 + ‖h‖) ^ 2) := by gcongr
            _ = B * (1 + ‖h‖) ^ 3 := by ring

/-- `tr M = E[φ(μ + A h)(‖h‖² - d)]`. -/
theorem trL_cloudM {K : ℝ≥0} {φ : Euc d → ℝ} (hφ : LipschitzWith K φ) (s : LGState d) :
    Width.trL (cloudM φ s) = ∫ h, φ (s.play h) * (‖h‖ ^ 2 - d) ∂(gam d) := by
  have hI := integrable_cloudM_integrand hφ s
  set F := fun w : Euc d => φ (s.play w) •
    (InnerProductSpace.rankOne ℝ w w - ContinuousLinearMap.id ℝ (Euc d)) with hF
  have hterm : ∀ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), cloudM φ s (EuclideanSpace.single i 1)⟫ =
      ∫ h, ⟪EuclideanSpace.single i (1 : ℝ), F h (EuclideanSpace.single i 1)⟫ ∂(gam d) := by
    intro i
    rw [cloudM, ContinuousLinearMap.integral_apply hI, ← integral_inner (hI.apply_continuousLinearMap _)]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)), Integrable
      (fun h => ⟪EuclideanSpace.single i (1 : ℝ), F h (EuclideanSpace.single i 1)⟫) (gam d) :=
    fun i _ => (hI.apply_continuousLinearMap _).const_inner _
  rw [Width.trL, Finset.sum_congr rfl (fun i _ => hterm i), ← integral_finsetSum _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have hb : ∀ i, EuclideanSpace.single i (1 : ℝ) = b i := fun i => (EuclideanSpace.basisFun_apply _ _ i).symm
  have hpt : ∀ i, ⟪b i, F h (b i)⟫ = φ (s.play h) * (⟪h, b i⟫ * ⟪b i, h⟫ - 1) := by
    intro i
    have h1 : ⟪b i, b i⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    simp only [hF, smul_apply, real_inner_smul_right, sub_apply, InnerProductSpace.rankOne_apply,
      ContinuousLinearMap.id_apply, inner_sub_right, h1]
  simp only [hb, hpt]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, b.sum_inner_mul_inner h h, real_inner_self_eq_norm_sq]
  simp

/-- The surrogate's gradient is monotone: `s'(y)(x - y) ≤ s'(x)(x - y)` for a convex `C²` function. -/
theorem fderiv_sub_le_of_convex {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) (hc : ConvexOn ℝ Set.univ f)
    (x y : Euc d) : fderiv ℝ f y (x - y) ≤ fderiv ℝ f x (x - y) := by
  have h1 := taylor_lower f hf x (y - x) 0 (fun t _ => hess_nonneg f hf hc _ _)
  have h2 := taylor_lower f hf y (x - y) 0 (fun t _ => hess_nonneg f hf hc _ _)
  rw [show x + (y - x) = y by abel] at h1
  rw [show y + (x - y) = x by abel] at h2
  have h3 : fderiv ℝ f x (y - x) = -(fderiv ℝ f x (x - y)) := by rw [← map_neg, neg_sub]
  linarith

/-- `tr M = E[φ(μ + A h)(‖h‖² - d)] ≥ 0` for a convex Lipschitz `φ`: by item (g) of the surrogate lemma at `λ = 1/2`,
`(3/2) tr M = E s'(Z)(Z - μ) ≥ E s'(μ)(Z - μ) = 0`. -/
theorem radial_nonneg {K : ℝ≥0} {φ : Euc d → ℝ} (hφ : LipschitzWith K φ) (hc : ConvexOn ℝ Set.univ φ)
    (μ : Euc d) {A S : L d} (hAS : ∀ x, A (S x) = x) (hSA : ∀ x, S (A x) = x) :
    0 ≤ ∫ h, φ (μ + A h) * (‖h‖ ^ 2 - d) ∂(gam d) := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have key := surr_grad_radial_mean hφ μ hAS hSA h0 h1
  have hs2 : ContDiff ℝ 2 (df2Surr φ μ A (1 / 2)) := surr_contDiff φ K hφ μ A S hAS hSA _ h0 h1
  have hsc : ConvexOn ℝ Set.univ (df2Surr φ μ A (1 / 2)) := surr_convex φ K hφ hc μ A _ h0
  have hsl : LipschitzWith K (df2Surr φ μ A (1 / 2)) := surr_lipschitzWith φ K hφ μ A _ h0
  have hcf : Continuous (fderiv ℝ (df2Surr φ μ A (1 / 2))) := hs2.continuous_fderiv (by norm_num)
  set L0 : Euc d →L[ℝ] ℝ := (fderiv ℝ (df2Surr φ μ A (1 / 2)) μ).comp (betaS (1 / 2) • A) with hL0
  have iL0 : Integrable (fun g' => L0 g') (gam d) := L0.integrable_comp IsGaussian.integrable_id
  have hL0int : ∫ g', L0 g' ∂(gam d) = 0 := integral_strongDual_stdGaussian L0
  have iR : Integrable (fun g' => fderiv ℝ (df2Surr φ μ A (1 / 2)) (μ + betaS (1 / 2) • A g')
      (betaS (1 / 2) • A g')) (gam d) := by
    refine Integrable.mono' ((integrable_norm_pow_gam (d := d) 1).const_mul (K * (|betaS (1 / 2)| * ‖A‖)))
      ((hcf.comp (by fun_prop)).clm_apply (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g' => ?_)
    rw [Real.norm_eq_abs, pow_one]
    have hn : ‖fderiv ℝ (df2Surr φ μ A (1 / 2)) (μ + betaS (1 / 2) • A g')‖ ≤ K :=
      norm_fderiv_le_of_lipschitz ℝ hsl
    have hA : ‖betaS (1 / 2) • A g'‖ ≤ |betaS (1 / 2)| * ‖A‖ * ‖g'‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (A.le_opNorm g') (abs_nonneg _)
    calc _ = ‖fderiv ℝ (df2Surr φ μ A (1 / 2)) (μ + betaS (1 / 2) • A g') (betaS (1 / 2) • A g')‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (df2Surr φ μ A (1 / 2)) (μ + betaS (1 / 2) • A g')‖ * ‖betaS (1 / 2) • A g'‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * (|betaS (1 / 2)| * ‖A‖ * ‖g'‖) := mul_le_mul hn hA (norm_nonneg _) K.2
      _ = _ := by ring
  have hpt : ∀ g', L0 g' ≤ fderiv ℝ (df2Surr φ μ A (1 / 2)) (μ + betaS (1 / 2) • A g') (betaS (1 / 2) • A g') := by
    intro g'
    have h := fderiv_sub_le_of_convex hs2 hsc (μ + betaS (1 / 2) • A g') μ
    rw [add_sub_cancel_left] at h
    simpa [hL0] using h
  have hmono := integral_mono iL0 iR hpt
  rw [hL0int, key] at hmono
  nlinarith

/-! ## The parameter block -/

namespace LGPar

variable (p : LGPar d)

theorem two_le_base : (2 : ℝ) ≤ max (max 2 (p.n : ℝ)) (max (d : ℝ) p.diam) :=
  le_trans (le_max_left _ _) (le_max_left _ _)

theorem cP_ge (hm : 6 ≤ p.k.m) : (64 : ℝ) ≤ p.cP := by
  unfold cP
  calc (64 : ℝ) = 2 ^ 6 := by norm_num
    _ ≤ 2 ^ p.k.m := pow_le_pow_right₀ (by norm_num) hm
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) p.two_le_base _

theorem four_le_LP (hm : 6 ≤ p.k.m) : 4 ≤ p.LP := by
  have h1 : log 64 ≤ p.LP := log_le_log (by norm_num) (p.cP_ge hm)
  have h2 : (4 : ℝ) < log 64 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith
  linarith

theorem Fmax_pos (hCF : 1 ≤ p.k.CF) (hd : 1 ≤ d) (hm : 6 ≤ p.k.m) : 0 < p.Fmax := by
  have hL := p.four_le_LP hm
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold Fmax
  have : 0 < p.k.CF := by linarith
  have : 0 < (d : ℝ) ^ 2 := by positivity
  have : 0 < p.LP ^ 3 := by positivity
  positivity

theorem lam_pos (hc : 0 < p.k.clam) (hCF : 1 ≤ p.k.CF) (hd : 1 ≤ d) (hm : 6 ≤ p.k.m) : 0 < p.lam := by
  have hF := p.Fmax_pos hCF hd hm
  have hL := p.four_le_LP hm
  unfold lam
  have : 0 < p.Fmax * p.LP := mul_pos hF (by linarith)
  have : 0 < √(p.Fmax * p.LP) := Real.sqrt_pos.mpr this
  positivity

theorem lam_le (hc : 0 < p.k.clam) (h137 : 137 * p.k.clam ≤ √p.k.CF) (hCF : 1 ≤ p.k.CF) (hd : 1 ≤ d)
    (hm : 6 ≤ p.k.m) : p.lam ≤ 1 / 100 := by
  have hF := p.Fmax_pos hCF hd hm
  have hL := p.four_le_LP hm
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < √(p.Fmax * p.LP) := Real.sqrt_pos.mpr (mul_pos hF (by linarith))
  have hCFle : p.k.CF ≤ p.Fmax * p.LP := by
    have h1 : 1 ≤ (d : ℝ) ^ 2 * p.LP ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd') (one_le_pow₀ (by linarith))
    have : p.Fmax * p.LP = p.k.CF * ((d : ℝ) ^ 2 * p.LP ^ 4) := by unfold Fmax; ring
    rw [this]
    nlinarith
  have hs : √p.k.CF ≤ √(p.Fmax * p.LP) := Real.sqrt_le_sqrt hCFle
  unfold lam
  rw [div_le_div_iff₀ hpos (by norm_num)]
  linarith

theorem lam_sq_mul_Fmax (hCF : 1 ≤ p.k.CF) (hd : 1 ≤ d) (hm : 6 ≤ p.k.m) :
    p.lam ^ 2 * p.Fmax = p.k.clam ^ 2 / p.LP := by
  have hF := p.Fmax_pos hCF hd hm
  have hL := p.four_le_LP hm
  unfold lam
  rw [div_pow, Real.sq_sqrt (mul_pos hF (by linarith)).le]
  field_simp

theorem D1_sq (hCF : 1 ≤ p.k.CF) (hd : 1 ≤ d) (hm : 6 ≤ p.k.m) : p.D1 ^ 2 = 2 * p.Fmax := by
  unfold D1
  exact Real.sq_sqrt (by linarith [p.Fmax_pos hCF hd hm])

end LGPar

/-- `κ² = 2 λ²/(1 - λ)²`. -/
theorem kapS_sq {lam : ℝ} (h1 : lam < 1) : kapS lam ^ 2 = 2 * lam ^ 2 / (1 - lam) ^ 2 := by
  have h1l : 1 - lam ≠ 0 := by linarith
  unfold kapS
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  field_simp

/-- The focus condition at the radius `3.31 D₁`: `κ² ρ² ≤ (log 2)²/L_P`, by `R5` and `R6` of `LGConst.Valid`. -/
theorem kapS_sq_mul_le (p : LGPar d) (hc : 0 < p.k.clam) (hc1 : p.k.clam ≤ 1 / 10)
    (h137 : 137 * p.k.clam ≤ √p.k.CF) (hCF : 1 ≤ p.k.CF) (hd : 1 ≤ d) (hm : 6 ≤ p.k.m) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 3.31 * p.D1) : kapS p.lam ^ 2 * ρ ^ 2 ≤ p.focusQ := by
  have hl0 := p.lam_pos hc hCF hd hm
  have hl1 := p.lam_le hc h137 hCF hd hm
  have hL := p.four_le_LP hm
  have hF := p.Fmax_pos hCF hd hm
  have hρ2 : ρ ^ 2 ≤ 3.31 ^ 2 * (2 * p.Fmax) := by
    rw [← p.D1_sq hCF hd hm, ← mul_pow]
    exact pow_le_pow_left₀ hρ0 hρ 2
  have hlF := p.lam_sq_mul_Fmax hCF hd hm
  rw [kapS_sq (by linarith), LGPar.focusQ]
  have h1l : 0 < (1 - p.lam) ^ 2 := by
    have : 0 < 1 - p.lam := by linarith
    positivity
  have hlog := Real.log_two_gt_d9
  -- 2 λ²/(1-λ)² · ρ² ≤ 2 λ²/(1-λ)² · 21.9122 F = 43.8244 c²/((1-λ)² L)
  have step1 : 2 * p.lam ^ 2 / (1 - p.lam) ^ 2 * ρ ^ 2 ≤
      2 * p.lam ^ 2 / (1 - p.lam) ^ 2 * (3.31 ^ 2 * (2 * p.Fmax)) :=
    mul_le_mul_of_nonneg_left hρ2 (by positivity)
  have step2 : 2 * p.lam ^ 2 / (1 - p.lam) ^ 2 * (3.31 ^ 2 * (2 * p.Fmax)) =
      4 * 3.31 ^ 2 * (p.k.clam ^ 2 / p.LP) / (1 - p.lam) ^ 2 := by
    rw [← hlF]; ring
  have step3 : 4 * 3.31 ^ 2 * (p.k.clam ^ 2 / p.LP) / (1 - p.lam) ^ 2 ≤ log 2 ^ 2 / p.LP := by
    rw [div_le_div_iff₀ h1l (by linarith)]
    rw [show 4 * 3.31 ^ 2 * (p.k.clam ^ 2 / p.LP) * p.LP = 4 * 3.31 ^ 2 * p.k.clam ^ 2 by
      field_simp]
    have hc2 : p.k.clam ^ 2 ≤ 1 / 100 := by nlinarith
    have hl2 : (99 / 100 : ℝ) ^ 2 ≤ (1 - p.lam) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have hlog2 : (0.6931471803 : ℝ) ^ 2 ≤ log 2 ^ 2 := pow_le_pow_left₀ (by norm_num) hlog.le 2
    have h3 : 0.6931471803 ^ 2 * (99 / 100 : ℝ) ^ 2 ≤ log 2 ^ 2 * (1 - p.lam) ^ 2 :=
      mul_le_mul hlog2 hl2 (by norm_num) (by positivity)
    nlinarith
  linarith

/-! ## The focus lemma -/

/-- **The focus lemma** on a stable cloud of the anchor's run. -/
theorem focusY : Width.FocusY := by
  intro k hk d n hd hn hsz φ hc hφ s hSA hstab y hy
  have hAS := apply_apply_of_left_inv hSA
  have hc0 : 0 < (anchorPar k d n).k.clam := hk.pos.2.1
  have hc1 : (anchorPar k d n).k.clam ≤ 1 / 10 := hk.R5
  have h137 : 137 * (anchorPar k d n).k.clam ≤ √(anchorPar k d n).k.CF := hk.R6.2
  have hCF : 1 ≤ (anchorPar k d n).k.CF := hk.pos.2.2
  have hm : 6 ≤ (anchorPar k d n).k.m := hk.R3
  have hl0 := (anchorPar k d n).lam_pos hc0 hCF hd hm
  have hl1 := (anchorPar k d n).lam_le hc0 h137 hCF hd hm
  have hL := (anchorPar k d n).four_le_LP hm
  -- the cloud's scale
  have hsig : 0 ≤ (anchorPar k d n).sig1 := by
    show 0 ≤ √(d : ℝ) / d
    positivity
  have hσ0 : 0 ≤ √2 * (anchorPar k d n).sig1 := by positivity
  have hσ : ∀ x, ‖x‖ ≤ (√2 * (anchorPar k d n).sig1) * ‖s.S x‖ := norm_le_of_stab hAS hsig hstab.1
  -- the focus level and the tail level
  have hlog := Real.log_two_gt_d9
  have hq0 : 0 < (anchorPar k d n).focusQ := by unfold LGPar.focusQ; positivity
  have hq : (anchorPar k d n).focusQ ≤ log 2 := by
    unfold LGPar.focusQ
    rw [div_le_iff₀ (by linarith), sq]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
  have hρ0 : 0 ≤ ‖s.S (s.mu - y)‖ := norm_nonneg _
  have hκρ := kapS_sq_mul_le (anchorPar k d n) hc0 hc1 h137 hCF hd hm hρ0 hy
  have hb2 : betaS (anchorPar k d n).lam ^ 2 = (anchorPar k d n).beta2 := betaS_sq hl0 (by linarith)
  have hk2 : kapS (anchorPar k d n).lam = (anchorPar k d n).focusKap := rfl
  have hκ0 : 0 < kapS (anchorPar k d n).lam := by
    unfold kapS
    have : 0 < 1 - (anchorPar k d n).lam := by linarith
    positivity
  have hβ0 : 0 < (anchorPar k d n).beta2 := by
    unfold LGPar.beta2
    exact div_pos (by linarith) hl0
  have hT0 : 0 < (anchorPar k d n).focusT := by
    unfold LGPar.focusT
    rw [← hk2]
    positivity
  have hT : kapS (anchorPar k d n).lam ^ 2 * betaS (anchorPar k d n).lam ^ 2 * (anchorPar k d n).focusT ≤
      (anchorPar k d n).focusQ := by
    unfold LGPar.focusT
    rw [hb2, ← hk2]
    have : 0 < kapS (anchorPar k d n).lam ^ 2 * (anchorPar k d n).beta2 := by positivity
    rw [mul_div_cancel₀ _ this.ne']
  have core := focus_core (K := 1) (e := φ) hφ hc s.mu hAS hSA hl0 (by linarith) hσ0 hσ hq0 hq hT0 hT y hκρ
  -- the remainders against `focusErr`
  have hτ : 0 ≤ tailQ (anchorPar k d n).focusQ := tailQ_nonneg _
  have hE : 0 ≤ 8 * √2 ^ d * exp (-((anchorPar k d n).focusT / 8)) := by positivity
  have hρR : ‖s.S (s.mu - y)‖ ^ 2 ≤ (3.31 * (anchorPar k d n).D1) ^ 2 := pow_le_pow_left₀ hρ0 hy 2
  have herr : ((1 : ℝ≥0) : ℝ) * kapS (anchorPar k d n).lam * (√2 * (anchorPar k d n).sig1) *
      (tailQ (anchorPar k d n).focusQ * (‖s.S (s.mu - y)‖ ^ 2 + betaS (anchorPar k d n).lam ^ 2 * d) +
        8 * √2 ^ d * exp (-((anchorPar k d n).focusT / 8)) *
          (‖s.S (s.mu - y)‖ ^ 2 / (anchorPar k d n).focusT + betaS (anchorPar k d n).lam ^ 2)) ≤
      (anchorPar k d n).focusErr := by
    rw [NNReal.coe_one, one_mul, hb2, LGPar.focusErr, ← hk2]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · unfold tailQ at hτ ⊢
      exact mul_le_mul_of_nonneg_left (by linarith) hτ
    · exact mul_le_mul_of_nonneg_left (by gcongr) hE
  have hPc : (anchorPar k d n).focusErr ≤ 2 / n := hsz.Pc
  have htr := radial_nonneg hφ hc s.mu hAS hSA
  have hlX := mul_nonneg hl0.le htr
  rw [inner_cloudGrad hφ, inner_cloudHess hφ, trL_cloudM hφ, cloudMean]
  simp only [LGState.play]
  set X := ∫ h, φ (s.mu + s.A h) * (‖h‖ ^ 2 - d) ∂(gam d)
  set E := ((1 : ℝ≥0) : ℝ) * kapS (anchorPar k d n).lam * (√2 * (anchorPar k d n).sig1) *
      (tailQ (anchorPar k d n).focusQ * (‖s.S (s.mu - y)‖ ^ 2 + betaS (anchorPar k d n).lam ^ 2 * d) +
        8 * √2 ^ d * exp (-((anchorPar k d n).focusT / 8)) *
          (‖s.S (s.mu - y)‖ ^ 2 / (anchorPar k d n).focusT + betaS (anchorPar k d n).lam ^ 2))
  have hX : (2 - (anchorPar k d n).lam) * X = 2 * X - (anchorPar k d n).lam * X := by ring
  linarith

end BcoDim.Anchor
