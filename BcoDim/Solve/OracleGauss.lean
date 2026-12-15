/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.SpecOracle
public import BcoDim.Stage.AntiConc.Lemma

/-!
# Gaussian facts for the antithetic oracle

Moments of the standard Gaussian `W` of a finite-dimensional space `F` used by the oracle (O) of the solve
(SpecOracle.lean): `E ⟪u, W⟫² = ‖u‖²`; a centred `K`-Lipschitz `D` has `E D(W)² ⟪u, W⟫² ≤ 3 e K² ‖u‖²` (Cauchy and
Schwarz in weighted form with `E D⁴ ≤ 3 e² K⁴` (`integral_pow_four_le_of_lip`) and `E ⟪u, W⟫⁴ = 3 ‖u‖⁴`), hence
`E D(W)² ‖T W‖² ≤ 3 e K² E ‖T W‖²` for a linear `T` (sum over an orthonormal basis of the target); the antithetic
read difference `φ(y + sW) - φ(y - sW)` is centred and `2 |s| Λ`-Lipschitz, and `E (φ(y + sW) - φ(y - sW)) W = 2 s
∇F_s(y)` (Stein's identity on both reads, `W` and `-W` having the same law).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Solve

open BcoDim.Count BcoDim.Stage

set_option linter.unusedSectionVars false

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-! ## Gaussian facts on `F` (copied from the two-read estimate, `BcoDim/Origin/Gauss/Est.lean`) -/

private lemma integrable_lip_pow_mul {G W : F → ℝ} {K C : ℝ} {i j : ℕ} (hK : 0 ≤ K)
    (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖) (hW : Continuous W) (hWb : ∀ w, |W w| ≤ C * (1 + ‖w‖) ^ i) :
    Integrable (fun w => G w ^ j * W w) (stdGaussian F) := by
  refine integrable_of_norm_le_poly (((continuous_of_lip hG).pow j).mul hW).aestronglyMeasurable
    ((|G 0| + K) ^ j * C) (i + j) fun w => ?_
  have h1 : |G w| ≤ (|G 0| + K) * (1 + ‖w‖) := abs_le_of_lip hK hG w
  have h2 : |G w| ^ j ≤ ((|G 0| + K) * (1 + ‖w‖)) ^ j := pow_le_pow_left₀ (abs_nonneg _) h1 j
  have h3 : 0 ≤ ((|G 0| + K) * (1 + ‖w‖)) ^ j :=
    pow_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) hK) (by linarith [norm_nonneg w])) j
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |G w| ^ j * |W w| ≤ ((|G 0| + K) * (1 + ‖w‖)) ^ j * (C * (1 + ‖w‖) ^ i) :=
        mul_le_mul h2 (hWb w) (abs_nonneg _) h3
    _ = (|G 0| + K) ^ j * C * (1 + ‖w‖) ^ (i + j) := by rw [mul_pow, pow_add]; ring

private lemma integrable_lip_pow {G : F → ℝ} {K : ℝ} {j : ℕ} (hK : 0 ≤ K)
    (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖) : Integrable (fun w => G w ^ j) (stdGaussian F) := by
  simpa using integrable_lip_pow_mul (G := G) (W := fun _ => (1 : ℝ)) (i := 0) (C := 1) (j := j) hK hG
    continuous_const (fun w => by simp)

private lemma integrable_lip_inner {G : F → ℝ} {K : ℝ} (u : F) {i j : ℕ} (hK : 0 ≤ K)
    (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖) : Integrable (fun w => G w ^ j * ⟪u, w⟫ ^ i) (stdGaussian F) := by
  refine integrable_lip_pow_mul (G := G) (W := fun w => ⟪u, w⟫ ^ i) (C := ‖u‖ ^ i) (i := i) (j := j) hK hG
    (by fun_prop) fun w => ?_
  rw [abs_pow]
  calc |⟪u, w⟫| ^ i ≤ (‖u‖ * (1 + ‖w‖)) ^ i :=
        pow_le_pow_left₀ (abs_nonneg _)
          (by nlinarith [abs_real_inner_le_norm u w, norm_nonneg w, norm_nonneg u]) i
    _ = ‖u‖ ^ i * (1 + ‖w‖) ^ i := mul_pow _ _ _

private lemma integrable_inner_pow (u : F) (i : ℕ) : Integrable (fun w : F => ⟪u, w⟫ ^ i) (stdGaussian F) := by
  refine integrable_of_norm_le_poly (by fun_prop : Continuous fun w : F => ⟪u, w⟫ ^ i).aestronglyMeasurable
    (‖u‖ ^ i) i fun w => ?_
  rw [Real.norm_eq_abs, abs_pow]
  calc |⟪u, w⟫| ^ i ≤ (‖u‖ * (1 + ‖w‖)) ^ i :=
        pow_le_pow_left₀ (abs_nonneg _)
          (by nlinarith [abs_real_inner_le_norm u w, norm_nonneg w, norm_nonneg u]) i
    _ = ‖u‖ ^ i * (1 + ‖w‖) ^ i := mul_pow _ _ _

private lemma integral_inner_pow_four_std (u : F) : ∫ w, ⟪u, w⟫ ^ 4 ∂(stdGaussian F) = 3 * ‖u‖ ^ 4 := by
  set Lu : StrongDual ℝ F := innerSL ℝ u with hLu
  have hmap : (stdGaussian F).map Lu = gaussianReal 0 (‖u‖₊ ^ 2) := by
    rw [IsGaussian.map_eq_gaussianReal Lu, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      innerSL_apply_norm]
    congr 1
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg _)]
  have hmap2 : (gaussianReal 0 1).map (‖u‖ * ·) = gaussianReal 0 (‖u‖₊ ^ 2) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp
  have e1 : ∫ w, ⟪u, w⟫ ^ 4 ∂(stdGaussian F) = ∫ w, (Lu w) ^ 4 ∂(stdGaussian F) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [Lu, innerSL_apply_apply]
  have e2 : ∫ w, (Lu w) ^ 4 ∂(stdGaussian F) = ∫ x, x ^ 4 ∂((stdGaussian F).map Lu) :=
    (integral_map Lu.continuous.aemeasurable (continuous_pow 4).aestronglyMeasurable).symm
  have e3 : ∫ x, x ^ 4 ∂((gaussianReal 0 1).map (‖u‖ * ·)) = ∫ y, (‖u‖ * y) ^ 4 ∂(gaussianReal 0 1) :=
    integral_map (by fun_prop) (continuous_pow 4).aestronglyMeasurable
  have e4 : ∫ y, (‖u‖ * y) ^ 4 ∂(gaussianReal 0 1) = ‖u‖ ^ 4 * 3 := by
    have hm := BcoDim.Vendor.AdversarialBco.Poly.gauss_moment_even 2
    norm_num [Nat.doubleFactorial] at hm
    rw [← hm, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    ring
  rw [e1, e2, hmap, ← hmap2, e3, e4]
  ring

private lemma integral_pow_four_le' {D : F → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ x y, |D x - D y| ≤ K * ‖x - y‖) (h0 : ∫ x, D x ∂(stdGaussian F) = 0) :
    ∫ x, D x ^ 4 ∂(stdGaussian F) ≤ 3 * Real.exp 2 * K ^ 4 := by
  rcases hK.eq_or_lt with hK0 | hK0
  · subst hK0
    have hconst : ∀ x, D x = D 0 := fun x => by
      have h := hD x 0
      rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at h
      exact h
    have hD0 : D 0 = 0 := by
      have e : D = fun _ => D 0 := funext hconst
      rw [e] at h0
      simpa using h0
    have hz : ∫ x, D x ^ 4 ∂(stdGaussian F) = 0 := by
      have e : (fun x => D x ^ 4) = fun _ => (0 : ℝ) := funext fun x => by rw [hconst x, hD0]; norm_num
      rw [e]; simp
    rw [hz]
    positivity
  · exact integral_pow_four_le_of_lip hK0 hD h0

private lemma am_gm_pair {lam X Y : ℝ} (hlam : 0 < lam) : X * Y ≤ (lam * X ^ 2 + lam⁻¹ * Y ^ 2) / 2 := by
  have hne : lam ≠ 0 := hlam.ne'
  have h : lam⁻¹ * (lam * X - Y) ^ 2 = lam * X ^ 2 + lam⁻¹ * Y ^ 2 - 2 * (X * Y) := by
    field_simp
    ring
  have h0 : 0 ≤ lam⁻¹ * (lam * X - Y) ^ 2 := mul_nonneg (inv_nonneg.2 hlam.le) (sq_nonneg _)
  linarith

/-- The norm of a linear map at a point: `‖T w‖² ≤ ‖T‖² (1 + ‖w‖)²`. -/
private lemma norm_clm_sq_le_poly (T : F →L[ℝ] E) (w : F) : ‖T w‖ ^ 2 ≤ ‖T‖ ^ 2 * (1 + ‖w‖) ^ 2 := by
  have h2 : ‖w‖ ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
  have h1 : ‖T w‖ ≤ ‖T‖ * (1 + ‖w‖) := (T.le_opNorm w).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg T))
  calc ‖T w‖ ^ 2 ≤ (‖T‖ * (1 + ‖w‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ‖T‖ ^ 2 * (1 + ‖w‖) ^ 2 := mul_pow _ _ _

/-- The adjoint moves a read on the target to the source: `⟪j, T w⟫ = ⟪T† j, w⟫`. -/
private lemma inner_eq_inner_adjoint (T : F →L[ℝ] E) (j : E) (w : F) :
    ⟪j, T w⟫ = ⟪ContinuousLinearMap.adjoint T j, w⟫ :=
  (ContinuousLinearMap.adjoint_inner_left T w j).symm

/-- `E ⟪u, W⟫² = ‖u‖²`. -/
theorem integral_inner_sq_stdGaussian (u : F) : ∫ w, ⟪u, w⟫ ^ 2 ∂stdGaussian F = ‖u‖ ^ 2 := by
  set L : StrongDual ℝ F := innerSL ℝ u with hL
  have hmean : ∫ w, L w ∂(stdGaussian F) = 0 := integral_strongDual_stdGaussian L
  have hvar := variance_eq_integral (μ := stdGaussian F) L.continuous.measurable.aemeasurable
  rw [variance_dual_stdGaussian, innerSL_apply_norm, hmean] at hvar
  have e : ∫ w, ⟪u, w⟫ ^ 2 ∂(stdGaussian F) = ∫ w, (L w - 0) ^ 2 ∂(stdGaussian F) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp [hL, innerSL_apply_apply]
  rw [e, ← hvar]

/-- A centred `K`-Lipschitz `D` of the standard Gaussian has `E D(W)² ⟪u, W⟫² ≤ 3 e K² ‖u‖²`. -/
theorem integral_sq_mul_inner_sq_le_of_lip {D : F → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ x y, |D x - D y| ≤ K * ‖x - y‖) (h0 : ∫ w, D w ∂stdGaussian F = 0) (u : F) :
    ∫ w, D w ^ 2 * ⟪u, w⟫ ^ 2 ∂stdGaussian F ≤ 3 * Real.exp 1 * K ^ 2 * ‖u‖ ^ 2 := by
  rcases hK.eq_or_lt with hK0 | hK0
  · subst hK0
    have hconst : ∀ x, D x = D 0 := fun x => by
      have h := hD x 0
      rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at h
      exact h
    have hD0 : D 0 = 0 := by
      have e : D = fun _ => D 0 := funext hconst
      rw [e] at h0
      simpa using h0
    have hz : ∀ x, D x = 0 := fun x => by rw [hconst x, hD0]
    simp [hz]
  rcases eq_or_ne u 0 with hu | hu
  · subst hu
    simp
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hlam : 0 < ‖u‖ ^ 2 / (Real.exp 1 * K ^ 2) :=
    div_pos (pow_pos hu' 2) (mul_pos (Real.exp_pos 1) (pow_pos hK0 2))
  set lam : ℝ := ‖u‖ ^ 2 / (Real.exp 1 * K ^ 2) with hlam_def
  have hpt : ∀ w, D w ^ 2 * ⟪u, w⟫ ^ 2 ≤ (lam * D w ^ 4 + lam⁻¹ * ⟪u, w⟫ ^ 4) / 2 := by
    intro w
    calc D w ^ 2 * ⟪u, w⟫ ^ 2 ≤ (lam * (D w ^ 2) ^ 2 + lam⁻¹ * (⟪u, w⟫ ^ 2) ^ 2) / 2 :=
          am_gm_pair hlam
      _ = (lam * D w ^ 4 + lam⁻¹ * ⟪u, w⟫ ^ 4) / 2 := by ring
  have hi1 : Integrable (fun w => D w ^ 2 * ⟪u, w⟫ ^ 2) (stdGaussian F) :=
    integrable_lip_inner (G := D) u (i := 2) (j := 2) hK hD
  have hi4 : Integrable (fun w => D w ^ 4) (stdGaussian F) := integrable_lip_pow (j := 4) hK hD
  have hi4' : Integrable (fun w : F => ⟪u, w⟫ ^ 4) (stdGaussian F) := integrable_inner_pow u 4
  have hl1 : Integrable (fun w => lam * D w ^ 4) (stdGaussian F) := hi4.const_mul lam
  have hl2 : Integrable (fun w : F => lam⁻¹ * ⟪u, w⟫ ^ 4) (stdGaussian F) := hi4'.const_mul lam⁻¹
  have hR : Integrable (fun w => (lam * D w ^ 4 + lam⁻¹ * ⟪u, w⟫ ^ 4) / 2) (stdGaussian F) :=
    (hl1.add hl2).div_const 2
  calc ∫ w, D w ^ 2 * ⟪u, w⟫ ^ 2 ∂(stdGaussian F)
      ≤ ∫ w, (lam * D w ^ 4 + lam⁻¹ * ⟪u, w⟫ ^ 4) / 2 ∂(stdGaussian F) := integral_mono hi1 hR hpt
    _ = (lam * ∫ w, D w ^ 4 ∂(stdGaussian F) + lam⁻¹ * ∫ w, ⟪u, w⟫ ^ 4 ∂(stdGaussian F)) / 2 := by
        rw [integral_div, integral_add hl1 hl2, integral_const_mul, integral_const_mul]
    _ ≤ (lam * (3 * Real.exp 2 * K ^ 4) + lam⁻¹ * (3 * ‖u‖ ^ 4)) / 2 := by
        rw [integral_inner_pow_four_std u]
        have h4 := integral_pow_four_le' hK hD h0
        have h5 := mul_le_mul_of_nonneg_left h4 hlam.le
        linarith
    _ = 3 * Real.exp 1 * K ^ 2 * ‖u‖ ^ 2 := by
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have hne : Real.exp 1 * K ^ 2 ≠ 0 := (mul_pos (Real.exp_pos 1) (pow_pos hK0 2)).ne'
        have hu2 : ‖u‖ ^ 2 ≠ 0 := (pow_pos hu' 2).ne'
        rw [he2, hlam_def]
        field_simp
        ring

/-- `w ↦ ‖T w‖²` is integrable under the standard Gaussian. -/
theorem integrable_norm_clm_sq (T : F →L[ℝ] E) : Integrable (fun w => ‖T w‖ ^ 2) (stdGaussian F) := by
  refine integrable_of_norm_le_poly (T.continuous.norm.pow 2).aestronglyMeasurable (‖T‖ ^ 2) 2 fun w => ?_
  show ‖‖T w‖ ^ 2‖ ≤ ‖T‖ ^ 2 * (1 + ‖w‖) ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_clm_sq_le_poly T w

/-- For `D` `K`-Lipschitz, `w ↦ D w ^ k * ‖T w‖ ^ 2` is integrable under the standard Gaussian. -/
theorem integrable_lip_pow_mul_norm_clm_sq {D : F → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ x y, |D x - D y| ≤ K * ‖x - y‖) (k : ℕ) (T : F →L[ℝ] E) :
    Integrable (fun w => D w ^ k * ‖T w‖ ^ 2) (stdGaussian F) :=
  integrable_lip_pow_mul (G := D) (W := fun w => ‖T w‖ ^ 2) (C := ‖T‖ ^ 2) (i := 2) (j := k) hK hD
    (T.continuous.norm.pow 2) fun w => by
      show |‖T w‖ ^ 2| ≤ ‖T‖ ^ 2 * (1 + ‖w‖) ^ 2
      rw [abs_of_nonneg (sq_nonneg _)]
      exact norm_clm_sq_le_poly T w

/-- A centred `K`-Lipschitz `D` of the standard Gaussian has `E D(W)² ‖T W‖² ≤ 3 e K² E ‖T W‖²`. -/
theorem integral_sq_mul_norm_clm_sq_le {D : F → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ x y, |D x - D y| ≤ K * ‖x - y‖) (h0 : ∫ w, D w ∂stdGaussian F = 0) (T : F →L[ℝ] E) :
    ∫ w, D w ^ 2 * ‖T w‖ ^ 2 ∂stdGaussian F ≤ 3 * Real.exp 1 * K ^ 2 * ∫ w, ‖T w‖ ^ 2 ∂stdGaussian F := by
  -- `‖T w‖² = ∑ j, ⟪T† (b j), w⟫²` over an orthonormal basis `b` of the target
  have hpt : ∀ w, ‖T w‖ ^ 2 = ∑ j, ⟪ContinuousLinearMap.adjoint T (stdOrthonormalBasis ℝ E j), w⟫ ^ 2 := by
    intro w
    rw [← (stdOrthonormalBasis ℝ E).sum_sq_inner_right (T w)]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_eq_inner_adjoint T (stdOrthonormalBasis ℝ E j) w]
  have hsum : ∫ w, ‖T w‖ ^ 2 ∂stdGaussian F
      = ∑ j, ‖ContinuousLinearMap.adjoint T (stdOrthonormalBasis ℝ E j)‖ ^ 2 := by
    calc ∫ w, ‖T w‖ ^ 2 ∂stdGaussian F
        = ∫ w, ∑ j, ⟪ContinuousLinearMap.adjoint T (stdOrthonormalBasis ℝ E j), w⟫ ^ 2 ∂stdGaussian F :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = ∑ j, ∫ w, ⟪ContinuousLinearMap.adjoint T (stdOrthonormalBasis ℝ E j), w⟫ ^ 2 ∂stdGaussian F :=
          integral_finsetSum _ fun j _ => integrable_inner_pow _ 2
      _ = ∑ j, ‖ContinuousLinearMap.adjoint T (stdOrthonormalBasis ℝ E j)‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ => integral_inner_sq_stdGaussian _
  have hpt2 : ∀ w, D w ^ 2 * ‖T w‖ ^ 2
      = ∑ j, D w ^ 2 * ⟪ContinuousLinearMap.adjoint T (stdOrthonormalBasis ℝ E j), w⟫ ^ 2 := by
    intro w
    rw [hpt w, Finset.mul_sum]
  have hint : ∀ j, Integrable (fun w => D w ^ 2 * ⟪ContinuousLinearMap.adjoint T (stdOrthonormalBasis ℝ E j), w⟫ ^ 2)
      (stdGaussian F) :=
    fun j => integrable_lip_inner (G := D) _ (i := 2) (j := 2) hK hD
  calc ∫ w, D w ^ 2 * ‖T w‖ ^ 2 ∂stdGaussian F
      = ∫ w, ∑ j, D w ^ 2 * ⟪ContinuousLinearMap.adjoint T (stdOrthonormalBasis ℝ E j), w⟫ ^ 2 ∂stdGaussian F :=
        integral_congr_ae (Filter.Eventually.of_forall hpt2)
    _ = ∑ j, ∫ w, D w ^ 2 * ⟪ContinuousLinearMap.adjoint T (stdOrthonormalBasis ℝ E j), w⟫ ^ 2
          ∂stdGaussian F := integral_finsetSum _ fun j _ => hint j
    _ ≤ ∑ j, 3 * Real.exp 1 * K ^ 2 * ‖ContinuousLinearMap.adjoint T (stdOrthonormalBasis ℝ E j)‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => integral_sq_mul_inner_sq_le_of_lip hK hD h0 _
    _ = 3 * Real.exp 1 * K ^ 2 * ∑ j, ‖ContinuousLinearMap.adjoint T (stdOrthonormalBasis ℝ E j)‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ = 3 * Real.exp 1 * K ^ 2 * ∫ w, ‖T w‖ ^ 2 ∂stdGaussian F := by rw [hsum]

/-- The antithetic read difference `w ↦ φ(y + sw) - φ(y - sw)` is `2 |s| Λ`-Lipschitz. -/
theorem lip_antiDiff {φ : F → ℝ} {Λ : ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ Λ * ‖x - y‖) (y : F) (s : ℝ) (w w' : F) :
    |(φ (y + s • w) - φ (y - s • w)) - (φ (y + s • w') - φ (y - s • w'))| ≤ 2 * |s| * Λ * ‖w - w'‖ := by
  have h1 : |φ (y + s • w) - φ (y + s • w')| ≤ Λ * (|s| * ‖w - w'‖) := by
    have h := hφ (y + s • w) (y + s • w')
    have e : y + s • w - (y + s • w') = s • (w - w') := by rw [smul_sub]; abel
    rw [e, norm_smul, Real.norm_eq_abs] at h
    exact h
  have h2 : |φ (y - s • w) - φ (y - s • w')| ≤ Λ * (|s| * ‖w - w'‖) := by
    have h := hφ (y - s • w) (y - s • w')
    have e : y - s • w - (y - s • w') = s • (w' - w) := by rw [smul_sub]; abel
    rw [e, norm_smul, Real.norm_eq_abs, norm_sub_rev] at h
    exact h
  have e : (φ (y + s • w) - φ (y - s • w)) - (φ (y + s • w') - φ (y - s • w')) =
      (φ (y + s • w) - φ (y + s • w')) - (φ (y - s • w) - φ (y - s • w')) := by ring
  rw [e, abs_le]
  have ha := abs_le.mp h1
  have hb := abs_le.mp h2
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- `E φ(y - sW) = F_s(y)`: `W` and `-W` have the same law. -/
theorem integral_comp_sub_smul {φ : F → ℝ} (y : F) (s : ℝ) :
    ∫ w, φ (y - s • w) ∂stdGaussian F = smoothed φ s y := by
  unfold smoothed
  have := integral_neg_eq (fun w : F => φ (y + s • w))
  simp only [smul_neg, ← sub_eq_add_neg] at this
  exact this

/-- The antithetic read difference is centred. -/
theorem integral_antiDiff (φ : F → ℝ) (y : F) (s : ℝ) :
    ∫ w, (φ (y + s • w) - φ (y - s • w)) ∂stdGaussian F = 0 := by
  have h2 : ∫ w, (φ (y + s • -w) - φ (y - s • -w)) ∂stdGaussian F
      = ∫ w, (φ (y + s • w) - φ (y - s • w)) ∂stdGaussian F :=
    integral_neg_eq (fun w : F => φ (y + s • w) - φ (y - s • w))
  have e : ∀ w : F, φ (y + s • -w) - φ (y - s • -w) = -(φ (y + s • w) - φ (y - s • w)) := fun w => by
    simp only [smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
    ring
  simp only [e, integral_neg] at h2
  linarith

/-- Stein's identity on the pair: `E (φ(y + sW) - φ(y - sW)) W = 2 s ∇F_s(y)`. -/
theorem integral_antiDiff_smul {φ : F → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hφ : ∀ x y, |φ x - φ y| ≤ Λ * ‖x - y‖)
    (y : F) {s : ℝ} (hs : s ≠ 0) :
    ∫ w, (φ (y + s • w) - φ (y - s • w)) • w ∂stdGaussian F = (2 * s) • steinGrad φ s y := by
  have hi1 : Integrable (fun w => φ (y + s • w) • w) (stdGaussian F) :=
    integrable_comp_affine_smul hΛ hφ y s
  have hi2 : Integrable (fun w => φ (y - s • w) • w) (stdGaussian F) := by
    have h := integrable_comp_affine_smul hΛ hφ y (-s)
    simpa only [neg_smul, ← sub_eq_add_neg] using h
  have hneg : ∫ w, φ (y - s • w) • w ∂stdGaussian F = -∫ w, φ (y + s • w) • w ∂stdGaussian F := by
    have h1 : ∫ w, φ (y + s • -w) • -w ∂stdGaussian F = ∫ w, φ (y + s • w) • w ∂stdGaussian F :=
      integral_neg_eq (fun w : F => φ (y + s • w) • w)
    have e : ∀ w : F, φ (y + s • -w) • -w = -(φ (y - s • w) • w) := fun w => by
      simp only [smul_neg, ← sub_eq_add_neg]
    simp only [e, integral_neg] at h1
    rw [← h1, neg_neg]
  have hsplit : ∫ w, (φ (y + s • w) - φ (y - s • w)) • w ∂stdGaussian F
      = ∫ w, φ (y + s • w) • w ∂stdGaussian F - ∫ w, φ (y - s • w) • w ∂stdGaussian F := by
    rw [← integral_sub hi1 hi2]
    congr 1
    funext w
    rw [sub_smul]
  rw [hsplit, hneg]
  unfold steinGrad
  rw [smul_smul, show 2 * s * s⁻¹ = (2 : ℝ) by rw [mul_assoc, mul_inv_cancel₀ hs, mul_one], two_smul,
    sub_neg_eq_add]

/-- `∫⁻ f(-W) = ∫⁻ f(W)` under the standard Gaussian. -/
theorem lintegral_comp_neg_stdGaussian (f : F → ℝ≥0∞) :
    ∫⁻ w, f (-w) ∂stdGaussian F = ∫⁻ w, f w ∂stdGaussian F :=
  lintegral_isom (LinearIsometryEquiv.neg ℝ (E := F)) f

end BcoDim.Solve
