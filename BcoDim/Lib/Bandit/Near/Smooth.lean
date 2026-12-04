/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Game
public import BcoDim.Vendor.AdversarialBco.Poly.Df2PlayProof
public import BcoDim.Vendor.AdversarialBco.Body.Gauss
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf

@[expose] public section

/-!
# Gaussian smoothing of a Lipschitz convex function

For `e` convex and `K`-Lipschitz on `ℝ^D` and `σ > 0`, the smoothing `smooth e σ y = E e(y + σ W)`, `W` standard
Gaussian on `ℝ^D` (Nesterov and Spokoiny, Found. Comput. Math. 17 (2017), Gaussian smoothing for random
gradient-free methods):

* `smooth_convex`: it is convex;
* `le_smooth`: `e ≤ smooth e σ` (the law of `W` is symmetric and `e` convex);
* `smooth_le`: `smooth e σ y ≤ e y + K σ √D`;
* `smooth_sub_ge`: `smooth e σ x ≥ smooth e σ y + σ⁻¹ E[e(y + σ W) ⟪W, x - y⟫]`, the first-order condition at the
  gradient of Stein's form, read from `BcoDim.Vendor.AdversarialBco.Poly.lemmaUBPrime_holds` (the derivatives of the surrogate of
  arXiv 2302.05371 at `λ = 1/2`, mean `0`, covariance `4 σ² I`).

Moments of `W`: `E ‖W‖² = D`, `E ‖W‖⁴ = D² + 2D` (`integral_norm_four`), from `BcoDim.Vendor.AdversarialBco.Body.gauss_moments`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

namespace BcoDim.Lib.Bandit

variable {D : ℕ}

/-- The standard Gaussian law on `ℝ^D`. -/
noncomputable abbrev gaussW (D : ℕ) : Measure (Euc D) := stdGaussian (Euc D)

/-! ### Integrability under the Gaussian -/

theorem integrable_norm_pow_gaussW (k : ℕ) : Integrable (fun w : Euc D => ‖w‖ ^ k) (gaussW D) :=
  BcoDim.Vendor.AdversarialBco.Poly.Df2Play.integrable_norm_pow_stdGaussian D k

theorem integrable_one_add_norm_pow_gaussW (k : ℕ) :
    Integrable (fun w : Euc D => (1 + ‖w‖) ^ k) (gaussW D) := by
  refine (((integrable_const (1 : ℝ)).add (integrable_norm_pow_gaussW k)).const_mul (2 ^ k)).mono' ?_ ?_
  · exact (continuous_const.add continuous_norm).pow k |>.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have ht := norm_nonneg w
    rcases le_total ‖w‖ 1 with h1 | h1
    · calc (1 + ‖w‖) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ ≤ 2 ^ k * (1 + ‖w‖ ^ k) := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht k])
    · calc (1 + ‖w‖) ^ k ≤ (2 * ‖w‖) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ = 2 ^ k * ‖w‖ ^ k := mul_pow 2 ‖w‖ k
        _ ≤ 2 ^ k * (1 + ‖w‖ ^ k) := by gcongr; linarith

/-- A function of polynomial growth is integrable under the Gaussian. -/
theorem integrable_of_le_poly {F : Euc D → ℝ} (hF : AEStronglyMeasurable F (gaussW D)) (C : ℝ) (k : ℕ)
    (h : ∀ w, |F w| ≤ C * (1 + ‖w‖) ^ k) : Integrable F (gaussW D) :=
  ((integrable_one_add_norm_pow_gaussW k).const_mul C).mono' hF
    (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact h w)

/-- The growth of a Lipschitz function. -/
theorem abs_le_of_lip {e : Euc D → ℝ} {K : ℝ≥0} (he : LipschitzWith K e) (x : Euc D) :
    |e x| ≤ (|e 0| + K) * (1 + ‖x‖) := by
  have h := he.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at h
  have h1 : |e x| ≤ |e 0| + K * ‖x‖ := by
    have := abs_sub_abs_le_abs_sub (e x) (e 0)
    linarith
  have h2 : 0 ≤ |e 0| := abs_nonneg _
  have h3 : (0 : ℝ) ≤ K := K.2
  nlinarith [norm_nonneg x]

theorem continuous_shift {e : Euc D → ℝ} {K : ℝ≥0} (he : LipschitzWith K e) (y : Euc D) (σ : ℝ) :
    Continuous fun w : Euc D => e (y + σ • w) :=
  he.continuous.comp (continuous_const.add (continuous_id.const_smul σ))

theorem abs_shift_le {e : Euc D → ℝ} {K : ℝ≥0} (he : LipschitzWith K e) (y : Euc D) (σ : ℝ) (w : Euc D) :
    |e (y + σ • w)| ≤ (|e 0| + K) * (1 + ‖y‖) * (1 + |σ|) * (1 + ‖w‖) := by
  have h := abs_le_of_lip he (y + σ • w)
  have hn : ‖y + σ • w‖ ≤ ‖y‖ + |σ| * ‖w‖ := by
    calc ‖y + σ • w‖ ≤ ‖y‖ + ‖σ • w‖ := norm_add_le _ _
      _ = ‖y‖ + |σ| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hC : 0 ≤ |e 0| + K := add_nonneg (abs_nonneg _) K.2
  have hy := norm_nonneg y
  have hw := norm_nonneg w
  have hs := abs_nonneg σ
  calc |e (y + σ • w)| ≤ (|e 0| + K) * (1 + ‖y + σ • w‖) := h
    _ ≤ (|e 0| + K) * ((1 + ‖y‖) * (1 + |σ|) * (1 + ‖w‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        nlinarith [mul_nonneg hy hs, mul_nonneg hy hw, mul_nonneg (mul_nonneg hy hs) hw]
    _ = _ := by ring

theorem integrable_shift {e : Euc D → ℝ} {K : ℝ≥0} (he : LipschitzWith K e) (y : Euc D) (σ : ℝ) :
    Integrable (fun w : Euc D => e (y + σ • w)) (gaussW D) :=
  integrable_of_le_poly (continuous_shift he y σ).aestronglyMeasurable _ 1 fun w => by
    rw [pow_one]; exact abs_shift_le he y σ w

theorem integrable_shift_mul_inner {e : Euc D → ℝ} {K : ℝ≥0} (he : LipschitzWith K e) (y : Euc D) (σ : ℝ)
    (u : Euc D) : Integrable (fun w : Euc D => e (y + σ • w) * ⟪w, u⟫) (gaussW D) := by
  refine integrable_of_le_poly ((continuous_shift he y σ).mul (continuous_id.inner continuous_const)).aestronglyMeasurable
    ((|e 0| + K) * (1 + ‖y‖) * (1 + |σ|) * ‖u‖) 2 fun w => ?_
  rw [abs_mul]
  have h1 := abs_shift_le he y σ w
  have h2 := abs_real_inner_le_norm w u
  have hC : 0 ≤ (|e 0| + K) * (1 + ‖y‖) * (1 + |σ|) :=
    mul_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) K.2) (by positivity)) (by positivity)
  have hw := norm_nonneg w
  have hu := norm_nonneg u
  calc |e (y + σ • w)| * |⟪w, u⟫| ≤ ((|e 0| + K) * (1 + ‖y‖) * (1 + |σ|) * (1 + ‖w‖)) * (‖w‖ * ‖u‖) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ ≤ ((|e 0| + K) * (1 + ‖y‖) * (1 + |σ|) * (1 + ‖w‖)) * ((1 + ‖w‖) * ‖u‖) := by
        gcongr; linarith
    _ = _ := by ring

/-! ### Symmetry of the Gaussian -/

theorem integral_neg_gaussW (F : Euc D → ℝ) : ∫ w, F (-w) ∂(gaussW D) = ∫ w, F w ∂(gaussW D) := by
  have hmap : (gaussW D).map (LinearIsometryEquiv.neg ℝ (E := Euc D)) = gaussW D :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := Euc D))
  have h := integral_map_equiv (μ := gaussW D) (LinearIsometryEquiv.neg ℝ (E := Euc D)).toHomeomorph.toMeasurableEquiv F
  rw [show ((LinearIsometryEquiv.neg ℝ (E := Euc D)).toHomeomorph.toMeasurableEquiv : Euc D → Euc D) =
    LinearIsometryEquiv.neg ℝ (E := Euc D) from rfl, hmap] at h
  rw [h]
  rfl

/-! ### The smoothing -/

/-- `E e(y + σ W)`. -/
noncomputable def smooth (e : Euc D → ℝ) (σ : ℝ) (y : Euc D) : ℝ := ∫ w, e (y + σ • w) ∂(gaussW D)

variable {e : Euc D → ℝ} {K : ℝ≥0} (he : LipschitzWith K e) (hc : ConvexOn ℝ Set.univ e) (σ : ℝ)
include he

theorem smooth_eq_half (y : Euc D) :
    smooth e σ y = ∫ w, (e (y + σ • w) + e (y - σ • w)) / 2 ∂(gaussW D) := by
  have hneg := integral_neg_gaussW (D := D) fun w => e (y + σ • w)
  simp only [smul_neg, ← sub_eq_add_neg] at hneg
  rw [integral_div, integral_add (integrable_shift he y σ) ?_, hneg]
  · unfold smooth; ring
  · have := integrable_shift he y (-σ)
    simpa only [neg_smul, ← sub_eq_add_neg] using this

include hc in
theorem smooth_convex : ConvexOn ℝ Set.univ (smooth e σ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold smooth
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((integrable_shift he x σ).const_mul a)
    ((integrable_shift he y σ).const_mul b)]
  refine integral_mono (integrable_shift he _ σ) (((integrable_shift he x σ).const_mul a).add
    ((integrable_shift he y σ).const_mul b)) fun w => ?_
  have hpt : a • x + b • y + σ • w = a • (x + σ • w) + b • (y + σ • w) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul a b (σ • w), hab, one_smul]
  dsimp only
  rw [hpt]
  exact hc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

include hc in
theorem le_smooth (y : Euc D) : e y ≤ smooth e σ y := by
  rw [smooth_eq_half he σ y]
  have hint : Integrable (fun w => (e (y + σ • w) + e (y - σ • w)) / 2) (gaussW D) := by
    refine ((integrable_shift he y σ).add ?_).div_const 2
    have := integrable_shift he y (-σ)
    simpa only [neg_smul, ← sub_eq_add_neg] using this
  calc e y = ∫ _ : Euc D, e y ∂(gaussW D) := by rw [integral_const, probReal_univ, one_smul]
    _ ≤ _ := integral_mono (integrable_const _) hint fun w => by
        have h := hc.2 (Set.mem_univ (y + σ • w)) (Set.mem_univ (y - σ • w)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have hpt : (1 / 2 : ℝ) • (y + σ • w) + (1 / 2 : ℝ) • (y - σ • w) = y := by
          rw [smul_add, smul_sub, add_add_sub_cancel, ← add_smul]; norm_num
        rw [hpt, smul_eq_mul, smul_eq_mul] at h
        dsimp only
        linarith

omit he in
/-- `E ‖W‖ ≤ √D`. -/
theorem integral_norm_le_sqrt : ∫ w, ‖w‖ ∂(gaussW D) ≤ Real.sqrt D := by
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    have : ∀ w : Euc 0, ‖w‖ = 0 := fun w => by
      rw [norm_eq_zero]; exact Subsingleton.elim w 0
    simp only [this, integral_zero, Nat.cast_zero, Real.sqrt_zero, le_refl]
  · have hs : 0 < Real.sqrt D := Real.sqrt_pos.2 (Nat.cast_pos.2 hD)
    have hss : Real.sqrt D ^ 2 = D := Real.sq_sqrt (Nat.cast_nonneg D)
    have h2 : ∫ w, ‖w‖ ^ 2 ∂(gaussW D) = D := (BcoDim.Vendor.AdversarialBco.Body.gauss_moments D).1
    have hbound : ∀ w : Euc D, ‖w‖ ≤ (‖w‖ ^ 2 + D) / (2 * Real.sqrt D) := fun w => by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (‖w‖ - Real.sqrt D)]
    calc ∫ w, ‖w‖ ∂(gaussW D) ≤ ∫ w, (‖w‖ ^ 2 + D) / (2 * Real.sqrt D) ∂(gaussW D) :=
          integral_mono (by simpa using integrable_norm_pow_gaussW (D := D) 1)
            (((integrable_norm_pow_gaussW 2).add (integrable_const _)).div_const _) hbound
      _ = (D + D) / (2 * Real.sqrt D) := by
          rw [integral_div, integral_add (integrable_norm_pow_gaussW 2) (integrable_const _), h2,
            integral_const, probReal_univ, one_smul]
      _ = Real.sqrt D := by
          field_simp
          nlinarith [hss]

theorem smooth_le (hσ : 0 ≤ σ) (y : Euc D) : smooth e σ y ≤ e y + K * σ * Real.sqrt D := by
  have hb : ∀ w : Euc D, e (y + σ • w) ≤ e y + K * σ * ‖w‖ := fun w => by
    have h := he.dist_le_mul (y + σ • w) y
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ] at h
    have := le_abs_self (e (y + σ • w) - e y)
    nlinarith
  have hK : (0 : ℝ) ≤ K * σ := mul_nonneg K.2 hσ
  calc smooth e σ y ≤ ∫ w, (e y + K * σ * ‖w‖) ∂(gaussW D) :=
        integral_mono (integrable_shift he y σ)
          ((integrable_const _).add ((by simpa using integrable_norm_pow_gaussW (D := D) 1 :
            Integrable (fun w : Euc D => ‖w‖) (gaussW D)).const_mul _)) hb
    _ = e y + K * σ * ∫ w, ‖w‖ ∂(gaussW D) := by
        rw [integral_add (integrable_const _) ((by simpa using integrable_norm_pow_gaussW (D := D) 1 :
            Integrable (fun w : Euc D => ‖w‖) (gaussW D)).const_mul _), integral_const, probReal_univ,
          one_smul, integral_const_mul]
    _ ≤ e y + K * σ * Real.sqrt D := by
        have := integral_norm_le_sqrt (D := D)
        nlinarith

/-! ### The first-order condition -/

/-- The linear map `c • id`. -/
noncomputable abbrev scal (c : ℝ) : Euc D →L[ℝ] Euc D := c • ContinuousLinearMap.id ℝ (Euc D)

omit he in
theorem scal_apply (c : ℝ) (w : Euc D) : scal c w = c • w := rfl

omit he in
theorem adjoint_scal (c : ℝ) : ContinuousLinearMap.adjoint (scal (D := D) c) = scal c := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (scal c) (scal c)).2 fun x y => ?_).symm
  rw [scal_apply, scal_apply, real_inner_smul_left, real_inner_smul_right]

omit he in
theorem surr_point (y w : Euc D) :
    (1 - 1 / 2 : ℝ) • ((0 : Euc D) + scal (2 * σ) w) + (1 / 2 : ℝ) • ((2 : ℝ) • y) = y + σ • w := by
  rw [zero_add, scal_apply]
  module

omit he in
theorem smooth_eq_surr (y : Euc D) :
    smooth e σ y = (BcoDim.Vendor.AdversarialBco.Poly.df2Surr e 0 (scal (2 * σ)) (1 / 2) ((2 : ℝ) • y) +
      ∫ w, e (scal (2 * σ) w) ∂(gaussW D)) / 2 := by
  have h2 : ∫ g, e ((1 - 1 / 2 : ℝ) • ((0 : Euc D) + scal (2 * σ) g) + (1 / 2 : ℝ) • ((2 : ℝ) • y)) ∂(gaussW D) =
      smooth e σ y :=
    integral_congr_ae (Filter.Eventually.of_forall fun w => by simp only [surr_point])
  have h1 : ∫ g, e ((0 : Euc D) + scal (2 * σ) g) ∂(gaussW D) = ∫ w, e (scal (2 * σ) w) ∂(gaussW D) := by
    simp only [zero_add]
  unfold BcoDim.Vendor.AdversarialBco.Poly.df2Surr
  rw [h2, h1]
  ring

theorem smooth_fderiv (hσ : 0 < σ) (y v : Euc D) :
    HasDerivAt (fun t : ℝ => smooth e σ (y + t • v))
      (σ⁻¹ * ∫ w, e (y + σ • w) * ⟪w, v⟫ ∂(gaussW D)) 0 := by
  set s := BcoDim.Vendor.AdversarialBco.Poly.df2Surr e 0 (scal (D := D) (2 * σ)) (1 / 2) with hs
  set C := ∫ w, e (scal (D := D) (2 * σ) w) ∂(gaussW D) with hC
  have hσ2 : 2 * σ ≠ 0 := by positivity
  have hPm : (scal (D := D) ((2 * σ)⁻¹ ^ 2)).comp ((scal (2 * σ)).comp
      (ContinuousLinearMap.adjoint (scal (2 * σ)))) = ContinuousLinearMap.id ℝ _ := by
    rw [adjoint_scal]
    refine ContinuousLinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, scal_apply, scal_apply, scal_apply,
      smul_smul, smul_smul, ContinuousLinearMap.id_apply]
    rw [show (2 * σ)⁻¹ ^ 2 * (2 * σ) * (2 * σ) = 1 by field_simp, one_smul]
  have hU := BcoDim.Vendor.AdversarialBco.Poly.lemmaUBPrime_holds D e 0 (scal (2 * σ)) (scal ((2 * σ)⁻¹ ^ 2)) (1 / 2)
    (|e 0| + K) (by norm_num) (by norm_num) he.continuous.measurable (fun z => abs_le_of_lip he z) hPm
  have hdiff : HasFDerivAt s (fderiv ℝ s ((2 : ℝ) • y)) ((2 : ℝ) • y) :=
    ((hU.1.differentiable (by norm_num)) _).hasFDerivAt
  have hp : HasDerivAt (fun t : ℝ => (2 : ℝ) • (y + t • v)) ((2 : ℝ) • v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    exact h1.const_smul (2 : ℝ)
  have hcomp := hdiff.comp_hasDerivAt_of_eq (0 : ℝ) hp (by simp)
  have hfun : (fun t : ℝ => smooth e σ (y + t • v)) = fun t => (s ((2 : ℝ) • (y + t • v)) + C) / 2 :=
    funext fun t => smooth_eq_surr σ (y + t • v)
  rw [hfun]
  refine ((hcomp.add_const C).div_const 2).congr_deriv ?_
  have hF := (hU.2 ((2 : ℝ) • y) v v).1
  rw [ContinuousLinearMap.map_smul, hF, smul_eq_mul]
  have hint : ∀ g : Euc D, ((1 - 1 / 2 : ℝ) ^ 2)⁻¹ * e ((1 - 1 / 2 : ℝ) • ((0 : Euc D) + scal (2 * σ) g) +
      (1 / 2 : ℝ) • ((2 : ℝ) • y)) * ⟪scal ((2 * σ)⁻¹ ^ 2) ((1 - 1 / 2 : ℝ) • scal (2 * σ) g), v⟫ =
      σ⁻¹ * (e (y + σ • g) * ⟪g, v⟫) := by
    intro g
    rw [surr_point, scal_apply, scal_apply, smul_smul, smul_smul, real_inner_smul_left]
    field_simp
    ring
  simp_rw [hint]
  rw [integral_const_mul]
  ring

include hc in
/-- The first-order condition of the smoothing at the gradient of Stein's form. -/
theorem smooth_sub_ge (hσ : 0 < σ) (x y : Euc D) :
    smooth e σ y + σ⁻¹ * ∫ w, e (y + σ • w) * ⟪w, x - y⟫ ∂(gaussW D) ≤ smooth e σ x := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => smooth e σ (y + t • (x - y))) := by
    have h := (smooth_convex he hc σ).comp_affineMap (AffineMap.lineMap y x)
    simp only [Set.preimage_univ] at h
    refine h.congr fun t _ => ?_
    simp only [Function.comp_apply, AffineMap.lineMap_apply_module']
    rw [add_comm]
  have hs := hconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one
    (smooth_fderiv he σ hσ y (x - y))
  rw [slope_def_field] at hs
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hs
  linarith

/-! ### Moments -/

omit he in
theorem integral_norm_sq : ∫ w, ‖w‖ ^ 2 ∂(gaussW D) = D := (BcoDim.Vendor.AdversarialBco.Body.gauss_moments D).1

omit he in
theorem integral_norm_four : ∫ w, ‖w‖ ^ 4 ∂(gaussW D) = (D : ℝ) ^ 2 + 2 * D := by
  have h : ∫ w, (‖w‖ ^ 2 - (D : ℝ) - 1) ^ 2 ∂(gaussW D) = 2 * (D : ℝ) + 1 :=
    (BcoDim.Vendor.AdversarialBco.Body.gauss_moments D).2
  have hexp : (fun w : Euc D => (‖w‖ ^ 2 - (D : ℝ) - 1) ^ 2) =
      fun w => ‖w‖ ^ 4 + (-(2 * ((D : ℝ) + 1)) * ‖w‖ ^ 2 + ((D : ℝ) + 1) ^ 2) :=
    funext fun w => by ring
  have hi2 : Integrable (fun w : Euc D => -(2 * ((D : ℝ) + 1)) * ‖w‖ ^ 2) (gaussW D) :=
    (integrable_norm_pow_gaussW 2).const_mul _
  have hi : Integrable (fun w : Euc D => -(2 * ((D : ℝ) + 1)) * ‖w‖ ^ 2 + ((D : ℝ) + 1) ^ 2) (gaussW D) :=
    hi2.add (integrable_const _)
  rw [hexp, integral_add (integrable_norm_pow_gaussW 4) hi, integral_add hi2 (integrable_const _),
    integral_const_mul, integral_norm_sq, integral_const, probReal_univ, one_smul] at h
  linarith

end BcoDim.Lib.Bandit
