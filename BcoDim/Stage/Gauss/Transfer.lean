/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Defs
public import BcoDim.Vendor.AdversarialBco.Poly.Df2SIFactsCore
public import Mathlib.Analysis.Convex.Integral

@[expose] public section

/-!
# Gaussian toolbox: isometries, scaled Gaussians, integrability

The objects of the stage live on a finite-dimensional real inner product space `E`; `stdGaussian E` is Mathlib's.

* `measurePreserving_isom`: a linear isometry equivalence carries `stdGaussian E` to `stdGaussian F`
  (Mathlib's `stdGaussian_map`); so integrals move to coordinates (`coordIso E : E ≃ₗᵢ EuclideanSpace`) and are
  invariant under `w ↦ -w`.
* `gaussianScaled σ` of Count/Defs.lean is the image of `stdGaussian E` under `w ↦ σ w`.
* Integrability under `stdGaussian E` of every function of polynomial growth (`integrable_of_norm_le_poly`), of a
  Lipschitz function composed with an affine map, and of `exp (t ⟪h, x⟫)`; the moments `E ‖W‖² = n`,
  `E ⟪W, v⟫ = 0`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

section Isom

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem measurePreserving_isom (f : E ≃ₗᵢ[ℝ] F) : MeasurePreserving f (stdGaussian E) (stdGaussian F) :=
  ⟨f.continuous.measurable, stdGaussian_map f⟩

theorem integral_isom {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E ≃ₗᵢ[ℝ] F) (g : F → G) :
    ∫ x, g (f x) ∂stdGaussian E = ∫ y, g y ∂stdGaussian F :=
  (measurePreserving_isom f).integral_comp f.toHomeomorph.measurableEmbedding g

theorem lintegral_isom (f : E ≃ₗᵢ[ℝ] F) (g : F → ℝ≥0∞) :
    ∫⁻ x, g (f x) ∂stdGaussian E = ∫⁻ y, g y ∂stdGaussian F :=
  (measurePreserving_isom f).lintegral_comp_emb f.toHomeomorph.measurableEmbedding g

theorem integrable_isom_iff {G : Type*} [NormedAddCommGroup G] (f : E ≃ₗᵢ[ℝ] F) {g : F → G} :
    Integrable (fun x => g (f x)) (stdGaussian E) ↔ Integrable g (stdGaussian F) :=
  (measurePreserving_isom f).integrable_comp_emb f.toHomeomorph.measurableEmbedding

theorem integral_neg_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : E → G) :
    ∫ x, g (-x) ∂stdGaussian E = ∫ x, g x ∂stdGaussian E :=
  integral_isom (LinearIsometryEquiv.neg ℝ) g

end Isom

section Coord

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Coordinates in the standard orthonormal basis, a linear isometry onto `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordIso : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (stdOrthonormalBasis ℝ E).repr

end Coord

section Integrable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem integrable_norm_pow_std (k : ℕ) : Integrable (fun x : E => ‖x‖ ^ k) (stdGaussian E) :=
  (IsGaussian.memLp_id (stdGaussian E) k (ENNReal.natCast_ne_top k)).integrable_norm_pow'

theorem one_add_pow_le' (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : (1 + t) ^ k ≤ 2 ^ k * (1 + t ^ k) := by
  rcases le_total t 1 with h1 | h1
  · calc (1 + t) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ ≤ 2 ^ k * (1 + t ^ k) := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht k])
  · calc (1 + t) ^ k ≤ (2 * t) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 2 ^ k * t ^ k := mul_pow 2 t k
      _ ≤ 2 ^ k * (1 + t ^ k) := by gcongr; linarith

theorem integrable_one_add_norm_pow (k : ℕ) :
    Integrable (fun x : E => (1 + ‖x‖) ^ k) (stdGaussian E) := by
  refine (((integrable_const (1 : ℝ)).add (integrable_norm_pow_std k)).const_mul (2 ^ k)).mono' ?_ ?_
  · exact ((continuous_const.add continuous_norm).pow k).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_add_pow_le' k (norm_nonneg x)

/-- A function of polynomial growth `‖f x‖ ≤ C (1 + ‖x‖)^k` is integrable under `stdGaussian E`. -/
theorem integrable_of_norm_le_poly {G : Type*} [NormedAddCommGroup G] {f : E → G}
    (hf : AEStronglyMeasurable f (stdGaussian E)) (C : ℝ) (k : ℕ) (h : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k) :
    Integrable f (stdGaussian E) :=
  ((integrable_one_add_norm_pow k).const_mul C).mono' hf (Filter.Eventually.of_forall h)

/-- A function `φ` with `|φ x - φ y| ≤ L ‖x - y‖` grows at most linearly. -/
theorem abs_le_of_lip {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (x : E) :
    |φ x| ≤ (|φ 0| + L) * (1 + ‖x‖) := by
  have h := hφ x 0
  rw [sub_zero] at h
  have := abs_sub_abs_le_abs_sub (φ x) (φ 0)
  nlinarith [abs_nonneg (φ 0), norm_nonneg x]

theorem continuous_of_lip {φ : E → ℝ} {L : ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) : Continuous φ := by
  rcases le_or_gt L 0 with hL | hL
  · have hc : ∀ x y, φ x = φ y := fun x y => by
      have := hφ x y
      have h0 : L * ‖x - y‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL (norm_nonneg _)
      have := abs_nonneg (φ x - φ y)
      have : |φ x - φ y| = 0 := le_antisymm (by linarith) this
      linarith [abs_eq_zero.mp this]
    have : φ = fun _ => φ 0 := funext fun x => hc x 0
    rw [this]; exact continuous_const
  · refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hL.le⟩) fun x y => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    exact hφ x y

theorem lipschitzWith_of_lip {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) :
    LipschitzWith ⟨L, hL⟩ φ :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, dist_eq_norm]
    exact hφ x y

/-- `w ↦ φ (y + s w)` grows at most linearly. -/
theorem abs_comp_affine_le {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (y : E) (s : ℝ) (w : E) :
    |φ (y + s • w)| ≤ (|φ 0| + L) * (1 + ‖y‖) * (1 + |s|) * (1 + ‖w‖) := by
  have h := abs_le_of_lip hL hφ (y + s • w)
  have h1 : 1 + ‖y + s • w‖ ≤ (1 + ‖y‖) * (1 + |s|) * (1 + ‖w‖) := by
    have := norm_add_le y (s • w)
    rw [norm_smul, Real.norm_eq_abs] at this
    nlinarith [norm_nonneg y, norm_nonneg w, abs_nonneg s, mul_nonneg (norm_nonneg y) (abs_nonneg s),
      mul_nonneg (mul_nonneg (norm_nonneg y) (abs_nonneg s)) (norm_nonneg w),
      mul_nonneg (norm_nonneg y) (norm_nonneg w), mul_nonneg (abs_nonneg s) (norm_nonneg w)]
  calc |φ (y + s • w)| ≤ (|φ 0| + L) * (1 + ‖y + s • w‖) := h
    _ ≤ (|φ 0| + L) * ((1 + ‖y‖) * (1 + |s|) * (1 + ‖w‖)) := by
        gcongr
    _ = _ := by ring

theorem integrable_comp_affine {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (y : E) (s : ℝ) : Integrable (fun w => φ (y + s • w)) (stdGaussian E) := by
  refine integrable_of_norm_le_poly ?_ ((|φ 0| + L) * (1 + ‖y‖) * (1 + |s|)) 1 fun w => ?_
  · exact ((continuous_of_lip hφ).comp (continuous_const.add (continuous_const.smul continuous_id)))
      |>.aestronglyMeasurable
  · rw [Real.norm_eq_abs, pow_one]; exact abs_comp_affine_le hL hφ y s w

/-- `w ↦ φ (y + s w) • w` is integrable. -/
theorem integrable_comp_affine_smul {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (y : E) (s : ℝ) :
    Integrable (fun w => φ (y + s • w) • w) (stdGaussian E) := by
  refine integrable_of_norm_le_poly ?_ ((|φ 0| + L) * (1 + ‖y‖) * (1 + |s|)) 2 fun w => ?_
  · exact (((continuous_of_lip hφ).comp (continuous_const.add (continuous_const.smul continuous_id))).smul
      continuous_id).aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs]
    have h := abs_comp_affine_le hL hφ y s w
    have hw : ‖w‖ ≤ 1 + ‖w‖ := by linarith
    calc |φ (y + s • w)| * ‖w‖ ≤ ((|φ 0| + L) * (1 + ‖y‖) * (1 + |s|) * (1 + ‖w‖)) * (1 + ‖w‖) :=
          mul_le_mul h hw (norm_nonneg _) (le_trans (abs_nonneg _) h)
      _ = _ := by ring

theorem integrable_exp_inner_std (h : E) (t : ℝ) :
    Integrable (fun x => Real.exp (t * ⟪h, x⟫)) (stdGaussian E) := by
  let Lh : StrongDual ℝ E := innerSL ℝ h
  have hi : Integrable (fun x : ℝ => Real.exp (t * x)) ((stdGaussian E).map Lh) := by
    rw [IsGaussian.map_eq_gaussianReal Lh]
    exact integrable_exp_mul_gaussianReal t
  exact hi.comp_aemeasurable Lh.continuous.aemeasurable

theorem integrable_inner_std (v : E) : Integrable (fun x : E => ⟪v, x⟫) (stdGaussian E) := by
  refine integrable_of_norm_le_poly (by fun_prop) ‖v‖ 1 fun x => ?_
  rw [Real.norm_eq_abs, pow_one]
  calc |⟪v, x⟫| ≤ ‖v‖ * ‖x‖ := abs_real_inner_le_norm v x
    _ ≤ ‖v‖ * (1 + ‖x‖) := by gcongr; linarith

theorem integral_inner_std (v : E) : ∫ x, ⟪v, x⟫ ∂stdGaussian E = 0 := by
  have h := integral_inner (𝕜 := ℝ) (μ := stdGaussian E) (f := id) IsGaussian.integrable_id v
  simp only [id] at h
  rw [h, integral_id_stdGaussian, inner_zero_right]

theorem integral_norm_sq_std : ∫ x, ‖x‖ ^ 2 ∂stdGaussian E = Module.finrank ℝ E := by
  have h := integral_isom (coordIso E) (fun y => ‖y‖ ^ 2)
  simp only [LinearIsometryEquiv.norm_map] at h
  rw [h]
  exact BcoDim.Vendor.AdversarialBco.Poly.SIF.integral_norm_sq

theorem integral_norm_le_sqrt : ∫ x, ‖x‖ ∂stdGaussian E ≤ Real.sqrt (Module.finrank ℝ E) := by
  have hint : Integrable (fun x : E => ‖x‖) (stdGaussian E) := by
    simpa using integrable_norm_pow_std (E := E) 1
  have h2 : (∫ x, ‖x‖ ∂stdGaussian E) ^ 2 ≤ ∫ x, ‖x‖ ^ 2 ∂stdGaussian E := by
    have := ConvexOn.map_integral_le (g := fun t : ℝ => t ^ 2) (s := Set.univ) (μ := stdGaussian E)
      (f := fun x => ‖x‖) (Even.convexOn_pow even_two)
      (continuous_pow 2).continuousOn isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
      hint (by simpa [Function.comp_def] using integrable_norm_pow_std (E := E) 2)
    simpa using this
  rw [integral_norm_sq_std] at h2
  exact Real.le_sqrt_of_sq_le h2

end Integrable

section Scaled

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open BcoDim.Count

instance isProbabilityMeasure_gaussianScaled (σ : ℝ) : IsProbabilityMeasure (gaussianScaled (E := E) σ) := by
  unfold gaussianScaled
  infer_instance

theorem integral_gaussianScaled {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {σ : ℝ} (hσ : σ ≠ 0)
    (g : E → G) : ∫ x, g x ∂gaussianScaled σ = ∫ w, g (σ • w) ∂stdGaussian E := by
  unfold gaussianScaled
  exact (Homeomorph.smulOfNeZero σ hσ).measurableEmbedding.integral_map g

theorem integrable_gaussianScaled_iff {G : Type*} [NormedAddCommGroup G] {σ : ℝ} (hσ : σ ≠ 0) {g : E → G} :
    Integrable g (gaussianScaled σ) ↔ Integrable (fun w => g (σ • w)) (stdGaussian E) := by
  unfold gaussianScaled
  exact (Homeomorph.smulOfNeZero σ hσ).measurableEmbedding.integrable_map_iff

end Scaled

end BcoDim.Stage
