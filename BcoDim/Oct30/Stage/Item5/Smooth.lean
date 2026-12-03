/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.Item5.Rot
public import BcoDim.Oct30.Stage.BatchUla.Contract

@[expose] public section

/-!
# Item 5 of Lemma 5.6 of the paper: Gaussian smoothing at two scales

For a convex `ℓ`-Lipschitz `φ`, with `f̂_s = smoothed φ s` and `∇f̂_s = steinGrad φ s`, the rotation of a pair of
independent standard Gaussians (Rot.lean) gives, with no derivative of `φ`:

* `E f̂_s(w + σξ) = f̂_r(w)` and `E ∇f̂_t(w + σξ) = ∇f̂_r(w)`, `r = √(s² + σ²)` (`integral_smoothed_shift`,
  `integral_steinGrad_shift`);
* the heat bound `E f̂_s(w + σξ) - f̂_s(w) ≤ (σ²/(2s)) ℓ √n` (`integral_smoothed_shift_sub_le`);
* the Stein bound `E⟨∇f̂_s(w + σξ), ξ⟩ ≤ (σ/u) ℓ √n` for `s² = t² + u²` (`integral_inner_steinGrad_le`), which
  stands for `σ E Δf̂_s ≤ σ ℓ √n/s` ;
* the bias bound `‖E ∇f̂_s(w + σξ) - ∇f̂_s(w)‖ ≤ √(2/π) (ℓ/t) (σ²/(2u)) √n` (`norm_integral_steinGrad_sub_le`), which
  stands for the bound through `∇Δf̂`.

These are the three Gaussian inputs of the dyadic bound and the moment bound in the form the Lean route uses.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Oct30.Stage

open BcoDim.Oct30.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- A continuous function of quadratic growth is integrable under `N(0, I) ⊗ N(0, I)`. -/
theorem integrable_std2 {F : Type*} [NormedAddCommGroup F] {f : E × E → F} (hf : Continuous f) (A : ℝ)
    (h : ∀ p, ‖f p‖ ≤ A * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) :
    Integrable f ((stdGaussian E).prod (stdGaussian E)) := by
  have h1 : Integrable (fun p : E × E => ‖p.1‖ ^ 2) ((stdGaussian E).prod (stdGaussian E)) :=
    (integrable_norm_pow_std 2).comp_fst _
  have h2 : Integrable (fun p : E × E => ‖p.2‖ ^ 2) ((stdGaussian E).prod (stdGaussian E)) :=
    (integrable_norm_pow_std 2).comp_snd _
  exact ((((integrable_const (1 : ℝ)).add h1).add h2).const_mul A).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => (h p).trans_eq rfl)

/-- Quadratic growth of `φ(w + a x + b y)` and of `φ(w + a x + b y) y`. -/
theorem lip_growth {φ : E → ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hφ : ∀ x y, |φ x - φ y| ≤ ℓ * ‖x - y‖) (w : E) (a b : ℝ)
    (x y : E) :
    |φ (w + a • x + b • y)| ≤ (|φ 0| + ℓ) * (1 + ‖w‖) * (1 + |a| + |b|) * 2 * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ∧
      |φ (w + a • x + b • y)| * ‖y‖ ≤
        (|φ 0| + ℓ) * (1 + ‖w‖) * (1 + |a| + |b|) * 2 * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h0 := abs_le_of_lip hℓ hφ (w + a • x + b • y)
  have hn : ‖w + a • x + b • y‖ ≤ ‖w‖ + |a| * ‖x‖ + |b| * ‖y‖ := by
    calc ‖w + a • x + b • y‖ ≤ ‖w + a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ ≤ ‖w‖ + ‖a • x‖ + ‖b • y‖ := by gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  set C := |φ 0| + ℓ
  have hC : 0 ≤ C := by positivity
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have hw := norm_nonneg w
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have key : 1 + ‖w + a • x + b • y‖ ≤ (1 + ‖w‖) * (1 + |a| + |b|) * (1 + ‖x‖ + ‖y‖) := by
    nlinarith [mul_nonneg hw ha, mul_nonneg hw hb, mul_nonneg ha hx, mul_nonneg hb hy,
      mul_nonneg (mul_nonneg hw ha) hx, mul_nonneg (mul_nonneg hw hb) hy, mul_nonneg hw hx, mul_nonneg hw hy,
      mul_nonneg ha hy, mul_nonneg hb hx, mul_nonneg (mul_nonneg hw ha) hy, mul_nonneg (mul_nonneg hw hb) hx]
  have hK : 0 ≤ (1 + ‖w‖) * (1 + |a| + |b|) := by positivity
  have h1 : 1 + ‖x‖ + ‖y‖ ≤ 2 * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg (‖y‖ - 1)]
  have h2 : (1 + ‖x‖ + ‖y‖) * ‖y‖ ≤ 2 * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - 1)]
  have hφb : |φ (w + a • x + b • y)| ≤ C * ((1 + ‖w‖) * (1 + |a| + |b|)) * (1 + ‖x‖ + ‖y‖) := by
    calc |φ (w + a • x + b • y)| ≤ C * (1 + ‖w + a • x + b • y‖) := h0
      _ ≤ C * ((1 + ‖w‖) * (1 + |a| + |b|) * (1 + ‖x‖ + ‖y‖)) := mul_le_mul_of_nonneg_left key hC
      _ = _ := by ring
  constructor
  · calc |φ (w + a • x + b • y)| ≤ C * ((1 + ‖w‖) * (1 + |a| + |b|)) * (1 + ‖x‖ + ‖y‖) := hφb
      _ ≤ C * ((1 + ‖w‖) * (1 + |a| + |b|)) * (2 * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  · calc |φ (w + a • x + b • y)| * ‖y‖ ≤ C * ((1 + ‖w‖) * (1 + |a| + |b|)) * (1 + ‖x‖ + ‖y‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right hφb hy
      _ = C * ((1 + ‖w‖) * (1 + |a| + |b|)) * ((1 + ‖x‖ + ‖y‖) * ‖y‖) := by ring
      _ ≤ C * ((1 + ‖w‖) * (1 + |a| + |b|)) * (2 * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring

/-- The rotation parameters `a = σ/r`, `c = s/r` of `r = √(s² + σ²)`. -/
theorem rot_params {s : ℝ} (hs : 0 < s) (σ : ℝ) :
    0 < √(s ^ 2 + σ ^ 2) ∧ (σ / √(s ^ 2 + σ ^ 2)) ^ 2 + (s / √(s ^ 2 + σ ^ 2)) ^ 2 = 1 ∧
      √(s ^ 2 + σ ^ 2) * (σ / √(s ^ 2 + σ ^ 2)) = σ ∧ √(s ^ 2 + σ ^ 2) * (s / √(s ^ 2 + σ ^ 2)) = s := by
  have hr : 0 < √(s ^ 2 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hr2 : √(s ^ 2 + σ ^ 2) ^ 2 = s ^ 2 + σ ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨hr, ?_, by field_simp, by field_simp⟩
  rw [div_pow, div_pow, ← add_div, hr2, add_comm (σ ^ 2), div_self (by positivity)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rot_pt {s σ r : ℝ} (hσ : r * (σ / r) = σ) (hs : r * (s / r) = s) (w : E) (p : E × E) :
    w + r • (rotPair (σ / r) (s / r) p).1 = w + σ • p.1 + s • p.2 := by
  simp only [rotPair, smul_add, smul_smul, hσ, hs, add_assoc]

/-- `s ≤ √(s² + σ²) ≤ s + σ²/(2s)`. -/
theorem sqrt_add_sq_sub_le {s : ℝ} (hs : 0 < s) (σ : ℝ) :
    s ≤ √(s ^ 2 + σ ^ 2) ∧ √(s ^ 2 + σ ^ 2) - s ≤ σ ^ 2 / (2 * s) := by
  have h1 : s ≤ √(s ^ 2 + σ ^ 2) := by
    calc s = √(s ^ 2) := (Real.sqrt_sq hs.le).symm
      _ ≤ √(s ^ 2 + σ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg σ])
  have hr2 : √(s ^ 2 + σ ^ 2) ^ 2 = s ^ 2 + σ ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨h1, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (√(s ^ 2 + σ ^ 2) - s)]

section Lip

variable {φ : E → ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hφ : ∀ x y, |φ x - φ y| ≤ ℓ * ‖x - y‖)
include hℓ hφ

theorem integrable_pair_comp (w : E) (a b : ℝ) :
    Integrable (fun p : E × E => φ (w + a • p.1 + b • p.2)) ((stdGaussian E).prod (stdGaussian E)) := by
  refine integrable_std2 ?_ ((|φ 0| + ℓ) * (1 + ‖w‖) * (1 + |a| + |b|) * 2) fun p => ?_
  · have := continuous_of_lip hφ
    fun_prop
  · rw [Real.norm_eq_abs]; exact (lip_growth hℓ hφ w a b p.1 p.2).1

theorem integrable_pair_comp_smul (w : E) (a b : ℝ) :
    Integrable (fun p : E × E => φ (w + a • p.1 + b • p.2) • p.2) ((stdGaussian E).prod (stdGaussian E)) := by
  refine integrable_std2 ?_ ((|φ 0| + ℓ) * (1 + ‖w‖) * (1 + |a| + |b|) * 2) fun p => ?_
  · have := continuous_of_lip hφ
    fun_prop
  · rw [norm_smul, Real.norm_eq_abs]; exact (lip_growth hℓ hφ w a b p.1 p.2).2

/-- The heat semigroup of the smoothing: `E f̂_s(w + σξ) = f̂_r(w)`, `r = √(s² + σ²)`. -/
theorem integral_smoothed_shift {s : ℝ} (hs : 0 < s) (σ : ℝ) (w : E) :
    ∫ ξ, smoothed φ s (w + σ • ξ) ∂stdGaussian E = smoothed φ (√(s ^ 2 + σ ^ 2)) w := by
  obtain ⟨hr, hac, hσr, hsr⟩ := rot_params hs σ
  set r := √(s ^ 2 + σ ^ 2)
  unfold smoothed
  have hint := integrable_pair_comp hℓ hφ w σ s
  calc ∫ ξ, ∫ ζ, φ (w + σ • ξ + s • ζ) ∂stdGaussian E ∂stdGaussian E
      = ∫ p, φ (w + σ • p.1 + s • p.2) ∂((stdGaussian E).prod (stdGaussian E)) := (integral_prod _ hint).symm
    _ = ∫ p, (fun q : E × E => φ (w + r • q.1)) (rotPair (σ / r) (s / r) p)
          ∂((stdGaussian E).prod (stdGaussian E)) := by
        congr 1; funext p; simp only [rot_pt hσr hsr]
    _ = ∫ p, φ (w + r • p.1) ∂((stdGaussian E).prod (stdGaussian E)) := integral_rotPair hac (fun q : E × E => φ (w + r • q.1))
    _ = ∫ ξ, φ (w + r • ξ) ∂stdGaussian E := by simp [integral_fun_fst (fun ξ : E => φ (w + r • ξ))]

/-- The semigroup for the gradient: `E ∇f̂_t(w + σξ) = ∇f̂_r(w)`, `r = √(t² + σ²)`. -/
theorem integral_steinGrad_shift {t : ℝ} (ht : 0 < t) (σ : ℝ) (w : E) :
    ∫ ξ, steinGrad φ t (w + σ • ξ) ∂stdGaussian E = steinGrad φ (√(t ^ 2 + σ ^ 2)) w := by
  obtain ⟨hr, hac, hσr, htr⟩ := rot_params ht σ
  set r := √(t ^ 2 + σ ^ 2)
  set a := σ / r
  set c := t / r
  have hca : c ^ 2 + a ^ 2 = 1 := by linarith
  unfold steinGrad
  have hint := integrable_pair_comp_smul hℓ hφ w σ t
  have hi1 : Integrable (fun q : E × E => φ (w + r • q.1) • q.1) ((stdGaussian E).prod (stdGaussian E)) := by
    refine integrable_std2 (by have := continuous_of_lip hφ; fun_prop) ((|φ 0| + ℓ) * (1 + ‖w‖) * (1 + |(0:ℝ)| + |r|) * 2) fun q => ?_
    have h := (lip_growth hℓ hφ w 0 r q.2 q.1).2
    rw [zero_smul, add_zero] at h
    rw [norm_smul, Real.norm_eq_abs]
    exact h.trans (le_of_eq (by ring))
  have hi2 : Integrable (fun q : E × E => φ (w + r • q.1) • q.2) ((stdGaussian E).prod (stdGaussian E)) := by
    have := integrable_pair_comp_smul hℓ hφ w r 0
    refine this.congr (Filter.Eventually.of_forall fun q => ?_)
    simp
  have hrot : ∀ p : E × E, (fun q : E × E => φ (w + r • q.1) • (c • q.1 - a • q.2)) (rotPair a c p) =
      φ (w + σ • p.1 + t • p.2) • p.2 := by
    intro p
    simp only
    rw [rot_pt hσr htr]
    congr 1
    simp only [rotPair]
    linear_combination (norm := module) hca • p.2
  calc ∫ ξ, t⁻¹ • ∫ ζ, φ (w + σ • ξ + t • ζ) • ζ ∂stdGaussian E ∂stdGaussian E
      = t⁻¹ • ∫ p, φ (w + σ • p.1 + t • p.2) • p.2 ∂((stdGaussian E).prod (stdGaussian E)) := by
        rw [integral_smul, integral_prod _ hint]
    _ = t⁻¹ • ∫ p, (fun q : E × E => φ (w + r • q.1) • (c • q.1 - a • q.2)) (rotPair a c p)
          ∂((stdGaussian E).prod (stdGaussian E)) := by
        congr 1; congr 1; funext p; rw [hrot p]
    _ = t⁻¹ • ∫ q, φ (w + r • q.1) • (c • q.1 - a • q.2) ∂((stdGaussian E).prod (stdGaussian E)) := by
        rw [integral_rotPair hac (fun q : E × E => φ (w + r • q.1) • (c • q.1 - a • q.2))]
    _ = t⁻¹ • (c • ∫ q, φ (w + r • q.1) • q.1 ∂((stdGaussian E).prod (stdGaussian E)) -
          a • ∫ q, φ (w + r • q.1) • q.2 ∂((stdGaussian E).prod (stdGaussian E))) := by
        congr 1
        simp only [smul_sub, smul_comm (φ _) c, smul_comm (φ _) a]
        rw [integral_sub, integral_smul, integral_smul]
        exacts [hi1.smul c, hi2.smul a]
    _ = r⁻¹ • ∫ ξ, φ (w + r • ξ) • ξ ∂stdGaussian E := by
        have e2 : ∫ q, φ (w + r • q.1) • q.2 ∂((stdGaussian E).prod (stdGaussian E)) = 0 := by
          rw [integral_prod_smul (fun x : E => φ (w + r • x)) (fun y : E => y), integral_id_stdGaussian,
            smul_zero]
        rw [e2, smul_zero, sub_zero, integral_fun_fst (fun ξ : E => φ (w + r • ξ) • ξ), smul_smul]
        simp only [probReal_univ, one_smul]
        congr 1
        simp only [c]
        field_simp

/-- The heat bound: `E f̂_s(w + σξ) - f̂_s(w) ≤ (σ²/(2s)) ℓ √n`. -/
theorem integral_smoothed_shift_sub_le {s : ℝ} (hs : 0 < s) (σ : ℝ) (w : E) :
    ∫ ξ, smoothed φ s (w + σ • ξ) ∂stdGaussian E - smoothed φ s w ≤
      σ ^ 2 / (2 * s) * (ℓ * √(Module.finrank ℝ E)) := by
  rw [integral_smoothed_shift hℓ hφ hs σ w]
  obtain ⟨hrs, hrs'⟩ := sqrt_add_sq_sub_le hs σ
  set r := √(s ^ 2 + σ ^ 2)
  unfold smoothed
  rw [← integral_sub (integrable_comp_affine hℓ hφ w r) (integrable_comp_affine hℓ hφ w s)]
  have hn := integral_norm_le_sqrt (E := E)
  have hint : Integrable (fun x : E => ‖x‖) (stdGaussian E) := by simpa using integrable_norm_pow_std (E := E) 1
  calc ∫ x, (φ (w + r • x) - φ (w + s • x)) ∂stdGaussian E ≤ ∫ x, ℓ * (r - s) * ‖x‖ ∂stdGaussian E := by
        refine integral_mono ((integrable_comp_affine hℓ hφ w r).sub (integrable_comp_affine hℓ hφ w s))
          (hint.const_mul _) fun x => ?_
        have h := hφ (w + r • x) (w + s • x)
        have e : w + r • x - (w + s • x) = (r - s) • x := by rw [sub_smul]; abel
        rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hrs)] at h
        calc φ (w + r • x) - φ (w + s • x) ≤ |φ (w + r • x) - φ (w + s • x)| := le_abs_self _
          _ ≤ ℓ * ((r - s) * ‖x‖) := h
          _ = _ := by ring
    _ = ℓ * (r - s) * ∫ x, ‖x‖ ∂stdGaussian E := integral_const_mul _ _
    _ ≤ ℓ * (r - s) * √(Module.finrank ℝ E) := mul_le_mul_of_nonneg_left hn (by nlinarith)
    _ ≤ ℓ * (σ ^ 2 / (2 * s)) * √(Module.finrank ℝ E) := by gcongr
    _ = _ := by ring

theorem continuous_steinGrad {t : ℝ} (ht : 0 < t) : Continuous (steinGrad φ t) :=
  (LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    exact (steinGrad_lip hℓ hφ ht x y).trans (le_of_eq (by
      rw [Real.coe_toNNReal _ (by positivity)])) :
    LipschitzWith (√(2 / Real.pi) * ℓ / t).toNNReal (steinGrad φ t)).continuous

theorem integrable_steinGrad_comp {t : ℝ} (ht : 0 < t) (w : E) (a : ℝ) :
    Integrable (fun ζ => steinGrad φ t (w + a • ζ)) (stdGaussian E) := by
  refine Integrable.of_bound (C := ℓ) ?_ (Filter.Eventually.of_forall fun ζ => norm_steinGrad_le hℓ hφ ht _)
  exact ((continuous_steinGrad hℓ hφ ht).comp (by fun_prop)).aestronglyMeasurable

/-- The Stein bound: `E⟨∇f̂_s(w + σξ), ξ⟩ ≤ (σ/u) ℓ √n` for `s = √(t² + u²)`. -/
theorem integral_inner_steinGrad_le {t u : ℝ} (ht : 0 < t) (hu : 0 < u) {σ : ℝ} (hσ : 0 ≤ σ) (w : E) :
    ∫ ξ, ⟪steinGrad φ (√(t ^ 2 + u ^ 2)) (w + σ • ξ), ξ⟫ ∂stdGaussian E ≤
      σ / u * (ℓ * √(Module.finrank ℝ E)) := by
  obtain ⟨hr, hac, hσr, hur⟩ := rot_params hu σ
  set r := √(u ^ 2 + σ ^ 2)
  set a := σ / r
  set c := u / r
  set v : E → E := fun z => steinGrad φ t (w + z)
  have hv : Continuous v := (continuous_steinGrad hℓ hφ ht).comp (by fun_prop)
  have hvb : ∀ z, ‖v z‖ ≤ ℓ := fun z => norm_steinGrad_le hℓ hφ ht _
  -- the integrand as a double integral
  have e1 : ∀ ξ : E, ⟪steinGrad φ (√(t ^ 2 + u ^ 2)) (w + σ • ξ), ξ⟫ =
      ∫ ζ, ⟪v (σ • ξ + u • ζ), ξ⟫ ∂stdGaussian E := by
    intro ξ
    rw [← integral_steinGrad_shift hℓ hφ ht u (w + σ • ξ), real_inner_comm,
      ← integral_inner (integrable_steinGrad_comp hℓ hφ ht _ u)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    simp only [v, add_assoc, real_inner_comm]
  have hint : Integrable (fun p : E × E => ⟪v (σ • p.1 + u • p.2), p.1⟫)
      ((stdGaussian E).prod (stdGaussian E)) := by
    refine integrable_std2 (by fun_prop) (ℓ + 1) fun p => ?_
    rw [Real.norm_eq_abs]
    have h1 := abs_real_inner_le_norm (v (σ • p.1 + u • p.2)) p.1
    have h2 := hvb (σ • p.1 + u • p.2)
    have hx := norm_nonneg p.1
    have hy := norm_nonneg p.2
    have hℓ' := hℓ
    nlinarith [mul_le_mul_of_nonneg_right h2 hx, sq_nonneg (‖p.1‖ - 1)]
  have hrot : ∀ p : E × E, (fun q : E × E => ⟪v (r • q.1), a • q.1 + c • q.2⟫) (rotPair a c p) =
      ⟪v (σ • p.1 + u • p.2), p.1⟫ := by
    intro p
    simp only [rotPair, smul_add, smul_smul, hσr, hur]
    congr 1
    linear_combination (norm := module) hac • p.1
  have hiA : Integrable (fun q : E × E => ⟪v (r • q.1), a • q.1⟫) ((stdGaussian E).prod (stdGaussian E)) := by
    refine integrable_std2 (by fun_prop) (ℓ * |a| + 1) fun q => ?_
    rw [Real.norm_eq_abs]
    have h1 := abs_real_inner_le_norm (v (r • q.1)) (a • q.1)
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 := hvb (r • q.1)
    have hx := norm_nonneg q.1
    have ha := abs_nonneg a
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg ha hx), sq_nonneg (‖q.1‖ - 1), mul_nonneg hℓ ha]
  have hiC : Integrable (fun q : E × E => ⟪v (r • q.1), c • q.2⟫) ((stdGaussian E).prod (stdGaussian E)) := by
    refine integrable_std2 (by fun_prop) (ℓ * |c| + 1) fun q => ?_
    rw [Real.norm_eq_abs]
    have h1 := abs_real_inner_le_norm (v (r • q.1)) (c • q.2)
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 := hvb (r • q.1)
    have hy := norm_nonneg q.2
    have hc := abs_nonneg c
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg hc hy), sq_nonneg (‖q.2‖ - 1), mul_nonneg hℓ hc]
  have hC0 : ∫ q, ⟪v (r • q.1), c • q.2⟫ ∂((stdGaussian E).prod (stdGaussian E)) = 0 := by
    rw [integral_prod _ hiC]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans (integral_zero _ _)
    simp only [inner_smul_right]
    rw [integral_const_mul, integral_inner_std, mul_zero]
  have hn := integral_norm_le_sqrt (E := E)
  have hnint : Integrable (fun x : E => ‖x‖) (stdGaussian E) := by
    simpa using integrable_norm_pow_std (E := E) 1
  have ha0 : 0 ≤ a := div_nonneg hσ hr.le
  have har : a ≤ σ / u := by
    have hur' : u ≤ r := by
      have : r ^ 2 = u ^ 2 + σ ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg σ]
    exact div_le_div_of_nonneg_left hσ hu hur'
  calc ∫ ξ, ⟪steinGrad φ (√(t ^ 2 + u ^ 2)) (w + σ • ξ), ξ⟫ ∂stdGaussian E
      = ∫ p, ⟪v (σ • p.1 + u • p.2), p.1⟫ ∂((stdGaussian E).prod (stdGaussian E)) := by
        rw [integral_prod _ hint]; exact integral_congr_ae (Filter.Eventually.of_forall e1)
    _ = ∫ p, (fun q : E × E => ⟪v (r • q.1), a • q.1 + c • q.2⟫) (rotPair a c p)
          ∂((stdGaussian E).prod (stdGaussian E)) := by
        congr 1; funext p; rw [hrot p]
    _ = ∫ q, ⟪v (r • q.1), a • q.1 + c • q.2⟫ ∂((stdGaussian E).prod (stdGaussian E)) := integral_rotPair hac (fun q : E × E => ⟪v (r • q.1), a • q.1 + c • q.2⟫)
    _ = ∫ q, ⟪v (r • q.1), a • q.1⟫ ∂((stdGaussian E).prod (stdGaussian E)) := by
        simp only [inner_add_right]
        rw [integral_add hiA hiC, hC0, add_zero]
    _ = a * ∫ ξ, ⟪v (r • ξ), ξ⟫ ∂stdGaussian E := by
        simp only [inner_smul_right]
        rw [integral_const_mul, integral_fun_fst (fun ξ : E => ⟪v (r • ξ), ξ⟫)]
        simp
    _ ≤ a * ∫ ξ, ℓ * ‖ξ‖ ∂stdGaussian E := by
        have hb : ∀ ξ : E, |⟪v (r • ξ), ξ⟫| ≤ ℓ * ‖ξ‖ := fun ξ =>
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hvb _) (norm_nonneg _))
        refine mul_le_mul_of_nonneg_left (integral_mono ?_ (hnint.const_mul ℓ) fun ξ => (le_abs_self _).trans (hb ξ))
          ha0
        exact (hnint.const_mul ℓ).mono' (by fun_prop : Continuous fun ξ => ⟪v (r • ξ), ξ⟫).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hb ξ)
    _ ≤ σ / u * (ℓ * √(Module.finrank ℝ E)) := by
        rw [integral_const_mul]
        calc a * (ℓ * ∫ ξ, ‖ξ‖ ∂stdGaussian E) ≤ a * (ℓ * √(Module.finrank ℝ E)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hℓ) ha0
          _ ≤ σ / u * (ℓ * √(Module.finrank ℝ E)) := mul_le_mul_of_nonneg_right har (by positivity)

/-- The bias bound: `‖E ∇f̂_s(w + σξ) - ∇f̂_s(w)‖ ≤ √(2/π) (ℓ/t) (σ²/(2u)) √n` for `s = √(t² + u²)`. -/
theorem norm_integral_steinGrad_sub_le {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (σ : ℝ) (w : E) :
    ‖∫ ξ, steinGrad φ (√(t ^ 2 + u ^ 2)) (w + σ • ξ) ∂stdGaussian E - steinGrad φ (√(t ^ 2 + u ^ 2)) w‖ ≤
      √(2 / Real.pi) * ℓ / t * (σ ^ 2 / (2 * u)) * √(Module.finrank ℝ E) := by
  have hs : 0 < √(t ^ 2 + u ^ 2) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨hu2u, hd⟩ := sqrt_add_sq_sub_le hu σ
  set u2 := √(u ^ 2 + σ ^ 2)
  have hu2 : u2 ^ 2 = u ^ 2 + σ ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : √(√(t ^ 2 + u ^ 2) ^ 2 + σ ^ 2) = √(t ^ 2 + u2 ^ 2) := by
    rw [Real.sq_sqrt (by positivity), hu2, add_assoc]
  have e1 : ∫ ξ, steinGrad φ (√(t ^ 2 + u ^ 2)) (w + σ • ξ) ∂stdGaussian E =
      ∫ ζ, steinGrad φ t (w + u2 • ζ) ∂stdGaussian E := by
    rw [integral_steinGrad_shift hℓ hφ hs σ w, hsq, integral_steinGrad_shift hℓ hφ ht u2 w]
  have e2 : steinGrad φ (√(t ^ 2 + u ^ 2)) w = ∫ ζ, steinGrad φ t (w + u • ζ) ∂stdGaussian E :=
    (integral_steinGrad_shift hℓ hφ ht u w).symm
  rw [e1, e2, ← integral_sub (integrable_steinGrad_comp hℓ hφ ht w u2) (integrable_steinGrad_comp hℓ hφ ht w u)]
  have hnint : Integrable (fun x : E => ‖x‖) (stdGaussian E) := by
    simpa using integrable_norm_pow_std (E := E) 1
  have hn := integral_norm_le_sqrt (E := E)
  have hK : 0 ≤ √(2 / Real.pi) * ℓ / t := by positivity
  calc ‖∫ ζ, (steinGrad φ t (w + u2 • ζ) - steinGrad φ t (w + u • ζ)) ∂stdGaussian E‖
      ≤ ∫ ζ, √(2 / Real.pi) * ℓ / t * (u2 - u) * ‖ζ‖ ∂stdGaussian E := by
        refine norm_integral_le_of_norm_le (hnint.const_mul _) (Filter.Eventually.of_forall fun ζ => ?_)
        have h := steinGrad_lip hℓ hφ ht (w + u2 • ζ) (w + u • ζ)
        have e : w + u2 • ζ - (w + u • ζ) = (u2 - u) • ζ := by rw [sub_smul]; abel
        rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hu2u)] at h
        exact h.trans (le_of_eq (by ring))
    _ = √(2 / Real.pi) * ℓ / t * (u2 - u) * ∫ ζ, ‖ζ‖ ∂stdGaussian E := integral_const_mul _ _
    _ ≤ √(2 / Real.pi) * ℓ / t * (σ ^ 2 / (2 * u)) * √(Module.finrank ℝ E) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd hK) hn (integral_nonneg fun _ => norm_nonneg _)
          (mul_nonneg hK (by positivity))

end Lip

end BcoDim.Oct30.Stage
