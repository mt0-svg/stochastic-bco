/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.Gauss.Compare
public import BcoDim.Oct30.Stage.BatchUla.Contract
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Lemma 7.4 of the paper: the hinge in a frame squeezed along its direction

On a frame given by hypotheses. In the coordinates `y` of the second frame `(m⋆, L⋆)` of Lemma 4.8 of the paper
the loss is `F(y) = E₂(m⋆ + L⋆ y)`. From the frame, Lemma 7.4 of the paper reads that `F` is convex and
`L_F`-Lipschitz with cloud value `E F(W) ≤ f⋆ + h⋆`, `h⋆ = 5 κ₂ G` (`HingeHyp`); for the width, the cut
`{y : |y| ≤ D, F(y) ≤ ℓ₀}`; and for the comparator, a point `y''` of lead `τ₁` and value at most `f⋆ + h₁`
(from the depth bound and the ellipsoid `E''`). Lemma 4.8 of the paper supplies them.

With a direction `g` (the `g⋆ = L⋆ᵀ L₁⁻ᵀ g` of the paper), `α = 320 κ₂`, `τ₁ = 3G/80`, `τ_h = 0.95 τ₁`: the loss
`ψ_g(y) = F(y) + α (τ_h - ⟪g, y⟫)₊` (`hingeψ`), the squeeze `B_b = I - (1 - b) ĝ ĝᵀ` (`sqz`) at
`b_g = min(1, τ₁/(C_w |g|))`, `C_w = max(1, 12 κ₂ G n^{1/2})` (`hingeB`, `hingeCw`), and the squeezed loss
`y' ↦ ψ_g(B_g y')` (`hingeSq`).

1. `hingeSq_convex`, `hingeSq_lip`: convex and `(L_F + n^{-1/2})`-Lipschitz.
2. `hingeSq_level`: `E ψ_g(B_g W) ≤ f⋆ + 29 κ₂ G`.
3. `hingeSq_comparator`: for `y''` with `F(y'') ≤ f⋆ + h₁`, `⟪g, y''⟫ = τ₁` and `0 ≤ s ≤ 1`, the point
   `v = (1 - s) B_g⁻¹ y''` has `E ψ_g(B_g(v + s W)) ≤ f⋆ + h₁ + 29 s κ₂ G` and `|v| ≤ |y''| + C_w`.
4. `hingeSq_width`: for `ψ_g(B_g 0) ≤ f⋆ + b` and `0 < D ≤ ρ`, the set `{y' : |y'| ≤ ρ, ψ_g(B_g y') ≤ f⋆ + b}` is
   convex, holds the origin and has Gaussian width at most `(ρ/D)(W + D)` when the cut
   `{y : |y| ≤ D, F(y) ≤ f⋆ + b}` has width at most `W`. At `ρ = 3D⋆`, `D = D⋆`: `3W + 3D⋆`, the bound of the paper.

And `hingeSq_zero`: `ψ_g(B_g 0) ≤ f⋆ + 16.4 κ₂ G` (Jensen in (2a)), so the origin is in the set of item 4 for
`b ≥ 16.4 κ₂ G`.

The two Gaussian facts: `E F(B_b W) ≤ E F(W)` for `F` convex and `|b| ≤ 1` (`integral_comp_sqz_le`), from
`B_b = ((1+b)/2) I + ((1-b)/2) R` with `R = B_{-1}` the reflection along `g`, which preserves the standard Gaussian
law (in place of the decomposition `W = B_g W + (I - B_g²)^{1/2} W'`); and the projection `B_0` does not
increase a Gaussian width (`Stage.integral_supportFn_clm_le`).

Junk values: at `g = 0`, `ĝ = 0` and `B_b = I`; `b_g = min(1, τ₁/0) = 0` then, which the statements allow (item 3
asks `⟪g, y''⟫ = τ₁ > 0`, so `g ≠ 0` there).
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace BcoDim.Oct30.Count

open BcoDim.Oct30 BcoDim.Oct30.Stage

/-! ### The squeeze along a direction -/

section Squeeze

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit direction `ĝ = g/|g|` (`0` at `g = 0`). -/
noncomputable def unitDir (g : E) : E := ‖g‖⁻¹ • g

lemma unitDir_zero : unitDir (0 : E) = 0 := by simp [unitDir]

lemma norm_unitDir {g : E} (hg : g ≠ 0) : ‖unitDir g‖ = 1 := by
  rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hg)]

lemma norm_unitDir_le (g : E) : ‖unitDir g‖ ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg, unitDir_zero]
  · rw [norm_unitDir hg]

lemma inner_unitDir_self_mul (g y : E) : ⟪unitDir g, unitDir g⟫ * ⟪unitDir g, y⟫ = ⟪unitDir g, y⟫ := by
  by_cases hg : g = 0
  · simp [hg, unitDir_zero]
  · rw [real_inner_self_eq_norm_sq, norm_unitDir hg]; ring

lemma norm_smul_unitDir (g : E) : ‖g‖ • unitDir g = g := by
  by_cases hg : g = 0
  · simp [hg]
  · rw [unitDir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hg), one_smul]

lemma inner_unitDir_left (g y : E) : ⟪unitDir g, y⟫ = ‖g‖⁻¹ * ⟪g, y⟫ := by
  rw [unitDir, real_inner_smul_left]

/-- The squeeze `B_b = I - (1 - b) ĝ ĝᵀ` along `g`. -/
noncomputable def sqz (g : E) (b : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (1 - b) • (innerSL ℝ (unitDir g)).smulRight (unitDir g)

lemma sqz_apply (g : E) (b : ℝ) (y : E) : sqz g b y = y - ((1 - b) * ⟪unitDir g, y⟫) • unitDir g := by
  simp [sqz, smul_smul]

lemma inner_sqz_unitDir (g : E) (b : ℝ) (y : E) : ⟪unitDir g, sqz g b y⟫ = b * ⟪unitDir g, y⟫ := by
  rw [sqz_apply, inner_sub_right, real_inner_smul_right]
  linear_combination (b - 1) * inner_unitDir_self_mul g y

lemma inner_sqz_comm (g : E) (b : ℝ) (x y : E) : ⟪x, sqz g b y⟫ = ⟪sqz g b x, y⟫ := by
  rw [sqz_apply, sqz_apply, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_comm (unitDir g) x]
  ring

lemma sqz_unitDir (g : E) (b : ℝ) : sqz g b (unitDir g) = b • unitDir g := by
  rw [sqz_apply]
  by_cases hg : g = 0
  · simp [hg, unitDir_zero]
  · rw [real_inner_self_eq_norm_sq, norm_unitDir hg]
    simp only [one_pow, mul_one, sub_smul, one_smul]
    abel

lemma sqz_self (g : E) (b : ℝ) : sqz g b g = b • g := by
  calc sqz g b g = sqz g b (‖g‖ • unitDir g) := by rw [norm_smul_unitDir]
    _ = ‖g‖ • sqz g b (unitDir g) := map_smul _ _ _
    _ = b • g := by rw [sqz_unitDir, smul_comm, norm_smul_unitDir]

lemma inner_sqz_right (g : E) (b : ℝ) (y : E) : ⟪g, sqz g b y⟫ = ⟪b • g, y⟫ := by
  rw [inner_sqz_comm, sqz_self]

lemma norm_sqz_sq (g : E) (b : ℝ) (y : E) :
    ‖sqz g b y‖ ^ 2 = ‖y‖ ^ 2 - (1 - b ^ 2) * ⟪unitDir g, y⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, sqz_apply]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (unitDir g) y]
  linear_combination (1 - b) ^ 2 * ⟪unitDir g, y⟫ * inner_unitDir_self_mul g y

lemma norm_sqz_le (g : E) {b : ℝ} (hb : |b| ≤ 1) (y : E) : ‖sqz g b y‖ ≤ ‖y‖ := by
  have h := norm_sqz_sq g b y
  have hb2 : b ^ 2 ≤ 1 := by
    have := sq_abs b
    nlinarith [abs_nonneg b]
  have h2 : ‖sqz g b y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [h]
    nlinarith [sq_nonneg ⟪unitDir g, y⟫]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

lemma opNorm_sqz_le (g : E) {b : ℝ} (hb : |b| ≤ 1) : ‖sqz g b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by rw [one_mul]; exact norm_sqz_le g hb y

/-- `B_b = ((1+b)/2) I + ((1-b)/2) B_{-1}`. -/
lemma sqz_eq_combo (g : E) (b : ℝ) (y : E) :
    sqz g b y = ((1 + b) / 2) • y + ((1 - b) / 2) • sqz g (-1) y := by
  rw [sqz_apply, sqz_apply]
  module

lemma sqz_neg_one_involutive (g : E) : Function.Involutive (sqz g (-1)) := fun y => by
  rw [sqz_apply g (-1) (sqz g (-1) y), inner_sqz_unitDir, sqz_apply]
  module

lemma inner_sqz_neg_one (g x y : E) : ⟪sqz g (-1) x, sqz g (-1) y⟫ = ⟪x, y⟫ := by
  rw [inner_sqz_comm, sqz_neg_one_involutive g x]

/-- The reflection `R = B_{-1} = I - 2 ĝ ĝᵀ` along `g`, a linear isometry. -/
noncomputable def reflG (g : E) : E ≃ₗᵢ[ℝ] E :=
  (LinearEquiv.ofInvolutive ((sqz g (-1) : E →L[ℝ] E) : E →ₗ[ℝ] E)
    (fun y => sqz_neg_one_involutive g y)).isometryOfInner (fun x y => inner_sqz_neg_one g x y)

lemma reflG_apply (g y : E) : reflG g y = sqz g (-1) y := rfl

/-- `B_b B_{1/b} = I` for `b ≠ 0`. -/
lemma sqz_sqz_inv (g : E) {b : ℝ} (hb : b ≠ 0) (y : E) : sqz g b (sqz g b⁻¹ y) = y := by
  rw [sqz_apply g b, inner_sqz_unitDir, sqz_apply, sub_sub, ← add_smul]
  have : (1 - b⁻¹) * ⟪unitDir g, y⟫ + (1 - b) * (b⁻¹ * ⟪unitDir g, y⟫) = 0 := by
    field_simp
    ring
  rw [this, zero_smul, sub_zero]

/-- `⟪x, ξ⟫ = ⟪B_b x, B_0 ξ⟫ + ⟪ĝ, x⟫ ⟪ĝ, ξ⟫`. -/
lemma inner_eq_sqz_proj (g : E) (b : ℝ) (x ξ : E) :
    ⟪x, ξ⟫ = ⟪sqz g b x, sqz g 0 ξ⟫ + ⟪unitDir g, x⟫ * ⟪unitDir g, ξ⟫ := by
  rw [sqz_apply, sqz_apply]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (unitDir g) x]
  linear_combination (b - 1) * ⟪unitDir g, ξ⟫ * inner_unitDir_self_mul g x

end Squeeze

/-! ### Two Gaussian facts -/

section Gauss

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- A convex Lipschitz function does not grow in mean under a squeeze: `E F(B_b W) ≤ E F(W)` for `|b| ≤ 1`. -/
theorem integral_comp_sqz_le {F : E → ℝ} (hF : ConvexOn ℝ univ F) {L : ℝ} (hL : 0 ≤ L)
    (hFL : ∀ x y, |F x - F y| ≤ L * ‖x - y‖) (g : E) {b : ℝ} (hb : |b| ≤ 1) :
    ∫ w, F (sqz g b w) ∂stdGaussian E ≤ ∫ w, F w ∂stdGaussian E := by
  have hb' := abs_le.1 hb
  have hb1 : 0 ≤ (1 + b) / 2 := by linarith
  have hb2 : 0 ≤ (1 - b) / 2 := by linarith
  have hI : Integrable F (stdGaussian E) := by
    simpa using integrable_comp_affine hL hFL 0 1
  have hIR : Integrable (fun w => F (reflG g w)) (stdGaussian E) := (integrable_isom_iff (reflG g)).2 hI
  have hFB : ∀ x y, |F (sqz g b x) - F (sqz g b y)| ≤ L * ‖x - y‖ := fun x y => by
    refine (hFL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [← map_sub]
    exact norm_sqz_le g hb _
  have hIB : Integrable (fun w => F (sqz g b w)) (stdGaussian E) := by
    simpa using integrable_comp_affine hL hFB 0 1
  have hpt : ∀ w, F (sqz g b w) ≤ (1 + b) / 2 * F w + (1 - b) / 2 * F (reflG g w) := fun w => by
    rw [sqz_eq_combo, reflG_apply]
    have := hF.2 (mem_univ w) (mem_univ (sqz g (-1) w)) hb1 hb2 (by ring)
    simpa only [smul_eq_mul] using this
  calc ∫ w, F (sqz g b w) ∂stdGaussian E
      ≤ ∫ w, ((1 + b) / 2 * F w + (1 - b) / 2 * F (reflG g w)) ∂stdGaussian E :=
        integral_mono hIB ((hI.const_mul _).add (hIR.const_mul _)) hpt
    _ = (1 + b) / 2 * ∫ w, F w ∂stdGaussian E + (1 - b) / 2 * ∫ w, F (reflG g w) ∂stdGaussian E := by
        rw [integral_add (hI.const_mul _) (hIR.const_mul _), integral_const_mul, integral_const_mul]
    _ = ∫ w, F w ∂stdGaussian E := by
        rw [integral_isom (reflG g) F]
        ring

/-- The mean of a hinge: `E (τ - ⟪v, W⟫)₊ ≤ τ + |v|` for `τ ≥ 0`. -/
theorem integral_hinge_le (v : E) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ w, max (τ - ⟪v, w⟫) 0 ∂stdGaussian E ≤ τ + ‖v‖ := by
  have hi := integrable_inner_std v
  have h1 : Integrable (fun w => max (τ - ⟪v, w⟫) 0) (stdGaussian E) := ((integrable_const τ).sub hi).pos_part
  have h2 : Integrable (fun w => τ + |⟪v, w⟫|) (stdGaussian E) := (integrable_const τ).add hi.abs
  have hpi : √(2 / π) ≤ 1 := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt ((div_le_one pi_pos).2 (by linarith [pi_gt_three]))
  calc ∫ w, max (τ - ⟪v, w⟫) 0 ∂stdGaussian E ≤ ∫ w, (τ + |⟪v, w⟫|) ∂stdGaussian E :=
        integral_mono h1 h2 fun w =>
          max_le (by linarith [neg_abs_le ⟪v, w⟫]) (by linarith [abs_nonneg ⟪v, w⟫])
    _ = τ + √(2 / π) * ‖v‖ := by
        rw [integral_add (integrable_const _) hi.abs, integral_const, probReal_univ, one_smul,
          integral_abs_inner_std]
    _ ≤ τ + ‖v‖ := by nlinarith [norm_nonneg v]

end Gauss

/-! ### The hinge and its squeeze -/

section Hinge

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `C_w = max(1, 12 κ₂ G n^{1/2})`. -/
noncomputable def hingeCw (κ₂ G : ℝ) (n : ℕ) : ℝ := max 1 (12 * κ₂ * G * √n)

/-- `b_g = min(1, τ₁/(C_w |g|))`, `τ₁ = 3G/80`. -/
noncomputable def hingeB (κ₂ G : ℝ) (n : ℕ) (g : E) : ℝ := min 1 (3 * G / 80 / (hingeCw κ₂ G n * ‖g‖))

/-- The loss with the hinge, `ψ_g(y) = F(y) + α (τ_h - ⟪g, y⟫)₊`, `α = 320 κ₂`, `τ_h = 0.95 · 3G/80`. -/
noncomputable def hingeψ (F : E → ℝ) (κ₂ G : ℝ) (g y : E) : ℝ :=
  F y + 320 * κ₂ * max (0.95 * (3 * G / 80) - ⟪g, y⟫) 0

/-- The squeezed loss `y' ↦ ψ_g(B_g y')`. -/
noncomputable def hingeSq (F : E → ℝ) (κ₂ G : ℝ) (n : ℕ) (g y : E) : ℝ :=
  hingeψ F κ₂ G g (sqz g (hingeB κ₂ G n g) y)

lemma one_le_hingeCw (κ₂ G : ℝ) (n : ℕ) : 1 ≤ hingeCw κ₂ G n := le_max_left _ _

lemma hingeCw_pos (κ₂ G : ℝ) (n : ℕ) : 0 < hingeCw κ₂ G n := zero_lt_one.trans_le (one_le_hingeCw κ₂ G n)

omit [InnerProductSpace ℝ E] in
lemma hingeB_nonneg {G : ℝ} (hG : 0 ≤ G) (κ₂ : ℝ) (n : ℕ) (g : E) : 0 ≤ hingeB κ₂ G n g :=
  le_min zero_le_one (div_nonneg (by positivity) (mul_nonneg (hingeCw_pos κ₂ G n).le (norm_nonneg g)))

omit [InnerProductSpace ℝ E] in
lemma hingeB_le_one (κ₂ G : ℝ) (n : ℕ) (g : E) : hingeB κ₂ G n g ≤ 1 := min_le_left _ _

omit [InnerProductSpace ℝ E] in
lemma abs_hingeB_le {G : ℝ} (hG : 0 ≤ G) (κ₂ : ℝ) (n : ℕ) (g : E) : |hingeB κ₂ G n g| ≤ 1 := by
  rw [abs_of_nonneg (hingeB_nonneg hG κ₂ n g)]
  exact hingeB_le_one κ₂ G n g

omit [InnerProductSpace ℝ E] in
lemma hingeB_mul_norm_le {G : ℝ} (hG : 0 ≤ G) (κ₂ : ℝ) (n : ℕ) (g : E) :
    hingeB κ₂ G n g * ‖g‖ ≤ 3 * G / 80 / hingeCw κ₂ G n := by
  have hC := hingeCw_pos κ₂ G n
  by_cases hg : g = 0
  · simp only [hg, norm_zero, mul_zero]
    positivity
  · have hgn : 0 < ‖g‖ := norm_pos_iff.2 hg
    calc hingeB κ₂ G n g * ‖g‖ ≤ 3 * G / 80 / (hingeCw κ₂ G n * ‖g‖) * ‖g‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hgn.le
      _ = 3 * G / 80 / hingeCw κ₂ G n := by field_simp

omit [InnerProductSpace ℝ E] in
/-- The slope of the squeezed hinge: `α b_g |g| ≤ 12 κ₂ G/C_w ≤ n^{-1/2}`. -/
lemma hinge_slope_le {κ₂ G : ℝ} (hκ : 0 ≤ κ₂) (hG : 0 ≤ G) {n : ℕ} (hn : 0 < n) (g : E) :
    320 * κ₂ * (hingeB κ₂ G n g * ‖g‖) ≤ 1 / √n := by
  have hC := hingeCw_pos κ₂ G n
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hCw : 12 * κ₂ * G * √n ≤ hingeCw κ₂ G n := le_max_right _ _
  calc 320 * κ₂ * (hingeB κ₂ G n g * ‖g‖) ≤ 320 * κ₂ * (3 * G / 80 / hingeCw κ₂ G n) :=
        mul_le_mul_of_nonneg_left (hingeB_mul_norm_le hG κ₂ n g) (by positivity)
    _ = 12 * κ₂ * G / hingeCw κ₂ G n := by ring
    _ ≤ 1 / √n := by
        rw [div_le_div_iff₀ hC hsn]
        linarith

/-- `ψ_g(B_g y) = F(B_g y) + α (τ_h - ⟪b_g g, y⟫)₊`. -/
lemma hingeSq_eq (F : E → ℝ) (κ₂ G : ℝ) (n : ℕ) (g y : E) :
    hingeSq F κ₂ G n g y = F (sqz g (hingeB κ₂ G n g) y) +
      320 * κ₂ * max (0.95 * (3 * G / 80) - ⟪hingeB κ₂ G n g • g, y⟫) 0 := by
  rw [hingeSq, hingeψ, inner_sqz_right]

lemma convexOn_hinge (v : E) (c : ℝ) : ConvexOn ℝ univ (fun x : E => max (c - ⟪v, x⟫) 0) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
  refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (c - ⟪v, x⟫) 0) ha
  have h2 := mul_le_mul_of_nonneg_left (le_max_left (c - ⟪v, y⟫) 0) hb
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  linarith

lemma hingeψ_convex {F : E → ℝ} (hF : ConvexOn ℝ univ F) {κ₂ : ℝ} (hκ : 0 ≤ κ₂) (G : ℝ) (g : E) :
    ConvexOn ℝ univ (hingeψ F κ₂ G g) := by
  have h := hF.add ((convexOn_hinge g (0.95 * (3 * G / 80))).smul (by positivity : (0 : ℝ) ≤ 320 * κ₂))
  refine h.congr fun y _ => ?_
  simp only [hingeψ, Pi.add_apply, smul_eq_mul]

end Hinge

/-! ### Lemma 7.4 of the paper -/

section HingeFrame

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The second frame as Lemma 7.4 of the paper reads it, in its coordinates: `F(y) = E₂(m⋆ + L⋆ y)` convex and
`L_F`-Lipschitz, with cloud value `E F(W) ≤ f⋆ + h⋆`, `h⋆ = 5 κ₂ G` (the cloud bound of Lemma 4.8 of the paper). -/
structure HingeHyp (F : E → ℝ) (LF fs κ₂ G : ℝ) : Prop where
  convex : ConvexOn ℝ univ F
  lip_nonneg : 0 ≤ LF
  lip : ∀ x y, |F x - F y| ≤ LF * ‖x - y‖
  cloud : ∫ y, F y ∂stdGaussian E ≤ fs + 5 * κ₂ * G
  κ_nonneg : 0 ≤ κ₂
  G_pos : 0 < G

variable {F : E → ℝ} {LF fs κ₂ G : ℝ}

lemma HingeHyp.integrable (H : HingeHyp F LF fs κ₂ G) : Integrable F (stdGaussian E) := by
  simpa using integrable_comp_affine H.lip_nonneg H.lip 0 1

/-- Jensen at the centre of the cloud: `F(0) ≤ E F(W)`. -/
lemma HingeHyp.zero_le (H : HingeHyp F LF fs κ₂ G) : F 0 ≤ ∫ y, F y ∂stdGaussian E := by
  have h := H.convex.map_integral_le (f := fun y : E => y) (μ := stdGaussian E)
    (continuous_of_lip H.lip).continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _)
    IsGaussian.integrable_id H.integrable
  rwa [integral_id_stdGaussian] at h

omit [BorelSpace E] in
/-- **Lemma 7.4 of the paper**, convexity. -/
theorem hingeSq_convex (H : HingeHyp F LF fs κ₂ G) (n : ℕ) (g : E) : ConvexOn ℝ univ (hingeSq F κ₂ G n g) := by
  have h := (hingeψ_convex H.convex H.κ_nonneg G g).comp_linearMap
    ((sqz g (hingeB κ₂ G n g) : E →L[ℝ] E) : E →ₗ[ℝ] E)
  have e : hingeSq F κ₂ G n g = fun x => hingeψ F κ₂ G g (sqz g (hingeB κ₂ G n g) x) := rfl
  rw [e]
  simpa [Function.comp_def] using h

omit [BorelSpace E] in
/-- **Lemma 7.4 of the paper**, the Lipschitz bound: `ψ_g ∘ B_g` is `(L_F + n^{-1/2})`-Lipschitz. -/
theorem hingeSq_lip (H : HingeHyp F LF fs κ₂ G) {n : ℕ} (hn : 0 < n) (g : E) (x y : E) :
    |hingeSq F κ₂ G n g x - hingeSq F κ₂ G n g y| ≤ (LF + 1 / √n) * ‖x - y‖ := by
  rw [hingeSq_eq, hingeSq_eq]
  set b := hingeB κ₂ G n g with hbdef
  have hb0 : 0 ≤ b := hingeB_nonneg H.G_pos.le κ₂ n g
  have hα : 0 ≤ 320 * κ₂ := by linarith [H.κ_nonneg]
  have h1 : |F (sqz g b x) - F (sqz g b y)| ≤ LF * ‖x - y‖ := by
    refine (H.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ H.lip_nonneg)
    rw [← map_sub]
    exact norm_sqz_le g (abs_hingeB_le H.G_pos.le κ₂ n g) _
  have h2 : |max (0.95 * (3 * G / 80) - ⟪b • g, x⟫) 0 - max (0.95 * (3 * G / 80) - ⟪b • g, y⟫) 0| ≤
      b * ‖g‖ * ‖x - y‖ := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 0.95 * (3 * G / 80) - ⟪b • g, x⟫ - (0.95 * (3 * G / 80) - ⟪b • g, y⟫) = ⟪b • g, y - x⟫ by
      rw [inner_sub_right]; ring]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hb0, norm_sub_rev]
  have h3 := mul_le_mul_of_nonneg_right (hinge_slope_le H.κ_nonneg H.G_pos.le hn g) (norm_nonneg (x - y))
  rw [← hbdef] at h3
  rw [abs_le] at h1 h2 ⊢
  have h4 := mul_le_mul_of_nonneg_left h2.1 hα
  have h5 := mul_le_mul_of_nonneg_left h2.2 hα
  have e : 320 * κ₂ * (b * ‖g‖ * ‖x - y‖) = 320 * κ₂ * (b * ‖g‖) * ‖x - y‖ := by ring
  constructor <;> nlinarith

/-- **Lemma 7.4 of the paper**, the level: `E ψ_g(B_g W) ≤ f⋆ + 29 κ₂ G`. -/
theorem hingeSq_level (H : HingeHyp F LF fs κ₂ G) (n : ℕ) (g : E) :
    ∫ y, hingeSq F κ₂ G n g y ∂stdGaussian E ≤ fs + 29 * κ₂ * G := by
  simp_rw [hingeSq_eq]
  set b := hingeB κ₂ G n g
  have hG := H.G_pos
  have hκ := H.κ_nonneg
  have hb := abs_hingeB_le hG.le κ₂ n g
  have hFB : ∀ x y, |F (sqz g b x) - F (sqz g b y)| ≤ LF * ‖x - y‖ := fun x y => by
    refine (H.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ H.lip_nonneg)
    rw [← map_sub]
    exact norm_sqz_le g hb _
  have hI1 : Integrable (fun y => F (sqz g b y)) (stdGaussian E) := by
    simpa using integrable_comp_affine H.lip_nonneg hFB 0 1
  have hI2 : Integrable (fun y => 320 * κ₂ * max (0.95 * (3 * G / 80) - ⟪b • g, y⟫) 0) (stdGaussian E) :=
    (((integrable_const _).sub (integrable_inner_std _)).pos_part).const_mul _
  rw [integral_add hI1 hI2, integral_const_mul]
  have e1 := integral_comp_sqz_le H.convex H.lip_nonneg H.lip g hb
  have e2 := integral_hinge_le (b • g) (by positivity : (0 : ℝ) ≤ 0.95 * (3 * G / 80))
  have hbg : ‖b • g‖ ≤ 3 * G / 80 := by
    rw [norm_smul, Real.norm_of_nonneg (hingeB_nonneg hG.le κ₂ n g)]
    refine (hingeB_mul_norm_le hG.le κ₂ n g).trans ?_
    exact div_le_self (by positivity) (one_le_hingeCw κ₂ G n)
  have e3 := mul_le_mul_of_nonneg_left (e2.trans (by linarith : 0.95 * (3 * G / 80) + ‖b • g‖ ≤ 0.95 * (3 * G / 80) + 3 * G / 80)) (by positivity : (0 : ℝ) ≤ 320 * κ₂)
  have hκG : 0 ≤ κ₂ * G := mul_nonneg hκ hG.le
  nlinarith [H.cloud]

/-- The origin of the squeezed frame: `ψ_g(B_g 0) = F(0) + α τ_h ≤ f⋆ + 16.4 κ₂ G`. -/
theorem hingeSq_zero (H : HingeHyp F LF fs κ₂ G) (n : ℕ) (g : E) :
    hingeSq F κ₂ G n g 0 ≤ fs + 16.4 * κ₂ * G := by
  rw [hingeSq_eq, map_zero, inner_zero_right, sub_zero,
    max_eq_left (by linarith [H.G_pos] : (0 : ℝ) ≤ 0.95 * (3 * G / 80))]
  have := H.zero_le.trans H.cloud
  linarith

/-- **Lemma 7.4 of the paper**, the comparator: for `y''` of value `F(y'') ≤ f⋆ + h₁` and lead `⟪g, y''⟫ = τ₁` and
`0 ≤ s ≤ 1`, the point `v = (1 - s) B_g⁻¹ y''` has `E ψ_g(B_g(v + s W)) ≤ f⋆ + h₁ + 29 s κ₂ G` and
`|v| ≤ |y''| + C_w`. -/
theorem hingeSq_comparator (H : HingeHyp F LF fs κ₂ G) {n : ℕ} (hn : 0 < n) {g y'' : E} {h1 s : ℝ}
    (hh1 : 0 ≤ h1) (hy : F y'' ≤ fs + h1) (hlead : ⟪g, y''⟫ = 3 * G / 80) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫ w, hingeSq F κ₂ G n g ((1 - s) • sqz g (hingeB κ₂ G n g)⁻¹ y'' + s • w) ∂stdGaussian E ≤
        fs + h1 + 29 * s * κ₂ * G ∧
      ‖(1 - s) • sqz g (hingeB κ₂ G n g)⁻¹ y''‖ ≤ ‖y''‖ + hingeCw κ₂ G n := by
  have hG := H.G_pos
  have hκ := H.κ_nonneg
  set b := hingeB κ₂ G n g with hbdef
  set C := hingeCw κ₂ G n with hCdef
  have hC := hingeCw_pos κ₂ G n
  have hg : g ≠ 0 := by
    rintro rfl
    rw [inner_zero_left] at hlead
    linarith
  have hgn : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hτ : 0 < 3 * G / 80 := by positivity
  have hb0 : 0 < b := lt_min zero_lt_one (by positivity)
  set v := (1 - s) • sqz g b⁻¹ y'' with hv
  -- the value
  have hval : ∀ w, hingeSq F κ₂ G n g (v + s • w) ≤
      (1 - s) * hingeψ F κ₂ G g y'' + s * hingeSq F κ₂ G n g w := fun w => by
    have hB : sqz g b (v + s • w) = (1 - s) • y'' + s • sqz g b w := by
      rw [map_add, map_smul, map_smul, sqz_sqz_inv g hb0.ne']
    rw [hingeSq, ← hbdef, hB]
    have := (hingeψ_convex H.convex hκ G g).2 (mem_univ y'') (mem_univ (sqz g b w)) (by linarith : (0 : ℝ) ≤ 1 - s) hs0
      (by ring)
    simpa only [smul_eq_mul, hingeSq] using this
  have hψy : hingeψ F κ₂ G g y'' ≤ fs + h1 := by
    rw [hingeψ, hlead, max_eq_right (by linarith)]
    linarith
  have hlip := hingeSq_lip H hn g
  have hLp : 0 ≤ LF + 1 / √(n : ℝ) := add_nonneg H.lip_nonneg (by positivity)
  have hIa : Integrable (fun w => hingeSq F κ₂ G n g (v + s • w)) (stdGaussian E) :=
    integrable_comp_affine hLp hlip v s
  have hIb : Integrable (fun w => hingeSq F κ₂ G n g w) (stdGaussian E) := by
    simpa using integrable_comp_affine hLp hlip 0 1
  have hlev := hingeSq_level H n g
  constructor
  · calc ∫ w, hingeSq F κ₂ G n g (v + s • w) ∂stdGaussian E
        ≤ ∫ w, ((1 - s) * hingeψ F κ₂ G g y'' + s * hingeSq F κ₂ G n g w) ∂stdGaussian E :=
          integral_mono hIa ((integrable_const _).add (hIb.const_mul _)) hval
      _ = (1 - s) * hingeψ F κ₂ G g y'' + s * ∫ w, hingeSq F κ₂ G n g w ∂stdGaussian E := by
          rw [integral_add (integrable_const _) (hIb.const_mul _), integral_const, probReal_univ, one_smul,
            integral_const_mul]
      _ ≤ fs + h1 + 29 * s * κ₂ * G := by
          have h1' := mul_le_mul_of_nonneg_left hψy (by linarith : (0 : ℝ) ≤ 1 - s)
          have h2' := mul_le_mul_of_nonneg_left hlev hs0
          nlinarith
  · -- the norm: `|B_g⁻¹ y''| ≤ |y''| + (1/b - 1) τ₁/|g| ≤ |y''| + C_w`
    have hinv : b⁻¹ ≤ 1 + C * ‖g‖ / (3 * G / 80) := by
      rcases min_choice 1 (3 * G / 80 / (C * ‖g‖)) with h | h
      · rw [hbdef, hingeB, ← hCdef, h, inv_one]
        have : 0 ≤ C * ‖g‖ / (3 * G / 80) := by positivity
        linarith
      · rw [hbdef, hingeB, ← hCdef, h, inv_div]
        linarith
    have hb1 : 1 ≤ b⁻¹ := one_le_inv_iff₀.2 ⟨hb0, hingeB_le_one κ₂ G n g⟩
    have ha : ⟪unitDir g, y''⟫ = ‖g‖⁻¹ * (3 * G / 80) := by rw [inner_unitDir_left, hlead]
    have hsq : ‖sqz g b⁻¹ y''‖ ≤ ‖y''‖ + C := by
      rw [sqz_apply]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_unitDir hg, mul_one, Real.norm_eq_abs, ha,
        abs_of_nonpos (by
          have : 0 ≤ ‖g‖⁻¹ * (3 * G / 80) := by positivity
          nlinarith)]
      have : -((1 - b⁻¹) * (‖g‖⁻¹ * (3 * G / 80))) ≤ C * ‖g‖ / (3 * G / 80) * (‖g‖⁻¹ * (3 * G / 80)) := by
        have : 0 ≤ ‖g‖⁻¹ * (3 * G / 80) := by positivity
        nlinarith
      have e : C * ‖g‖ / (3 * G / 80) * (‖g‖⁻¹ * (3 * G / 80)) = C := by field_simp
      linarith
    rw [hv, norm_smul, Real.norm_of_nonneg (by linarith)]
    have := norm_nonneg (sqz g b⁻¹ y'')
    nlinarith

/-- **Lemma 7.4 of the paper**, the width: for `ψ_g(B_g 0) ≤ f⋆ + b` and `0 < D ≤ ρ`, the cut
`{y' : |y'| ≤ ρ, ψ_g(B_g y') ≤ f⋆ + b}` is convex, holds the origin and has Gaussian width at most `(ρ/D)(W + D)`
when the cut `{y : |y| ≤ D, F(y) ≤ f⋆ + b}` of the frame has width at most `W`. -/
theorem hingeSq_width (H : HingeHyp F LF fs κ₂ G) (n : ℕ) (g : E) {b ρ D W : ℝ} (hD : 0 < D) (hρ : D ≤ ρ)
    (h0 : hingeSq F κ₂ G n g 0 ≤ fs + b)
    (hW : gaussianWidth {y : E | ‖y‖ ≤ D ∧ F y ≤ fs + b} (stdGaussian E) ≤ W) :
    Convex ℝ {y' : E | ‖y'‖ ≤ ρ ∧ hingeSq F κ₂ G n g y' ≤ fs + b} ∧
      (0 : E) ∈ {y' : E | ‖y'‖ ≤ ρ ∧ hingeSq F κ₂ G n g y' ≤ fs + b} ∧
      gaussianWidth {y' : E | ‖y'‖ ≤ ρ ∧ hingeSq F κ₂ G n g y' ≤ fs + b} (stdGaussian E) ≤ ρ / D * (W + D) := by
  have hc := hingeSq_convex H n g
  have hρ0 : 0 < ρ := hD.trans_le hρ
  set ψ := hingeSq F κ₂ G n g with hψ
  set B := sqz g (hingeB κ₂ G n g) with hBdef
  have hb := abs_hingeB_le H.G_pos.le κ₂ n g
  -- the cut at a radius `r` is convex and holds the origin
  have hconv : ∀ r : ℝ, Convex ℝ {y' : E | ‖y'‖ ≤ r ∧ ψ y' ≤ fs + b} := fun r => by
    intro x hx y hy a c ha hc' hac
    have hx1 : ‖x‖ ≤ r := hx.1
    have hy1 : ‖y‖ ≤ r := hy.1
    have hx2 : ψ x ≤ fs + b := hx.2
    have hy2 : ψ y ≤ fs + b := hy.2
    have hr : r = a * r + c * r := by rw [← add_mul, hac, one_mul]
    have hf : fs + b = a * (fs + b) + c * (fs + b) := by rw [← add_mul, hac, one_mul]
    refine ⟨(norm_add_le _ _).trans ?_, (hc.2 (mem_univ x) (mem_univ y) ha hc' hac).trans ?_⟩
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc']
      linarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hc']
    · simp only [smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hc']
  have hmem0 : ∀ r : ℝ, 0 ≤ r → (0 : E) ∈ {y' : E | ‖y'‖ ≤ r ∧ ψ y' ≤ fs + b} := fun r hr =>
    ⟨by rw [norm_zero]; exact hr, h0⟩
  refine ⟨hconv ρ, hmem0 ρ hρ0.le, ?_⟩
  set Kρ := {y' : E | ‖y'‖ ≤ ρ ∧ ψ y' ≤ fs + b} with hKρ
  set KD := {y' : E | ‖y'‖ ≤ D ∧ ψ y' ≤ fs + b} with hKD
  set Ks := {y : E | ‖y‖ ≤ D ∧ F y ≤ fs + b} with hKs
  have hMρ : ∀ p ∈ Kρ, ‖p‖ ≤ ρ := fun p hp => hp.1
  have hMD : ∀ p ∈ KD, ‖p‖ ≤ D := fun p hp => hp.1
  have hMs : ∀ p ∈ Ks, ‖p‖ ≤ D := fun p hp => hp.1
  have hF0 : F 0 ≤ fs + b := by
    have : F 0 ≤ ψ 0 := by
      rw [hψ, hingeSq_eq, map_zero]
      have : 0 ≤ 320 * κ₂ * max (0.95 * (3 * G / 80) - ⟪hingeB κ₂ G n g • g, (0 : E)⟫) 0 :=
        mul_nonneg (by linarith [H.κ_nonneg]) (le_max_right _ _)
      linarith
    linarith
  have hneρ : Kρ.Nonempty := ⟨0, hmem0 ρ hρ0.le⟩
  have hneD : KD.Nonempty := ⟨0, hmem0 D hD.le⟩
  have hnes : Ks.Nonempty := ⟨0, by rw [norm_zero]; exact hD.le, hF0⟩
  -- (i) the cut at `ρ` lies in `ρ/D` times the cut at `D`
  have hi : ∀ ξ, supportFn Kρ ξ ≤ ρ / D * supportFn KD ξ := fun ξ => by
    have : Nonempty Kρ := hneρ.to_subtype
    refine ciSup_le fun x => ?_
    have hx := x.2
    have ht0 : 0 ≤ D / ρ := by positivity
    have ht1 : D / ρ ≤ 1 := (div_le_one hρ0).2 hρ
    have hmem : (D / ρ) • (x : E) ∈ KD := by
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg ht0]
        calc D / ρ * ‖(x : E)‖ ≤ D / ρ * ρ := mul_le_mul_of_nonneg_left hx.1 ht0
          _ = D := by field_simp
      · have := hc.2 (mem_univ (x : E)) (mem_univ (0 : E)) ht0 (by linarith : (0 : ℝ) ≤ 1 - D / ρ) (by ring)
        rw [smul_zero, add_zero] at this
        simp only [smul_eq_mul] at this
        nlinarith [hx.2, h0]
    have := le_supportFn hMD hmem ξ
    rw [real_inner_smul_left] at this
    have e : ⟪(x : E), ξ⟫ = ρ / D * (D / ρ * ⟪(x : E), ξ⟫) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  -- (ii) the cut at `D`, read through the squeeze, lies in the frame's cut plus the direction `ĝ`
  have hii : ∀ ξ, supportFn KD ξ ≤ supportFn Ks (sqz g 0 ξ) + D * |⟪unitDir g, ξ⟫| := fun ξ => by
    have : Nonempty KD := hneD.to_subtype
    refine ciSup_le fun x => ?_
    have hx := x.2
    have hBx : B (x : E) ∈ Ks := by
      refine ⟨(norm_sqz_le g hb _).trans hx.1, ?_⟩
      have : F (B (x : E)) ≤ ψ x := by
        rw [hψ, hingeSq_eq]
        have : 0 ≤ 320 * κ₂ * max (0.95 * (3 * G / 80) - ⟪hingeB κ₂ G n g • g, (x : E)⟫) 0 :=
          mul_nonneg (by linarith [H.κ_nonneg]) (le_max_right _ _)
        linarith
      linarith [hx.2]
    rw [inner_eq_sqz_proj g (hingeB κ₂ G n g) (x : E) ξ, ← hBdef]
    have h1 := le_supportFn hMs hBx (sqz g 0 ξ)
    have h2 : ⟪unitDir g, (x : E)⟫ * ⟪unitDir g, ξ⟫ ≤ D * |⟪unitDir g, ξ⟫| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖unitDir g‖ * ‖(x : E)‖ ≤ 1 * D :=
            mul_le_mul (norm_unitDir_le g) hx.1 (norm_nonneg _) zero_le_one
        _ = D := one_mul D
    linarith
  -- (iii) integrate
  have hbρ : Bornology.IsBounded Kρ := (Metric.isBounded_closedBall (x := (0 : E)) (r := ρ)).subset
    fun p hp => by rw [Metric.mem_closedBall, dist_zero_right]; exact hp.1
  have hbD : Bornology.IsBounded KD := (Metric.isBounded_closedBall (x := (0 : E)) (r := D)).subset
    fun p hp => by rw [Metric.mem_closedBall, dist_zero_right]; exact hp.1
  have hIρ := integrable_supportFn hneρ hbρ
  have hID := integrable_supportFn hneD hbD
  have hP : ‖sqz g 0‖ ≤ 1 := opNorm_sqz_le g (by norm_num)
  have hIs : Integrable (fun ξ => supportFn Ks (sqz g 0 ξ)) (stdGaussian E) := by
    have hn1 : Integrable (fun ξ : E => ‖ξ‖) (stdGaussian E) := by simpa using integrable_norm_pow_std (E := E) 1
    refine (hn1.const_mul D).mono' ((continuous_supportFn hnes hMs).comp (sqz g 0).continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_supportFn_le hnes hMs _).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_sqz_le g (by norm_num) ξ) hD.le
  have hIa : Integrable (fun ξ : E => |⟪unitDir g, ξ⟫|) (stdGaussian E) := (integrable_inner_std _).abs
  have hcmp := integral_supportFn_clm_le hnes hMs (sqz g 0) zero_le_one hP
  have habs := integral_abs_inner_std (E := E) (unitDir g)
  have hpi : √(2 / π) ≤ 1 := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt ((div_le_one pi_pos).2 (by linarith [pi_gt_three]))
  have hu := norm_unitDir_le g
  have hWs : ∫ ξ, supportFn Ks ξ ∂stdGaussian E ≤ W := hW
  have hD' : ∫ ξ, supportFn KD ξ ∂stdGaussian E ≤ W + D := by
    calc ∫ ξ, supportFn KD ξ ∂stdGaussian E
        ≤ ∫ ξ, (supportFn Ks (sqz g 0 ξ) + D * |⟪unitDir g, ξ⟫|) ∂stdGaussian E :=
          integral_mono hID (hIs.add (hIa.const_mul D)) hii
      _ = ∫ ξ, supportFn Ks (sqz g 0 ξ) ∂stdGaussian E + D * (√(2 / π) * ‖unitDir g‖) := by
          rw [integral_add hIs (hIa.const_mul D), integral_const_mul, habs]
      _ ≤ W + D := by
          have : √(2 / π) * ‖unitDir g‖ ≤ 1 := by
            have := mul_le_mul hpi hu (norm_nonneg _) zero_le_one
            linarith
          have h1 : D * (√(2 / π) * ‖unitDir g‖) ≤ D := by nlinarith
          linarith
  show ∫ ξ, supportFn Kρ ξ ∂stdGaussian E ≤ ρ / D * (W + D)
  calc ∫ ξ, supportFn Kρ ξ ∂stdGaussian E ≤ ∫ ξ, ρ / D * supportFn KD ξ ∂stdGaussian E :=
        integral_mono hIρ (hID.const_mul _) hi
    _ = ρ / D * ∫ ξ, supportFn KD ξ ∂stdGaussian E := integral_const_mul _ _
    _ ≤ ρ / D * (W + D) := mul_le_mul_of_nonneg_left hD' (by positivity)

end HingeFrame

end BcoDim.Oct30.Count
