/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.BatchUla.Moments
public import TauCeti.Probability.Distributions.Gaussian.Moments

@[expose] public section

/-!
# The step map of a stage is a contraction (in the proof of Lemma 5.5 of the paper)

For `φ` convex and `L`-Lipschitz and `s > 0`, the gradient of `f̂ = smoothed φ s` is `L_sm`-Lipschitz with
`L_sm = √(2/π) L/s` (`steinGrad_lip`): `∇f̂(x) - ∇f̂(y) = s⁻¹ E[(φ(x + sW) - φ(y + sW)) W]`, and
`E |⟪u, W⟫| = √(2/π) ‖u‖` (`integral_abs_inner_std`, by the law `N(0, ‖u‖²)` of `⟪u, W⟫` and the absolute moment of
TauCeti). So `f̂` is first-order with constant `L_sm` (`firstOrder_smoothed`), and by co-coercivity
(Baillon and Haddad, `FirstOrder.cocoercive`) the map `F_h(x) = (1 - a) x - h ∇f̂(c + x)` is a `(1 - a)`-contraction
when `h L_sm ≤ 2 (1 - a)` (`norm_driftMap_sub_le`).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim BcoDim.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- `E |⟪u, W⟫| = √(2/π) ‖u‖` under the standard Gaussian law. -/
theorem integral_abs_inner_std (u : E) : ∫ w, |⟪u, w⟫| ∂stdGaussian E = √(2 / Real.pi) * ‖u‖ := by
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ u)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at hmap
  have e : ∫ w, |⟪u, w⟫| ∂stdGaussian E = ∫ t, |t| ∂((stdGaussian E).map (innerSL ℝ u)) := by
    rw [integral_map (innerSL ℝ u).continuous.aemeasurable (by fun_prop)]
    rfl
  rw [e, hmap, TauCeti.Probability.integral_abs_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _),
    mul_div_right_comm, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg u)]

/-- The gradient of the smoothed loss is `√(2/π) L/s`-Lipschitz. -/
theorem steinGrad_lip {φ : E → ℝ} {L s : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hs : 0 < s) (x y : E) :
    ‖steinGrad φ s x - steinGrad φ s y‖ ≤ √(2 / Real.pi) * L / s * ‖x - y‖ := by
  set v := steinGrad φ s x - steinGrad φ s y with hv
  have hx := integrable_comp_affine_smul hL hφ x s
  have hy := integrable_comp_affine_smul hL hφ y s
  have hI : Integrable (fun w : E => (φ (x + s • w) - φ (y + s • w)) • w) (stdGaussian E) :=
    (hx.sub hy).congr (Filter.Eventually.of_forall fun w => by simp only [Pi.sub_apply, sub_smul])
  have hveq : v = s⁻¹ • ∫ w, (φ (x + s • w) - φ (y + s • w)) • w ∂stdGaussian E := by
    rw [hv]
    unfold steinGrad
    rw [← smul_sub, ← integral_sub hx hy]
    simp only [sub_smul]
  have habs : Integrable (fun w : E => |⟪v, w⟫|) (stdGaussian E) := (integrable_inner_std v).abs
  have hint : Integrable (fun w : E => (φ (x + s • w) - φ (y + s • w)) * ⟪v, w⟫) (stdGaussian E) :=
    (hI.const_inner v).congr (Filter.Eventually.of_forall fun w => by simp only [real_inner_smul_right])
  have key : ‖v‖ ^ 2 ≤ s⁻¹ * (L * ‖x - y‖ * (√(2 / Real.pi) * ‖v‖)) := by
    calc ‖v‖ ^ 2 = ⟪v, v⟫ := (real_inner_self_eq_norm_sq v).symm
      _ = ⟪v, s⁻¹ • ∫ w, (φ (x + s • w) - φ (y + s • w)) • w ∂stdGaussian E⟫ := by rw [← hveq]
      _ = s⁻¹ * ∫ w, (φ (x + s • w) - φ (y + s • w)) * ⟪v, w⟫ ∂stdGaussian E := by
          rw [real_inner_smul_right, ← integral_inner hI v]
          simp only [real_inner_smul_right]
      _ ≤ s⁻¹ * ∫ w, L * ‖x - y‖ * |⟪v, w⟫| ∂stdGaussian E := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hs.le)
          refine integral_mono hint (habs.const_mul _) fun w => ?_
          have h1 := hφ (x + s • w) (y + s • w)
          rw [add_sub_add_right_eq_sub] at h1
          calc (φ (x + s • w) - φ (y + s • w)) * ⟪v, w⟫
              ≤ |(φ (x + s • w) - φ (y + s • w)) * ⟪v, w⟫| := le_abs_self _
            _ = |φ (x + s • w) - φ (y + s • w)| * |⟪v, w⟫| := abs_mul _ _
            _ ≤ L * ‖x - y‖ * |⟪v, w⟫| := by gcongr
      _ = s⁻¹ * (L * ‖x - y‖ * (√(2 / Real.pi) * ‖v‖)) := by
          rw [integral_const_mul, integral_abs_inner_std]
  rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
  · rw [← h0]; positivity
  · have e : √(2 / Real.pi) * L / s * ‖x - y‖ = s⁻¹ * (L * ‖x - y‖ * (√(2 / Real.pi) * ‖v‖)) / ‖v‖ := by
      field_simp
    rw [e, le_div_iff₀ hpos]
    nlinarith

/-- The smoothed loss is first-order with constant `√(2/π) L/s`. -/
theorem firstOrder_smoothed {φ : E → ℝ} {L s : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hc : ConvexOn ℝ Set.univ φ) (hs : 0 < s) :
    FirstOrder (smoothed φ s) (steinGrad φ s) (√(2 / Real.pi) * L / s) :=
  FirstOrder.of_convexOn (convexOn_smoothed hL hφ hc s) (fun y => hasGradientAt_smoothed hL hφ hs y)
    (steinGrad_lip hL hφ hs)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Item 1: for a first-order `Φ` with gradient `g` and constant `L_sm > 0`, the map
`x ↦ (1 - a) x - h g(c + x)` is a `(1 - a)`-contraction when `0 ≤ a ≤ 1` and `0 ≤ h L_sm ≤ 2 (1 - a)`. -/
theorem norm_driftMap_sub_le {Φ : E → ℝ} {g : E → E} {Lsm a h : ℝ} (hF : FirstOrder Φ g Lsm) (hLsm : 0 < Lsm)
    (ha1 : a ≤ 1) (hh : 0 ≤ h) (hhL : h * Lsm ≤ 2 * (1 - a)) (c x y : E) :
    ‖((1 - a) • x - h • g (c + x)) - ((1 - a) • y - h • g (c + y))‖ ≤ (1 - a) * ‖x - y‖ := by
  set d := x - y with hd
  set e := g (c + x) - g (c + y) with he
  have hco := hF.cocoercive hLsm (c + x) (c + y)
  rw [add_sub_add_left_eq_sub] at hco
  have hexp : ((1 - a) • x - h • g (c + x)) - ((1 - a) • y - h • g (c + y)) = (1 - a) • d - h • e := by
    rw [hd, he, smul_sub, smul_sub]; abel
  have hsq : ‖(1 - a) • d - h • e‖ ^ 2 = (1 - a) ^ 2 * ‖d‖ ^ 2 - 2 * (1 - a) * h * ⟪e, d⟫ + h ^ 2 * ‖e‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm d e]
    simp only [RCLike.conj_to_real]
    ring
  have hcross : h ^ 2 * ‖e‖ ^ 2 ≤ 2 * (1 - a) * h * ⟪e, d⟫ := by
    have h1 : ‖e‖ ^ 2 ≤ Lsm * ⟪e, d⟫ := by
      rw [div_le_iff₀ hLsm] at hco; linarith
    have h2 : h * (h * ‖e‖ ^ 2) ≤ h * (h * Lsm * ⟪e, d⟫) := by
      have := mul_le_mul_of_nonneg_left h1 hh
      nlinarith
    have h3 : 0 ≤ ⟪e, d⟫ := le_trans (by positivity) hco
    have h4 : h * Lsm * ⟪e, d⟫ ≤ 2 * (1 - a) * ⟪e, d⟫ := mul_le_mul_of_nonneg_right hhL h3
    nlinarith [mul_le_mul_of_nonneg_left h4 hh]
  rw [hexp]
  have h1a : 0 ≤ 1 - a := by linarith
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [hsq, mul_pow]
  linarith

end BcoDim.Stage
