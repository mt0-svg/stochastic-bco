/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.SmoothPhi.Descent
public import BcoDim.Stage.SmoothPhi.Convex
public import Mathlib.Tactic.Linter.HaveILetI

@[expose] public section

/-!
# Lemma 4.2 of the paper under `GibbsHyp`, for convex `f̂`

* `firstOrder_freeEnergy`: convexity and smoothness, `FirstOrder Φ (-(1/γ) m) (1/γ)` (Convex.lean and Descent.lean);
* `fh_add_gibbsMean_le`: `f̂(c + m(c)) ≤ Φ(c)`: Jensen's inequality for the convex `f̂(c + ·)` under the
  Gibbs law, then Gibbs' inequality `E_π f̂(c + x) ≤ Φ(c)` (Basic.lean), with no KL divergence;
* `freeEnergy_le`: the bound `Φ(c) ≤ f̂(c) + G/50` in the form `Φ(c) ≤ f̂(c) + ν n log(1/λ) + L λ σ √n` for every `0 < λ ≤ 1`
  (`σ = √(νγ)`): the Gaussian test law `N(0, λ²σ² I)` through the scale comparison `λⁿ E g(λW) ≤ E g(W)`
  (Shift.lean), the Lipschitz bound and Jensen's inequality for `exp`;
* `sq_norm_gibbsMean_le`: `‖m(c)‖² ≤ 2γ(Φ(c) - f⋆)`, from `FirstOrder.sq_norm_le`, which gives the mean bound.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace GibbsHyp

variable {fh : E → ℝ} {L ψs ν γ : ℝ} (H : GibbsHyp fh L ψs ν γ)
include H

/-- Convexity and smoothness in Lemma 4.2 of the paper: `Φ` is convex and `1/γ`-smooth with gradient `-m/γ`. -/
theorem firstOrder_freeEnergy (hfc : ConvexOn ℝ Set.univ fh) :
    FirstOrder (freeEnergy fh ν γ) (fun c => -(1 / γ) • gibbsMean fh ν γ c) (1 / γ) :=
  firstOrder_of_convexOn_of_descent (H.convexOn_freeEnergy hfc) H.freeEnergy_descent

/-- The bound `f̂(c + m(c)) ≤ Φ(c)` of Lemma 4.2 of the paper. -/
theorem fh_add_gibbsMean_le (hfc : ConvexOn ℝ Set.univ fh) (c : E) :
    fh (c + gibbsMean fh ν γ c) ≤ freeEnergy fh ν γ c := by
  haveI := H.isProbabilityMeasure_gibbsLaw c
  have hg : ConvexOn ℝ Set.univ (fun x => fh (c + x)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h := hfc.2 (Set.mem_univ (c + x)) (Set.mem_univ (c + y)) ha hb hab
    have e : a • (c + x) + b • (c + y) = c + (a • x + b • y) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rwa [e] at h
  have hj := hg.map_integral_le (μ := gibbsLaw fh ν γ c) (f := fun x => x)
    (H.continuous_fh.comp (continuous_const.add continuous_id)).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) (H.integrable_id_gibbsLaw c)
    (H.integrable_fh_gibbsLaw c)
  rw [H.integral_id_gibbsLaw c] at hj
  exact hj.trans (H.integral_fh_gibbsLaw_le c)

/-- The bound `Φ(c) ≤ f̂(c) + G/50` of Lemma 4.2 of the paper before the choice of `λ`: for `0 < λ ≤ 1`,
`Φ(c) ≤ f̂(c) + ν n log(1/λ) + L λ √(νγ) √n`. -/
theorem freeEnergy_le (c : E) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    freeEnergy fh ν γ c ≤ fh c + ν * Module.finrank ℝ E * Real.log (1 / lam) +
      L * lam * Real.sqrt (ν * γ) * Real.sqrt (Module.finrank ℝ E) := by
  have hν := H.hν
  have hσ := H.sigma_pos
  have hK : 0 ≤ L * Real.sqrt (ν * γ) * lam / ν :=
    div_nonneg (mul_nonneg (mul_nonneg H.hL hσ.le) h0.le) hν.le
  -- the test function `Y w = -f̂(c)/ν - K ‖w‖`, `K = L σ λ / ν`
  have hnorm : Integrable (fun w : E => ‖w‖) (stdGaussian E) := by
    simpa using integrable_norm_pow_std (E := E) 1
  have hYi : Integrable (fun w : E => -fh c / ν - L * Real.sqrt (ν * γ) * lam / ν * ‖w‖) (stdGaussian E) :=
    (integrable_const _).sub (hnorm.const_mul _)
  have hYcont : Continuous fun w : E => -fh c / ν - L * Real.sqrt (ν * γ) * lam / ν * ‖w‖ := by fun_prop
  have hexpYi : Integrable (fun w : E => Real.exp (-fh c / ν - L * Real.sqrt (ν * γ) * lam / ν * ‖w‖))
      (stdGaussian E) := by
    refine (integrable_const (Real.exp (-fh c / ν))).mono' (Real.continuous_exp.comp hYcont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg w])
  -- Jensen: `exp(-f̂(c)/ν - K √n) ≤ E exp(Y)`
  have hJ := convexOn_exp.map_integral_le (μ := stdGaussian E) Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hYi hexpYi
  rw [integral_sub (integrable_const _) (hnorm.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hJ
  have hJ' : Real.exp (-fh c / ν - L * Real.sqrt (ν * γ) * lam / ν * Real.sqrt (Module.finrank ℝ E)) ≤
      ∫ w, Real.exp (-fh c / ν - L * Real.sqrt (ν * γ) * lam / ν * ‖w‖) ∂stdGaussian E := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hJ
    have := mul_le_mul_of_nonneg_left (integral_norm_le_sqrt (E := E)) hK
    linarith
  -- the scale comparison: `λⁿ E exp(Y) ≤ Z(c)`
  have hwi : Integrable (fun w : E => Real.exp (-fh (c + Real.sqrt (ν * γ) • w) / ν)) (stdGaussian E) := by
    have := H.integrable_weight c
    rwa [integrable_gaussianScaled_iff hσ.ne'] at this
  have hZ : partitionFn fh ν γ c = ∫ w, Real.exp (-fh (c + Real.sqrt (ν * γ) • w) / ν) ∂stdGaussian E := by
    unfold partitionFn
    exact integral_gaussianScaled hσ.ne' _
  have hgm : Measurable fun w : E => ENNReal.ofReal (Real.exp (-fh (c + Real.sqrt (ν * γ) • w) / ν)) := by
    have := H.continuous_fh
    exact (by fun_prop : Continuous fun w : E => Real.exp (-fh (c + Real.sqrt (ν * γ) • w) / ν)).measurable
      |>.ennreal_ofReal
  have hsc := lintegral_smul_le _ hgm h0 h1
  rw [← ofReal_integral_eq_lintegral_ofReal hwi (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
    ← hZ] at hsc
  have hmono : ∫⁻ w, ENNReal.ofReal (Real.exp (-fh c / ν - L * Real.sqrt (ν * γ) * lam / ν * ‖w‖))
      ∂stdGaussian E ≤
      ∫⁻ w, ENNReal.ofReal (Real.exp (-fh (c + Real.sqrt (ν * γ) • lam • w) / ν)) ∂stdGaussian E := by
    refine lintegral_mono fun w => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hl := H.lip (c + Real.sqrt (ν * γ) • lam • w) c
    rw [add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hσ,
      abs_of_pos h0] at hl
    have hle : fh (c + Real.sqrt (ν * γ) • lam • w) ≤ fh c + L * (Real.sqrt (ν * γ) * (lam * ‖w‖)) := by
      linarith [le_abs_self (fh (c + Real.sqrt (ν * γ) • lam • w) - fh c)]
    have e : -fh c / ν - L * Real.sqrt (ν * γ) * lam / ν * ‖w‖ =
        -(fh c + L * (Real.sqrt (ν * γ) * (lam * ‖w‖))) / ν := by ring
    rw [e, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hle hν.le
  rw [← ofReal_integral_eq_lintegral_ofReal hexpYi (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    at hmono
  have hZpos := H.partitionFn_pos c
  have hlow : lam ^ Module.finrank ℝ E *
      ∫ w, Real.exp (-fh c / ν - L * Real.sqrt (ν * γ) * lam / ν * ‖w‖) ∂stdGaussian E ≤
      partitionFn fh ν γ c := by
    have h2 := (mul_le_mul' le_rfl hmono).trans hsc
    rw [← ENNReal.ofReal_mul (pow_pos h0 _).le, ENNReal.ofReal_le_ofReal_iff hZpos.le] at h2
    exact h2
  have hlow' : lam ^ Module.finrank ℝ E *
      Real.exp (-fh c / ν - L * Real.sqrt (ν * γ) * lam / ν * Real.sqrt (Module.finrank ℝ E)) ≤
      partitionFn fh ν γ c :=
    (mul_le_mul_of_nonneg_left hJ' (pow_pos h0 _).le).trans hlow
  -- logarithms
  have hlog := Real.log_le_log (mul_pos (pow_pos h0 _) (Real.exp_pos _)) hlow'
  rw [Real.log_mul (pow_pos h0 _).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
  unfold freeEnergy
  have hl1 : Real.log (1 / lam) = -Real.log lam := by rw [one_div, Real.log_inv]
  rw [hl1]
  have h3 := mul_le_mul_of_nonneg_left hlog hν.le
  have e1 : ν * (↑(Module.finrank ℝ E) * Real.log lam +
      (-fh c / ν - L * Real.sqrt (ν * γ) * lam / ν * Real.sqrt (Module.finrank ℝ E))) =
      ν * ↑(Module.finrank ℝ E) * Real.log lam - fh c -
        L * lam * Real.sqrt (ν * γ) * Real.sqrt (Module.finrank ℝ E) := by
    field_simp
    ring
  rw [e1] at h3
  nlinarith [h3]

/-- `‖m(c)‖² ≤ 2γ(Φ(c) - f⋆)`, from the smoothness (`FirstOrder.sq_norm_le`). -/
theorem sq_norm_gibbsMean_le (hfc : ConvexOn ℝ Set.univ fh) (c : E) :
    ‖gibbsMean fh ν γ c‖ ^ 2 ≤ 2 * γ * (freeEnergy fh ν γ c - ψs) := by
  have hγ := H.hγ
  have h := (H.firstOrder_freeEnergy hfc).sq_norm_le (one_div_pos.mpr hγ) H.freeEnergy_ge c
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hγ)] at h
  have e : (1 / γ * ‖gibbsMean fh ν γ c‖) ^ 2 / (2 * (1 / γ)) = ‖gibbsMean fh ν γ c‖ ^ 2 / (2 * γ) := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  linarith

end GibbsHyp

end BcoDim.Stage
