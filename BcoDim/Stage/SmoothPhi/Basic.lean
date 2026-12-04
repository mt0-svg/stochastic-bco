/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Gauss.Transfer

@[expose] public section

/-!
# Lemma 5.2 of the paper: the Gibbs weight, the partition function, the Gibbs law

Setting of Lemma 5.2 of the paper, in the simplified form used here:
`f̂` with `|f̂ x - f̂ y| ≤ L ‖x - y‖` and `f̂ ≥ f⋆`, a temperature
`ν > 0` and a step `γ > 0`; the reference law `N = N(0, νγ I) = gaussianScaled √(νγ)`, the weight
`w_c(x) = exp(-f̂(c + x)/ν) ∈ (0, exp(-f⋆/ν)]`, the partition function `Z c = ∫ w_c dN`, the free energy
`Φ = -ν log Z` and the Gibbs mean `m c = Z⁻¹ ∫ w_c(x) x dN` (all of Count/Defs.lean).

* `GibbsHyp`: the hypotheses. Under them every function of polynomial growth is integrable against `w_c N`
  (`integrable_weight_smul`), `0 < Z c ≤ exp(-f⋆/ν)` and `Φ ≥ f⋆`.
* `gibbsLaw fh ν γ c`: the Gibbs law `π^c = (w_c/Z c) N`, a probability measure; `∫ F dπ^c = Z⁻¹ ∫ w_c F dN`; its
  mean is `m c`.
* `integral_mul_exp_ge`: Jensen's inequality for `exp` in the tangent form `∫ w e^Y ≥ e^a (∫ w + ∫ w Y - a ∫ w)`,
  which needs no probability measure (one application of Jensen's
  inequality each).
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim.Count

/-- Jensen's inequality for `exp` in tangent form: `e^a (∫ w + ∫ w Y - a ∫ w) ≤ ∫ w e^Y` for `w ≥ 0`. -/
theorem integral_mul_exp_ge {α : Type*} [MeasurableSpace α] {μ : Measure α} {w Y : α → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwi : Integrable w μ) (hwY : Integrable (fun x => w x * Y x) μ)
    (hwe : Integrable (fun x => w x * Real.exp (Y x)) μ) (a : ℝ) :
    Real.exp a * ((∫ x, w x ∂μ) + (∫ x, w x * Y x ∂μ) - a * ∫ x, w x ∂μ) ≤ ∫ x, w x * Real.exp (Y x) ∂μ := by
  have hpt : ∀ x, Real.exp a * (w x + w x * Y x - a * w x) ≤ w x * Real.exp (Y x) := by
    intro x
    have h1 : Real.exp a * (1 + (Y x - a)) ≤ Real.exp a * Real.exp (Y x - a) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (Y x - a)]) (Real.exp_pos a).le
    rw [← Real.exp_add, add_sub_cancel] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hw x)
    nlinarith [h2]
  have hint : Integrable (fun x => Real.exp a * (w x + w x * Y x - a * w x)) μ :=
    ((hwi.add hwY).sub (hwi.const_mul a)).const_mul _
  calc Real.exp a * ((∫ x, w x ∂μ) + (∫ x, w x * Y x ∂μ) - a * ∫ x, w x ∂μ)
      = ∫ x, Real.exp a * (w x + w x * Y x - a * w x) ∂μ := by
        rw [integral_const_mul, integral_sub (f := fun x => w x + w x * Y x) (g := fun x => a * w x)
          (hwi.add hwY) (hwi.const_mul a), integral_add hwi hwY,
          integral_const_mul]
    _ ≤ ∫ x, w x * Real.exp (Y x) ∂μ := integral_mono hint hwe hpt

/-- Jensen's inequality for `exp`, normalised: `(∫ w) e^{(∫ w Y)/(∫ w)} ≤ ∫ w e^Y` when `∫ w > 0`. -/
theorem integral_mul_exp_ge' {α : Type*} [MeasurableSpace α] {μ : Measure α} {w Y : α → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hwi : Integrable w μ) (hwY : Integrable (fun x => w x * Y x) μ)
    (hwe : Integrable (fun x => w x * Real.exp (Y x)) μ) (hpos : 0 < ∫ x, w x ∂μ) :
    (∫ x, w x ∂μ) * Real.exp ((∫ x, w x * Y x ∂μ) / ∫ x, w x ∂μ) ≤ ∫ x, w x * Real.exp (Y x) ∂μ := by
  have h := integral_mul_exp_ge hw hwi hwY hwe ((∫ x, w x * Y x ∂μ) / ∫ x, w x ∂μ)
  have e : (∫ x, w x * Y x ∂μ) / (∫ x, w x ∂μ) * ∫ x, w x ∂μ = ∫ x, w x * Y x ∂μ :=
    div_mul_cancel₀ _ hpos.ne'
  rw [e] at h
  linarith [h]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The hypotheses of Lemma 5.2 of the paper on `f̂` (Lipschitz constant `L`, lower bound `f⋆`) and the temperature. -/
structure GibbsHyp (fh : E → ℝ) (L ψs ν γ : ℝ) : Prop where
  hL : 0 ≤ L
  lip : ∀ x y, |fh x - fh y| ≤ L * ‖x - y‖
  lower : ∀ x, ψs ≤ fh x
  hν : 0 < ν
  hγ : 0 < γ

namespace GibbsHyp

variable {fh : E → ℝ} {L ψs ν γ : ℝ} (H : GibbsHyp fh L ψs ν γ)
include H

theorem sigma_pos : 0 < Real.sqrt (ν * γ) := Real.sqrt_pos.mpr (mul_pos H.hν H.hγ)

theorem sigma_sq : Real.sqrt (ν * γ) ^ 2 = ν * γ := Real.sq_sqrt (mul_pos H.hν H.hγ).le

theorem continuous_fh : Continuous fh := continuous_of_lip H.lip

theorem weight_le (c x : E) : Real.exp (-fh (c + x) / ν) ≤ Real.exp (-ψs / ν) := by
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (H.lower _) H.hν.le

theorem continuous_weight (c : E) : Continuous fun x => Real.exp (-fh (c + x) / ν) := by
  have := H.continuous_fh
  fun_prop

/-- The weight times a continuous function of polynomial growth is integrable under `N(0, νγ I)`. -/
theorem integrable_weight_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (c : E) {g : E → G}
    (hg : Continuous g) (C : ℝ) (k : ℕ) (hgr : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ k) :
    Integrable (fun x => Real.exp (-fh (c + x) / ν) • g x) (gaussianScaled (Real.sqrt (ν * γ))) := by
  set σ := Real.sqrt (ν * γ)
  have hσ := H.sigma_pos
  have hC : 0 ≤ C := by
    have := hgr 0
    simp only [norm_zero, add_zero, one_pow, mul_one] at this
    exact (norm_nonneg _).trans this
  rw [integrable_gaussianScaled_iff hσ.ne']
  refine integrable_of_norm_le_poly ?_ (Real.exp (-ψs / ν) * C * (1 + σ) ^ k) k fun w => ?_
  · exact ((H.continuous_weight c).comp (continuous_const_smul σ)).smul (hg.comp (continuous_const_smul σ))
      |>.aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 := H.weight_le c (σ • w)
    have h2 := hgr (σ • w)
    have h3 : 1 + ‖σ • w‖ ≤ (1 + σ) * (1 + ‖w‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
      nlinarith [norm_nonneg w, hσ.le]
    have h4 : (1 + ‖σ • w‖) ^ k ≤ (1 + σ) ^ k * (1 + ‖w‖) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h3 k
    calc Real.exp (-fh (c + σ • w) / ν) * ‖g (σ • w)‖
        ≤ Real.exp (-ψs / ν) * (C * (1 + ‖σ • w‖) ^ k) :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (-ψs / ν) * (C * ((1 + σ) ^ k * (1 + ‖w‖) ^ k)) := by gcongr
      _ = _ := by ring

theorem integrable_weight (c : E) :
    Integrable (fun x => Real.exp (-fh (c + x) / ν)) (gaussianScaled (Real.sqrt (ν * γ))) := by
  have := H.integrable_weight_smul c (g := fun _ => (1 : ℝ)) continuous_const 1 0 (fun x => by simp)
  simpa using this

theorem integrable_weight_smul_id (c : E) :
    Integrable (fun x => Real.exp (-fh (c + x) / ν) • x) (gaussianScaled (Real.sqrt (ν * γ))) :=
  H.integrable_weight_smul c continuous_id 1 1 (fun x => by simp)

theorem integrable_weight_mul_inner (c u : E) :
    Integrable (fun x => Real.exp (-fh (c + x) / ν) * ⟪u, x⟫) (gaussianScaled (Real.sqrt (ν * γ))) := by
  refine H.integrable_weight_smul c (g := fun x => ⟪u, x⟫) (by fun_prop) ‖u‖ 1 fun x => ?_
  rw [Real.norm_eq_abs, pow_one]
  calc |⟪u, x⟫| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
    _ ≤ ‖u‖ * (1 + ‖x‖) := by gcongr; linarith

theorem integrable_weight_mul_fh (c : E) :
    Integrable (fun x => Real.exp (-fh (c + x) / ν) * fh (c + x)) (gaussianScaled (Real.sqrt (ν * γ))) := by
  refine H.integrable_weight_smul c (g := fun x => fh (c + x)) (by have := H.continuous_fh; fun_prop)
    ((|fh 0| + L) * (1 + ‖c‖)) 1 fun x => ?_
  rw [Real.norm_eq_abs, pow_one]
  have h := abs_le_of_lip H.hL H.lip (c + x)
  have hn : 1 + ‖c + x‖ ≤ (1 + ‖c‖) * (1 + ‖x‖) := by
    nlinarith [norm_add_le c x, norm_nonneg c, norm_nonneg x, mul_nonneg (norm_nonneg c) (norm_nonneg x)]
  calc |fh (c + x)| ≤ (|fh 0| + L) * (1 + ‖c + x‖) := h
    _ ≤ (|fh 0| + L) * ((1 + ‖c‖) * (1 + ‖x‖)) := by
        gcongr; exact add_nonneg (abs_nonneg _) H.hL
    _ = _ := by ring

theorem integrable_weight_mul_exp_inner (c u : E) :
    Integrable (fun x => Real.exp (-fh (c + x) / ν) * Real.exp (⟪u, x⟫))
      (gaussianScaled (Real.sqrt (ν * γ))) := by
  set σ := Real.sqrt (ν * γ)
  rw [integrable_gaussianScaled_iff H.sigma_pos.ne']
  have hi := (integrable_exp_inner_std (E := E) u σ).const_mul (Real.exp (-ψs / ν))
  refine hi.mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact (((H.continuous_weight c).comp (continuous_const_smul σ)).mul
      (Real.continuous_exp.comp ((continuous_const.inner continuous_id).comp (continuous_const_smul σ))))
      |>.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)), inner_smul_right]
    exact mul_le_mul_of_nonneg_right (H.weight_le c _) (Real.exp_pos _).le

theorem partitionFn_pos (c : E) : 0 < partitionFn fh ν γ c := by
  unfold partitionFn
  rw [integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le) (H.integrable_weight c)]
  have : Function.support (fun x => Real.exp (-fh (c + x) / ν)) = Set.univ :=
    Set.eq_univ_of_forall fun x => (Real.exp_pos _).ne'
  rw [this, measure_univ]
  exact one_pos

theorem partitionFn_le (c : E) : partitionFn fh ν γ c ≤ Real.exp (-ψs / ν) := by
  unfold partitionFn
  calc ∫ x, Real.exp (-fh (c + x) / ν) ∂gaussianScaled (Real.sqrt (ν * γ))
      ≤ ∫ _, Real.exp (-ψs / ν) ∂gaussianScaled (Real.sqrt (ν * γ)) :=
        integral_mono (H.integrable_weight c) (integrable_const _) (H.weight_le c)
    _ = Real.exp (-ψs / ν) := by simp

/-- `Φ ≥ f⋆`. -/
theorem freeEnergy_ge (c : E) : ψs ≤ freeEnergy fh ν γ c := by
  unfold freeEnergy
  have h := Real.log_le_log (H.partitionFn_pos c) (H.partitionFn_le c)
  rw [Real.log_exp] at h
  have := mul_le_mul_of_nonneg_left h H.hν.le
  rw [mul_div_cancel₀ _ H.hν.ne'] at this
  linarith

/-- `∫ w_c x dN = Z c • m c`. -/
theorem integral_weight_smul_eq (c : E) :
    ∫ x, Real.exp (-fh (c + x) / ν) • x ∂gaussianScaled (Real.sqrt (ν * γ)) =
      partitionFn fh ν γ c • gibbsMean fh ν γ c := by
  unfold gibbsMean
  rw [smul_smul, mul_inv_cancel₀ (H.partitionFn_pos c).ne', one_smul]

/-- `∫ w_c ⟪u, x⟫ dN = Z c ⟪u, m c⟫`. -/
theorem integral_weight_mul_inner (c u : E) :
    ∫ x, Real.exp (-fh (c + x) / ν) * ⟪u, x⟫ ∂gaussianScaled (Real.sqrt (ν * γ)) =
      partitionFn fh ν γ c * ⟪u, gibbsMean fh ν γ c⟫ := by
  have h := integral_inner (𝕜 := ℝ) (H.integrable_weight_smul_id c) u
  rw [H.integral_weight_smul_eq c, inner_smul_right] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [inner_smul_right]

end GibbsHyp

/-- The Gibbs law `π^c = (w_c / Z c) N(0, νγ I)` -/
noncomputable def gibbsLaw (fh : E → ℝ) (ν γ : ℝ) (c : E) : Measure E :=
  (gaussianScaled (Real.sqrt (ν * γ))).withDensity
    fun x => ENNReal.ofReal (Real.exp (-fh (c + x) / ν) / partitionFn fh ν γ c)

namespace GibbsHyp

variable {fh : E → ℝ} {L ψs ν γ : ℝ} (H : GibbsHyp fh L ψs ν γ)
include H

theorem measurable_density (c : E) :
    Measurable fun x => ENNReal.ofReal (Real.exp (-fh (c + x) / ν) / partitionFn fh ν γ c) :=
  ((H.continuous_weight c).div_const _).measurable.ennreal_ofReal

theorem integral_gibbsLaw {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (c : E) (F : E → G) :
    ∫ x, F x ∂gibbsLaw fh ν γ c =
      ∫ x, (Real.exp (-fh (c + x) / ν) / partitionFn fh ν γ c) • F x ∂gaussianScaled (Real.sqrt (ν * γ)) := by
  unfold gibbsLaw
  rw [integral_withDensity_eq_integral_toReal_smul (H.measurable_density c)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (H.partitionFn_pos c).le)]

theorem integrable_gibbsLaw_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (c : E) {F : E → G} :
    Integrable F (gibbsLaw fh ν γ c) ↔
      Integrable (fun x => (Real.exp (-fh (c + x) / ν) / partitionFn fh ν γ c) • F x)
        (gaussianScaled (Real.sqrt (ν * γ))) := by
  unfold gibbsLaw
  rw [integrable_withDensity_iff_integrable_smul' (H.measurable_density c)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (H.partitionFn_pos c).le)]

theorem isProbabilityMeasure_gibbsLaw (c : E) : IsProbabilityMeasure (gibbsLaw fh ν γ c) := by
  constructor
  unfold gibbsLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((H.integrable_weight c).div_const _)
      (Filter.Eventually.of_forall fun x => div_nonneg (Real.exp_pos _).le (H.partitionFn_pos c).le),
    integral_div]
  change ENNReal.ofReal (partitionFn fh ν γ c / partitionFn fh ν γ c) = 1
  rw [div_self (H.partitionFn_pos c).ne', ENNReal.ofReal_one]

theorem integrable_id_gibbsLaw (c : E) : Integrable (fun x => x) (gibbsLaw fh ν γ c) := by
  rw [H.integrable_gibbsLaw_iff c]
  have := (H.integrable_weight_smul_id c).smul (partitionFn fh ν γ c)⁻¹
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.smul_apply, smul_smul]
  congr 1
  ring

theorem integral_id_gibbsLaw (c : E) : ∫ x, x ∂gibbsLaw fh ν γ c = gibbsMean fh ν γ c := by
  rw [H.integral_gibbsLaw c]
  unfold gibbsMean
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_smul, div_eq_mul_inv, mul_comm]

theorem integrable_fh_gibbsLaw (c : E) : Integrable (fun x => fh (c + x)) (gibbsLaw fh ν γ c) := by
  rw [H.integrable_gibbsLaw_iff c]
  have := (H.integrable_weight_mul_fh c).div_const (partitionFn fh ν γ c)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  ring

/-- Gibbs' inequality without the KL divergence: `E_{π^c} f̂(c + x) ≤ Φ(c)`, from `q log q ≥ q - 1`. -/
theorem integral_fh_gibbsLaw_le (c : E) : ∫ x, fh (c + x) ∂gibbsLaw fh ν γ c ≤ freeEnergy fh ν γ c := by
  set Z := partitionFn fh ν γ c
  have hZ := H.partitionFn_pos c
  set N := gaussianScaled (E := E) (Real.sqrt (ν * γ))
  set q : E → ℝ := fun x => Real.exp (-fh (c + x) / ν) / Z
  have hq : ∀ x, 0 < q x := fun x => div_pos (Real.exp_pos _) hZ
  have hlogq : ∀ x, Real.log (q x) = -fh (c + x) / ν - Real.log Z := fun x => by
    simp only [q]; rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  -- pointwise `q log q ≥ q - 1`
  have hpt : ∀ x, q x - 1 ≤ q x * (-fh (c + x) / ν - Real.log Z) := by
    intro x
    rw [← hlogq x]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (hq x))
    rw [Real.log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hq x).le
    rw [mul_sub, mul_inv_cancel₀ (hq x).ne', mul_one] at h2
    nlinarith [h2]
  have hqi : Integrable q N := (H.integrable_weight c).div_const Z
  have hqf : Integrable (fun x => q x * fh (c + x)) N := by
    refine ((H.integrable_weight_mul_fh c).div_const Z).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [q]; ring
  have hint_q : ∫ x, q x ∂N = 1 := by
    simp only [q]; rw [integral_div]; exact div_self hZ.ne'
  have hrhs : ∫ x, q x * (-fh (c + x) / ν - Real.log Z) ∂N =
      -(1 / ν) * (∫ x, q x * fh (c + x) ∂N) - Real.log Z := by
    have e : ∀ x, q x * (-fh (c + x) / ν - Real.log Z) = -(1 / ν) * (q x * fh (c + x)) - Real.log Z * q x :=
      fun x => by ring
    simp_rw [e]
    rw [integral_sub (hqf.const_mul _) (hqi.const_mul _), integral_const_mul, integral_const_mul, hint_q, mul_one]
  have hmono := integral_mono (f := fun x => q x - 1) ((hqi.sub (integrable_const 1))) ?_ hpt
  · rw [integral_sub hqi (integrable_const 1), hint_q, hrhs] at hmono
    simp only [integral_const, measure_univ, ENNReal.toReal_one, one_smul, sub_self, smul_eq_mul,
      probReal_univ] at hmono
    have hE : ∫ x, fh (c + x) ∂gibbsLaw fh ν γ c = ∫ x, q x * fh (c + x) ∂N := by
      rw [H.integral_gibbsLaw c]; rfl
    rw [hE]
    unfold freeEnergy
    have hν := H.hν
    have : (1 / ν) * ∫ x, q x * fh (c + x) ∂N ≤ -Real.log Z := by linarith
    have h2 := mul_le_mul_of_nonneg_left this hν.le
    rw [← mul_assoc, mul_one_div_cancel hν.ne', one_mul] at h2
    linarith
  · refine ((hqf.const_mul (-(1 / ν))).sub (hqi.const_mul (Real.log Z))).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring

end GibbsHyp

end BcoDim.Stage
