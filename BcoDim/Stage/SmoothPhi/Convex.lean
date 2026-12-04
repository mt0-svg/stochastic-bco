/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.SmoothPhi.Basic
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Real
public import BcoDim.Stage.Gauss.Shift

@[expose] public section

/-!
# Item 1 of Lemma 5.2 of the paper: the free energy is convex

By the Prekopa-Leindler inequality (TauCeti e0e414c, `TauCeti.hasPrekopaLeindler_volume` and
`MeasureTheory.Measure.HasPrekopaLeindler.withDensity`, `.map`, `.integral`, imported as they are):

* `hasPrekopaLeindler_stdGaussian`: `stdGaussian E` has the Prekopa-Leindler property at every weight
  `0 ≤ θ ≤ 1` (its density on `EuclideanSpace` is log-concave, then the image under `(coordIso E).symm`);
* `partitionFn_rpow_mul_le`: for convex `f̂`, `Z(c₀)^{1-θ} Z(c₁)^θ ≤ Z((1-θ) c₀ + θ c₁)`, since the integrand
  `w ↦ exp(-f̂(c + σ w)/ν)` of `Z c = E exp(-f̂(c + σ W)/ν)` is jointly log-concave in `(c, w)`;
* `convexOn_freeEnergy`: `Φ = -ν log Z` is convex.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim.Count

/-- The standard Gaussian density on `EuclideanSpace ℝ ι` is log-concave. -/
theorem logConcave_stdDensity {ι : Type*} [Fintype ι] :
    TauCeti.LogConcave fun x : EuclideanSpace ℝ ι => ENNReal.ofReal (stdDensity x) := by
  have hC : 0 < (Real.sqrt (2 * Real.pi))⁻¹ ^ (Fintype.card ι) := by positivity
  have e : (fun x : EuclideanSpace ℝ ι => ENNReal.ofReal (stdDensity x)) =
      fun x => ENNReal.ofReal (Real.exp (Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ (Fintype.card ι)) +
        -(1 / 2 * ‖x‖ ^ 2))) := by
    funext x
    rw [stdDensity_eq, Real.exp_add, Real.exp_log hC, show -‖x‖ ^ 2 / 2 = -(1 / 2 * ‖x‖ ^ 2) by ring]
  rw [e, TauCeti.logConcave_ofReal_exp_iff]
  have hconv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun x _ => norm_nonneg x) 2
  have hcc := (concaveOn_const (Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ (Fintype.card ι)))
    (convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ ι))).add (hconv.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).neg
  convert hcc using 1

/-- Prekopa-Leindler for the standard Gaussian on `EuclideanSpace ℝ ι`. -/
theorem hasPrekopaLeindler_stdGaussian_euc {ι : Type*} [Fintype ι] {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (stdGaussian (EuclideanSpace ℝ ι)).HasPrekopaLeindler θ := by
  have hv : (volume : Measure (EuclideanSpace ℝ ι)).HasPrekopaLeindler θ :=
    TauCeti.hasPrekopaLeindler_volume _ h0 h1
  have hm : Measurable fun x : EuclideanSpace ℝ ι => ENNReal.ofReal (stdDensity x) :=
    measurable_stdDensity.ennreal_ofReal
  have hw : ((volume : Measure (EuclideanSpace ℝ ι)).withDensity
      fun x => ENNReal.ofReal (stdDensity x)).HasPrekopaLeindler θ :=
    Measure.HasPrekopaLeindler.withDensity hv h0 h1 hm logConcave_stdDensity
  rw [stdGaussian_density]
  exact hw

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Prekopa-Leindler for `stdGaussian E`. -/
theorem hasPrekopaLeindler_stdGaussian {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (stdGaussian E).HasPrekopaLeindler θ := by
  have he : (stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).HasPrekopaLeindler θ :=
    hasPrekopaLeindler_stdGaussian_euc h0 h1
  exact Measure.HasPrekopaLeindler.map he (coordIso E).symm (measurePreserving_isom _)
    (fun x y => by simp)

namespace GibbsHyp

variable {fh : E → ℝ} {L ψs ν γ : ℝ} (H : GibbsHyp fh L ψs ν γ)
include H

/-- For convex `f̂`: `Z(c₀)^{1-θ} Z(c₁)^θ ≤ Z((1-θ) c₀ + θ c₁)` (Prekopa-Leindler). -/
theorem partitionFn_rpow_mul_le (hfc : ConvexOn ℝ Set.univ fh) (c₀ c₁ : E) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) :
    partitionFn fh ν γ c₀ ^ (1 - θ) * partitionFn fh ν γ c₁ ^ θ ≤
      partitionFn fh ν γ ((1 - θ) • c₀ + θ • c₁) := by
  have hσ := H.sigma_pos
  have hZ : ∀ c, partitionFn fh ν γ c =
      ∫ w, Real.exp (-fh (c + Real.sqrt (ν * γ) • w) / ν) ∂stdGaussian E := fun c => by
    unfold partitionFn
    exact integral_gaussianScaled hσ.ne' _
  rw [hZ, hZ, hZ]
  have hPL : (stdGaussian E).HasPrekopaLeindler θ := hasPrekopaLeindler_stdGaussian h0 h1
  refine Measure.HasPrekopaLeindler.integral hPL h0 h1 ?_ (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le) fun x y => ?_
  · have := H.integrable_weight ((1 - θ) • c₀ + θ • c₁)
    rwa [integrable_gaussianScaled_iff hσ.ne'] at this
  · set σ := Real.sqrt (ν * γ)
    have hν := H.hν
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
    have hpt : (1 - θ) • c₀ + θ • c₁ + σ • ((1 - θ) • x + θ • y) =
        (1 - θ) • (c₀ + σ • x) + θ • (c₁ + σ • y) := by module
    rw [hpt]
    have hcv := hfc.2 (Set.mem_univ (c₀ + σ • x)) (Set.mem_univ (c₁ + σ • y)) (sub_nonneg.mpr h1) h0
      (by ring)
    rw [smul_eq_mul, smul_eq_mul] at hcv
    have hd := div_le_div_of_nonneg_right hcv hν.le
    have e : -fh (c₀ + σ • x) / ν * (1 - θ) + -fh (c₁ + σ • y) / ν * θ =
        -(((1 - θ) * fh (c₀ + σ • x) + θ * fh (c₁ + σ • y)) / ν) := by ring
    rw [e, neg_div]
    exact neg_le_neg hd

/-- Item 1 of Lemma 5.2 of the paper: for convex `f̂` the free energy `Φ = -ν log Z` is convex. -/
theorem convexOn_freeEnergy (hfc : ConvexOn ℝ Set.univ fh) : ConvexOn ℝ Set.univ (freeEnergy fh ν γ) := by
  refine ⟨convex_univ, fun c₀ _ c₁ _ a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have h1 : b ≤ 1 := by linarith
  have hPL := H.partitionFn_rpow_mul_le hfc c₀ c₁ hb h1
  have hZ0 := H.partitionFn_pos c₀
  have hZ1 := H.partitionFn_pos c₁
  have hp0 := Real.rpow_pos_of_pos hZ0 (1 - b)
  have hp1 := Real.rpow_pos_of_pos hZ1 b
  have hlog := Real.log_le_log (mul_pos hp0 hp1) hPL
  rw [Real.log_mul hp0.ne' hp1.ne', Real.log_rpow hZ0, Real.log_rpow hZ1] at hlog
  unfold freeEnergy
  simp only [smul_eq_mul]
  have := mul_le_mul_of_nonneg_left hlog H.hν.le
  linarith

end GibbsHyp

end BcoDim.Stage
