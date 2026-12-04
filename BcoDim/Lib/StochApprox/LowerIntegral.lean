/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecDescentStep
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Lower integrals: the gate and the square root

Two facts on lower Lebesgue integrals of functions that need not be measurable, the statements `GateSpec` and
`SqrtJensenSpec` of `BcoDim.Lib.StochApprox.SpecDescentStep`. A function equal at each point to a measurable `f` or to `⊤`
has, when its integral is finite, at most the integral of `f`. Jensen for the square root under a probability measure,
`∫⁻ f^{1/2} ≤ (∫⁻ f)^{1/2}`, holds for every function, through a measurable minorant of the same integral.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace BcoDim.Lib

/-- A function equal at each point to a measurable `f` or to `⊤` has, when its lower integral is finite, at most the
integral of `f`. -/
theorem lintegral_gate_le : GateSpec := by
  intro α _ μ f g hf hg hfin
  obtain ⟨m, hm, hmg, hint⟩ := exists_measurable_le_lintegral_eq μ g
  have hB : MeasurableSet {x | f x < m x} := measurableSet_lt hf hm
  have hind : {x | f x < m x}.indicator (fun _ => (⊤ : ℝ≥0∞)) ≤ g := by
    intro x
    by_cases hx : f x < m x
    · have hgx : g x = ⊤ := by
        rcases hg x with h | h
        · exfalso
          have hle : m x ≤ g x := hmg x
          rw [h] at hle
          exact absurd hx (not_lt.mpr hle)
        · exact h
      rw [Set.indicator_of_mem (show x ∈ {x | f x < m x} from hx), hgx]
    · rw [Set.indicator_of_notMem (show x ∉ {x | f x < m x} from hx)]
      exact zero_le
  have hle : ∫⁻ x, {x | f x < m x}.indicator (fun _ => (⊤ : ℝ≥0∞)) x ∂μ ≤ ∫⁻ x, g x ∂μ := lintegral_mono hind
  rw [lintegral_indicator_const hB] at hle
  have hμB : μ {x | f x < m x} = 0 := by
    by_contra h
    rw [ENNReal.top_mul h] at hle
    exact hfin (top_le_iff.mp hle)
  have hae : ∀ᵐ x ∂μ, m x ≤ f x := by
    rw [ae_iff]
    simp only [not_le]
    exact hμB
  calc ∫⁻ x, g x ∂μ = ∫⁻ x, m x ∂μ := hint
    _ ≤ ∫⁻ x, f x ∂μ := lintegral_mono_ae hae

/-- Jensen for the square root under a probability measure, for every function: `∫⁻ f^{1/2} ≤ (∫⁻ f)^{1/2}`. -/
theorem lintegral_rpow_half_le : SqrtJensenSpec := by
  intro α _ μ _ f
  obtain ⟨m, hm, hmf, hint⟩ := exists_measurable_le_lintegral_eq μ (fun x => f x ^ (1 / 2 : ℝ))
  have hsq : ∀ x, m x ^ (2 : ℝ) ≤ f x := by
    intro x
    have hx : m x ≤ f x ^ (1 / 2 : ℝ) := hmf x
    have h1 : m x ^ (2 : ℝ) ≤ (f x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hx (by norm_num)
    rw [← ENNReal.rpow_mul] at h1
    have h2 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [h2, ENNReal.rpow_one] at h1
    exact h1
  have hcs : ∫⁻ x, m x ∂μ ≤ (∫⁻ x, m x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.two_two) hm.aemeasurable
      (aemeasurable_const : AEMeasurable (fun _ : α => (1 : ℝ≥0∞)) μ)
    simpa [ENNReal.one_rpow] using h
  have hpow : ∫⁻ x, m x ^ (2 : ℝ) ∂μ ≤ ∫⁻ x, f x ∂μ := lintegral_mono hsq
  calc ∫⁻ x, f x ^ (1 / 2 : ℝ) ∂μ = ∫⁻ x, m x ∂μ := hint
    _ ≤ (∫⁻ x, m x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := hcs
    _ ≤ (∫⁻ x, f x ∂μ) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hpow (by norm_num)

end BcoDim.Lib
