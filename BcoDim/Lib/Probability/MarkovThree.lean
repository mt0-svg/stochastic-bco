/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Tactic.Lemma

/-!
# Three Markov bounds on one law

Markov's inequality for the nonnegative functions `ofReal ∘ g`, `ofReal ∘ (F - Flow)` and
`ofReal ∘ ‖·‖` bounds the measure of each set where the function exceeds its threshold by `1/16`
(the thresholds are chosen so that the bounds are `1/16` each). The union bound adds the three
bounds to `3/16`.
-/

public section

open MeasureTheory

namespace BcoDim.Lib

/-- Markov's inequality above a positive threshold: if the integral of `ofReal ∘ h` is at most
`ofReal c`, then `μ {t < h}` is at most `ofReal (c / t)`. -/
private lemma measure_lt_le_ofReal_div {E : Type} [MeasurableSpace E] (μ : Measure E) {h : E → ℝ}
    (hh : Measurable h) {t c : ℝ} (ht : 0 < t)
    (hc : ∫⁻ y, ENNReal.ofReal (h y) ∂μ ≤ ENNReal.ofReal c) :
    μ {y | t < h y} ≤ ENNReal.ofReal (c / t) := by
  have hf : Measurable fun y => ENNReal.ofReal (h y) := ENNReal.measurable_ofReal.comp hh
  have hsub : {y | t < h y} ⊆ {y | ENNReal.ofReal t ≤ ENNReal.ofReal (h y)} := by
    intro y hy
    rw [Set.mem_ofPred_eq] at hy ⊢
    exact ENNReal.ofReal_le_ofReal (le_of_lt hy)
  calc μ {y | t < h y}
      ≤ μ {y | ENNReal.ofReal t ≤ ENNReal.ofReal (h y)} := measure_mono hsub
    _ ≤ (∫⁻ y, ENNReal.ofReal (h y) ∂μ) / ENNReal.ofReal t :=
        meas_ge_le_lintegral_div hf.aemeasurable (ENNReal.ofReal_pos.2 ht).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c / ENNReal.ofReal t := ENNReal.div_le_div_right hc _
    _ = ENNReal.ofReal (c / t) := (ENNReal.ofReal_div_of_pos ht).symm

/-- Three Markov bounds on one law: if the integrals of `ofReal ∘ g`, `ofReal ∘ (F - Flow)` and
`ofReal ∘ ‖·‖` are at most the stated bounds, the set where one of `g`, `F - Flow`, `‖·‖` exceeds
its threshold has measure at most `3/16`. -/
theorem measure_markov_three_le {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) {F : E → ℝ} {g : E → ℝ} (hF : Continuous F) (hg : Continuous g)
    {Flow η Δ gLo vT dMean dT : ℝ} (hη : 0 < η) (hΔ : 0 < Δ) (hgLo : 14 ≤ gLo) (hvT : 1 / 2 < vT)
    (hmarkov : dMean / (vT - 1 / 2) ≤ 1 / 16) (hdMean : 103 / 100 ≤ dMean) (hdT : 96 ≤ dT)
    (h1 : ∫⁻ y, ENNReal.ofReal (g y) ∂μ ≤ ENNReal.ofReal (7 / 8 * η))
    (h2 : ∫⁻ y, ENNReal.ofReal (F y - Flow) ∂μ ≤ ENNReal.ofReal (103 / 100 * Δ))
    (h3 : ∫⁻ y, ENNReal.ofReal ‖y‖ ∂μ ≤ ENNReal.ofReal (6 * Δ / η)) :
    μ {y | gLo * η < g y ∨ (vT - 1 / 2) * Δ < F y - Flow ∨ dT * Δ / η < ‖y‖} ≤ ENNReal.ofReal (3 / 16) := by
  have hgLo0 : 0 < gLo := by linarith
  have hvT0 : 0 < vT - 1 / 2 := by linarith
  have hdT0 : 0 < dT := by linarith
  have hη0 : η ≠ 0 := hη.ne'
  have hΔ0 : Δ ≠ 0 := hΔ.ne'
  have hdT0' : dT ≠ 0 := hdT0.ne'
  have hgη : 0 < gLo * η := mul_pos hgLo0 hη
  have hvTΔ : 0 < (vT - 1 / 2) * Δ := mul_pos hvT0 hΔ
  have hdTΔη : 0 < dT * Δ / η := div_pos (mul_pos hdT0 hΔ) hη
  have hF' : Measurable fun y => F y - Flow := (hF.sub continuous_const).measurable
  have hn : Measurable fun y : E => ‖y‖ := continuous_norm.measurable
  have hA1 := measure_lt_le_ofReal_div μ hg.measurable hgη h1
  have hA2 := measure_lt_le_ofReal_div μ hF' hvTΔ h2
  have hA3 := measure_lt_le_ofReal_div μ hn hdTΔη h3
  have b1 : ENNReal.ofReal (7 / 8 * η / (gLo * η)) ≤ ENNReal.ofReal (1 / 16) := by
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hgη]
    nlinarith [mul_le_mul_of_nonneg_right hgLo hη.le]
  have b2 : ENNReal.ofReal (103 / 100 * Δ / ((vT - 1 / 2) * Δ)) ≤ ENNReal.ofReal (1 / 16) := by
    apply ENNReal.ofReal_le_ofReal
    rw [mul_div_mul_right _ _ hΔ0]
    exact (div_le_div_of_nonneg_right hdMean hvT0.le).trans hmarkov
  have b3 : ENNReal.ofReal (6 * Δ / η / (dT * Δ / η)) ≤ ENNReal.ofReal (1 / 16) := by
    apply ENNReal.ofReal_le_ofReal
    rw [div_div_div_cancel_right₀ hη0, mul_div_mul_right _ _ hΔ0, div_le_iff₀ hdT0]
    linarith
  have hsub : {y | gLo * η < g y ∨ (vT - 1 / 2) * Δ < F y - Flow ∨ dT * Δ / η < ‖y‖} ⊆
      {y | gLo * η < g y} ∪ ({y | (vT - 1 / 2) * Δ < F y - Flow} ∪ {y | dT * Δ / η < ‖y‖}) := by
    intro y hy
    rcases hy with h | h | h
    · exact Set.mem_union_left _ h
    · exact Set.mem_union_right _ (Set.mem_union_left _ h)
    · exact Set.mem_union_right _ (Set.mem_union_right _ h)
  have hsum : ENNReal.ofReal (1 / 16) + ENNReal.ofReal (1 / 16) + ENNReal.ofReal (1 / 16)
      = ENNReal.ofReal (3 / 16) := by
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num : (0 : ℝ) ≤ 1 / 16),
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 16 + 1 / 16)
        (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    norm_num
  calc μ {y | gLo * η < g y ∨ (vT - 1 / 2) * Δ < F y - Flow ∨ dT * Δ / η < ‖y‖}
      ≤ μ ({y | gLo * η < g y} ∪ ({y | (vT - 1 / 2) * Δ < F y - Flow} ∪ {y | dT * Δ / η < ‖y‖})) :=
        measure_mono hsub
    _ ≤ μ {y | gLo * η < g y} + (μ {y | (vT - 1 / 2) * Δ < F y - Flow} + μ {y | dT * Δ / η < ‖y‖}) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ ENNReal.ofReal (1 / 16) + (ENNReal.ofReal (1 / 16) + ENNReal.ofReal (1 / 16)) :=
        add_le_add (hA1.trans b1) (add_le_add (hA2.trans b2) (hA3.trans b3))
    _ = ENNReal.ofReal (3 / 16) := by rw [← add_assoc, hsum]

end BcoDim.Lib
