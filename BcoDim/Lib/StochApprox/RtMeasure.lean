/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecRtMeasure
public import BcoDim.Lib.StochApprox.RandomTelescope

/-!
# The law of the randomised telescoping level is a probability measure

The weights `rtLaw L l` are nonnegative and sum to one (the unbiasedness identity of the telescoping estimator at the
constant sequence `1`), so `rtMeasure L = ∑_{l ≤ L} rtLaw L l δ_l` is a probability measure on `ℕ`. Its lower and
Bochner integrals are the weighted sums over `0, ..., L`, by linearity over the finite sum of measures and the
Dirac formulas.

Junk values: none.
-/

public section

open MeasureTheory

namespace BcoDim.Lib

private lemma rtLaw_nonneg_rtMeasure (L l : ℕ) : 0 ≤ rtLaw L l := by
  unfold rtLaw
  split_ifs <;> positivity

private lemma sum_rtLaw_eq_one_rtMeasure (L : ℕ) : ∑ l ∈ Finset.range (L + 1), rtLaw L l = 1 := by
  have h := sum_rtLaw_smul_telescope ℝ L (fun _ => (1 : ℝ))
  simpa using h

private lemma lintegral_rtMeasure (L : ℕ) (F : ℕ → ENNReal) :
    ∫⁻ l, F l ∂(rtMeasure L) = ∑ l ∈ Finset.range (L + 1), ENNReal.ofReal (rtLaw L l) * F l := by
  unfold rtMeasure
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private lemma rtMeasure_univ_eq_one (L : ℕ) : rtMeasure L Set.univ = 1 := by
  have h : ∫⁻ _, (1 : ENNReal) ∂(rtMeasure L) =
      ∑ l ∈ Finset.range (L + 1), ENNReal.ofReal (rtLaw L l) * 1 := lintegral_rtMeasure L (fun _ => 1)
  have hs : ∑ l ∈ Finset.range (L + 1), ENNReal.ofReal (rtLaw L l) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => rtLaw_nonneg_rtMeasure L l),
      sum_rtLaw_eq_one_rtMeasure, ENNReal.ofReal_one]
  rw [lintegral_one] at h
  simp only [mul_one] at h
  rw [hs] at h
  exact h

private lemma integrable_rtPiece (L l : ℕ) (E : Type) [NormedAddCommGroup E] (F : ℕ → E) :
    Integrable F (ENNReal.ofReal (rtLaw L l) • Measure.dirac l) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma integral_rtMeasure (L : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℕ → E) : ∫ l, F l ∂(rtMeasure L) = ∑ l ∈ Finset.range (L + 1), rtLaw L l • F l := by
  unfold rtMeasure
  rw [integral_finsetSum_measure (fun l _ => integrable_rtPiece L l E F)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (rtLaw_nonneg_rtMeasure L l)]

/-- The weights are nonnegative and sum to one, `rtMeasure L` is a probability measure, and integrals against it are
the weighted sums. -/
theorem rtMeasure_isProbability_and_integral : RtMeasureSpec := by
  intro L
  exact ⟨rtLaw_nonneg_rtMeasure L, sum_rtLaw_eq_one_rtMeasure L,
    isProbabilityMeasure_iff.mpr (rtMeasure_univ_eq_one L), fun F => lintegral_rtMeasure L F,
    fun E _ _ _ F => integral_rtMeasure L E F⟩

end BcoDim.Lib
