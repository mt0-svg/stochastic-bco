/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Moments.SpecSplit
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Lemma

/-!
# The mean of a bounded function small off a rare event

If `0 ≤ f ≤ B` and `f ≤ A` off a measurable set `S`, with `0 ≤ A`, then `f ≤ A + B 1_S` pointwise, so the mean of `f`
is at most `A + B Pr (S)`. The bound `f ≤ B` gives integrability of `f` (it is measurable and bounded).

Junk values: none, since `f` is measurable and bounded; `0 ≤ A` is used on `S`, where `f ≤ B ≤ A + B`.
-/

public section

open MeasureTheory

namespace BcoDim.Lib

private lemma integrable_of_bounded_nonneg_split (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (B : ℝ) (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (hfB : ∀ ω, f ω ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (hf0 ω)]
    exact hfB ω)

/-- The mean of a bounded nonnegative function that is small off a rare event. -/
theorem integral_le_add_mul_measureReal : IntegralLeSplitSpec := by
  intro Ω _ μ _ f S A B hf hS hA hf0 hfB hfS
  have hint : Integrable f μ := integrable_of_bounded_nonneg_split Ω μ f B hf hf0 hfB
  have hind : Integrable (S.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hS
  have hg : Integrable (fun ω => A + B * S.indicator (1 : Ω → ℝ) ω) μ :=
    (integrable_const A).add (hind.const_mul B)
  have hle : ∀ ω, f ω ≤ A + B * S.indicator (1 : Ω → ℝ) ω := by
    intro ω
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
      linarith [hfB ω]
    · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
      exact hfS ω h
  calc ∫ ω, f ω ∂μ ≤ ∫ ω, (A + B * S.indicator (1 : Ω → ℝ) ω) ∂μ := integral_mono hint hg hle
    _ = A + B * μ.real S := by
      rw [integral_add (integrable_const A) (hind.const_mul B), integral_const, integral_const_mul,
        integral_indicator_one hS, smul_eq_mul, probReal_univ, one_mul]

end BcoDim.Lib
