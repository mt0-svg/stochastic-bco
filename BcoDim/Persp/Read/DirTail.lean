/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Read.Spec
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Gaussian tail along a direction

`dirTail_spec : DirTailSpec`: `⟪W, u⟫` has the law `N(0, |u|²)` under the standard Gaussian, so it is
`|u|²`-subgaussian, hence `1`-subgaussian for `|u| ≤ 1`, and its two-sided Chernoff tail at `(2t)^{1/2}` is at most
`2 e^{-t}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

namespace BcoDim.Persp.ReadAux

/-- The identity is `v`-subgaussian under the centred Gaussian of variance `v`. -/
theorem dirTail_gauss_id (v : ℝ≥0) : HasSubgaussianMGF id v (gaussianReal 0 v) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
  · rw [mgf_id_gaussianReal]
    simp

/-- Subgaussianity is monotone in the constant. -/
theorem dirTail_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {c c' : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (hc : c ≤ c') : HasSubgaussianMGF X c' μ := by
  refine ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.2 ?_)⟩
  have hc' : (c : ℝ) ≤ c' := NNReal.coe_le_coe.2 hc
  have := mul_le_mul_of_nonneg_right hc' (sq_nonneg t)
  linarith

/-- The law of `⟪u, W⟫` under the standard Gaussian is `N(0, |u|²)`, hence `|u|²`-subgaussian. -/
theorem dirTail_law {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (u : E) :
    HasSubgaussianMGF (innerSL ℝ u) (‖u‖₊ ^ 2) (stdGaussian E) := by
  have hmap : (stdGaussian E).map (innerSL ℝ u) = gaussianReal 0 (‖u‖₊ ^ 2) := by
    rw [IsGaussian.map_eq_gaussianReal (innerSL ℝ u), integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      innerSL_apply_norm]
    congr 1
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg _)]
  have hid := dirTail_gauss_id (‖u‖₊ ^ 2)
  rw [← hmap] at hid
  exact (HasSubgaussianMGF.id_map_iff (innerSL ℝ u).continuous.measurable.aemeasurable).1 hid

/-- Two-sided Chernoff tail of a subgaussian variable. -/
theorem dirTail_abs_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ |X ω|} ≤ 2 * Real.exp (-r ^ 2 / (2 * c)) := by
  have h1 := h.measure_ge_le hr
  have h2 := h.neg.measure_ge_le hr
  have hsub : {ω | r ≤ |X ω|} ⊆ {ω | r ≤ X ω} ∪ {ω | r ≤ (-X) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply] at hω ⊢
    rcases abs_choice (X ω) with he | he <;> rw [he] at hω
    · exact Or.inl hω
    · exact Or.inr hω
  calc _ ≤ μ.real ({ω | r ≤ X ω} ∪ {ω | r ≤ (-X) ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | r ≤ X ω} + μ.real {ω | r ≤ (-X) ω} := measureReal_union_le _ _
    _ ≤ _ := by linarith

theorem dirTail_spec : DirTailSpec := by
  intro E _ _ _ _ _ u t hu ht
  have hu1 : ‖u‖₊ ≤ 1 := by exact_mod_cast hu
  have hc : ‖u‖₊ ^ 2 ≤ (1 : ℝ≥0) := pow_le_one₀ (by positivity) hu1
  have hsub : HasSubgaussianMGF (innerSL ℝ u) 1 (stdGaussian E) := dirTail_mono (dirTail_law u) hc
  have hT := dirTail_abs_tail hsub (Real.sqrt_nonneg (2 * t))
  have hexp : -(√(2 * t)) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) = -t := by
    rw [Real.sq_sqrt (by linarith), NNReal.coe_one]
    ring
  rw [hexp] at hT
  have hset : {W : E | √(2 * t) ≤ |⟪W, u⟫|} = {W : E | √(2 * t) ≤ |(innerSL ℝ u) W|} := by
    ext W
    simp only [Set.mem_ofPred_eq, innerSL_apply_apply, real_inner_comm u W]
  rw [hset]
  exact hT

end BcoDim.Persp.ReadAux
