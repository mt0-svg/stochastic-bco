/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Mart

public section

/-!
# The second moment of the solve's error and the moments of the truncated increments

`SecondMomentSpec`: the error `x - xs` splits as the bias `ς̄` plus the centred part `ς^c`, whose cross term vanishes
because `∫ ς^c = 0`, so `∫ ‖x - xs‖² = ‖ς̄‖² + ∫ ‖ς^c‖²`, which is at most `β² + τ`.

`TruncMomentsSpec`: the truncated increments `truncInner` and `truncSq` of `Spec/Mart.lean` are bounded on
`{‖x - xs‖ ≤ r}`, measurable and square integrable, and their second moments are dominated by those of `‖x - xs‖²`.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace BcoDim.Count

/-- The square of `x - xs` is integrable when `id` is in `L²`. -/
private lemma solveMoments_sq_integrable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (xs : E) (hL : MemLp id 2 ν) :
    Integrable (fun x : E => ‖x - xs‖ ^ 2) ν := by
  have hm : MemLp (fun x : E => x - xs) 2 ν := hL.sub (memLp_const xs)
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

/-- The identity is integrable when `id` is in `L²`. -/
private lemma solveMoments_integrable_id {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (hL : MemLp id 2 ν) :
    Integrable (fun x : E => x) ν :=
  hL.integrable one_le_two

/-- The centred part `x - ∫ y dν` has mean zero. -/
private lemma solveMoments_integral_scent {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (hL : MemLp id 2 ν) :
    ∫ x, Solve.scent ν x ∂ν = 0 := by
  unfold Solve.scent
  rw [integral_sub (solveMoments_integrable_id ν hL) (integrable_const _), integral_const, probReal_univ,
    one_smul, sub_self]

/-- The truncated inner increment is bounded by `γ ‖w‖ r` in absolute value. -/
private lemma solveMoments_truncInner_abs_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ r : ℝ) (w xs x : E) (hγ : 0 ≤ γ) (hr : 0 ≤ r) : |truncInner γ r w xs x| ≤ γ * ‖w‖ * r := by
  unfold truncInner
  split_ifs with h
  · have h1 : |⟪w, x - xs⟫| ≤ ‖w‖ * r :=
      (abs_real_inner_le_norm w (x - xs)).trans (mul_le_mul_of_nonneg_left h (norm_nonneg w))
    calc |γ * ⟪w, x - xs⟫| = γ * |⟪w, x - xs⟫| := by rw [abs_mul, abs_of_nonneg hγ]
      _ ≤ γ * (‖w‖ * r) := mul_le_mul_of_nonneg_left h1 hγ
      _ = γ * ‖w‖ * r := by ring
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg hγ (norm_nonneg w)) hr

/-- The square of the truncated inner increment is at most `γ² ‖w‖² ‖x - xs‖²`. -/
private lemma solveMoments_truncInner_sq_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ r : ℝ) (w xs x : E) : truncInner γ r w xs x ^ 2 ≤ γ ^ 2 * ‖w‖ ^ 2 * ‖x - xs‖ ^ 2 := by
  unfold truncInner
  split_ifs with h
  · have h1 : |⟪w, x - xs⟫| ≤ ‖w‖ * ‖x - xs‖ := abs_real_inner_le_norm w (x - xs)
    have h2 : ⟪w, x - xs⟫ ^ 2 ≤ (‖w‖ * ‖x - xs‖) ^ 2 := by
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at h3
    calc (γ * ⟪w, x - xs⟫) ^ 2 = γ ^ 2 * ⟪w, x - xs⟫ ^ 2 := by ring
      _ ≤ γ ^ 2 * (‖w‖ * ‖x - xs‖) ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg γ)
      _ = γ ^ 2 * ‖w‖ ^ 2 * ‖x - xs‖ ^ 2 := by ring
  · rw [zero_pow two_ne_zero]
    positivity

/-- The truncated square is nonnegative. -/
private lemma solveMoments_truncSq_nonneg {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ r : ℝ) (xs x : E) (hγ : 0 ≤ γ) : 0 ≤ truncSq γ r xs x := by
  unfold truncSq
  split_ifs
  · exact mul_nonneg hγ (sq_nonneg _)
  · exact le_rfl

/-- The truncated square is at most `γ r²`. -/
private lemma solveMoments_truncSq_le_const {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ r : ℝ) (xs x : E) (hγ : 0 ≤ γ) : truncSq γ r xs x ≤ γ * r ^ 2 := by
  unfold truncSq
  split_ifs with h
  · have h2 : ‖x - xs‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    exact mul_le_mul_of_nonneg_left h2 hγ
  · exact mul_nonneg hγ (sq_nonneg r)

/-- The truncated square is at most `γ ‖x - xs‖²`. -/
private lemma solveMoments_truncSq_le_norm_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ r : ℝ) (xs x : E) (hγ : 0 ≤ γ) : truncSq γ r xs x ≤ γ * ‖x - xs‖ ^ 2 := by
  unfold truncSq
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hγ (sq_nonneg _)

/-- The square of the truncated square is at most `γ² r² ‖x - xs‖²`. -/
private lemma solveMoments_truncSq_sq_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ r : ℝ) (xs x : E) : truncSq γ r xs x ^ 2 ≤ γ ^ 2 * r ^ 2 * ‖x - xs‖ ^ 2 := by
  unfold truncSq
  split_ifs with h
  · have h2 : ‖x - xs‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    calc (γ * ‖x - xs‖ ^ 2) ^ 2 = γ ^ 2 * ‖x - xs‖ ^ 2 * ‖x - xs‖ ^ 2 := by ring
      _ ≤ γ ^ 2 * ‖x - xs‖ ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = γ ^ 2 * r ^ 2 * ‖x - xs‖ ^ 2 := by ring
  · rw [zero_pow two_ne_zero]
    positivity

/-- The truncated inner increment is measurable. -/
private lemma solveMoments_measurable_truncInner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (γ r : ℝ) (w xs : E) :
    Measurable fun x : E => truncInner γ r w xs x := by
  have hs : MeasurableSet {x : E | ‖x - xs‖ ≤ r} := measurableSet_le (by fun_prop) measurable_const
  unfold truncInner
  exact Measurable.ite hs (by fun_prop) measurable_const

/-- The truncated square is measurable. -/
private lemma solveMoments_measurable_truncSq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (γ r : ℝ) (xs : E) : Measurable fun x : E => truncSq γ r xs x := by
  have hs : MeasurableSet {x : E | ‖x - xs‖ ≤ r} := measurableSet_le (by fun_prop) measurable_const
  unfold truncSq
  exact Measurable.ite hs (by fun_prop) measurable_const

/-- The second moment of the solve's error: with the bias `‖ς̄‖ ≤ β` and the variance `∫ ‖ς^c‖² ≤ τ`, `∫ ‖x - xs‖² ≤ β² + τ`. -/
theorem integral_norm_sub_sq_le : SecondMomentSpec := by
  intro E _ _ _ _ _ ν _ xs β τ hL hβ hτ
  have hsc : Integrable (Solve.scent ν) ν := by
    show Integrable (fun x : E => x - ∫ y, y ∂ν) ν
    exact (solveMoments_integrable_id ν hL).sub (integrable_const _)
  have hsq : Integrable (fun x : E => ‖x - xs‖ ^ 2) ν := solveMoments_sq_integrable ν xs hL
  have hscsq : Integrable (fun x : E => ‖Solve.scent ν x‖ ^ 2) ν :=
    solveMoments_sq_integrable ν (∫ y, y ∂ν) hL
  have hsb : Integrable (fun x : E => ⟪Solve.sbar ν xs, Solve.scent ν x⟫) ν :=
    hsc.const_inner (Solve.sbar ν xs)
  have hpt : ∀ x : E, ‖x - xs‖ ^ 2 =
      ‖Solve.sbar ν xs‖ ^ 2 + 2 * ⟪Solve.sbar ν xs, Solve.scent ν x⟫ + ‖Solve.scent ν x‖ ^ 2 := by
    intro x
    have e : x - xs = Solve.sbar ν xs + Solve.scent ν x := by
      unfold Solve.sbar Solve.scent
      abel
    rw [e, norm_add_sq_real]
  have hmean : ∫ x, ⟪Solve.sbar ν xs, Solve.scent ν x⟫ ∂ν = 0 := by
    rw [integral_inner (𝕜 := ℝ) hsc (Solve.sbar ν xs), solveMoments_integral_scent ν hL, inner_zero_right]
  have hfun : (fun x : E => ‖x - xs‖ ^ 2) =
      fun x : E => (‖Solve.sbar ν xs‖ ^ 2 + 2 * ⟪Solve.sbar ν xs, Solve.scent ν x⟫) + ‖Solve.scent ν x‖ ^ 2 :=
    funext hpt
  have hA : Integrable (fun x : E => ‖Solve.sbar ν xs‖ ^ 2 + 2 * ⟪Solve.sbar ν xs, Solve.scent ν x⟫) ν :=
    (integrable_const (‖Solve.sbar ν xs‖ ^ 2)).add (hsb.const_mul 2)
  have hsplit : ∫ x, ‖x - xs‖ ^ 2 ∂ν = ‖Solve.sbar ν xs‖ ^ 2 + ∫ x, ‖Solve.scent ν x‖ ^ 2 ∂ν := by
    rw [hfun, integral_add hA hscsq, integral_add (integrable_const _) (hsb.const_mul 2),
      integral_const, integral_const_mul, hmean, probReal_univ, one_smul]
    ring
  refine ⟨hsq, ?_⟩
  have hb : ‖Solve.sbar ν xs‖ ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβ 2
  rw [hsplit]
  linarith

/-- The ranges, the integrability and the second moments of the truncated increments. -/
theorem truncIncr_moments : TruncMomentsSpec := by
  intro E _ _ _ _ _ ν _ xs w γ r m hγ hr hL hm
  have hsq : Integrable (fun x : E => ‖x - xs‖ ^ 2) ν := solveMoments_sq_integrable ν xs hL
  have hI : Measurable fun x : E => truncInner γ r w xs x := solveMoments_measurable_truncInner γ r w xs
  have hS : Measurable fun x : E => truncSq γ r xs x := solveMoments_measurable_truncSq γ r xs
  have hIint : Integrable (truncInner γ r w xs) ν :=
    Integrable.of_bound hI.aestronglyMeasurable (γ * ‖w‖ * r) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact solveMoments_truncInner_abs_le γ r w xs x hγ hr)
  have hIsq : Integrable (fun x : E => truncInner γ r w xs x ^ 2) ν :=
    Integrable.mono' (hsq.const_mul (γ ^ 2 * ‖w‖ ^ 2)) (hI.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact solveMoments_truncInner_sq_le γ r w xs x)
  have hSint : Integrable (truncSq γ r xs) ν :=
    Integrable.mono' (hsq.const_mul γ) hS.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (solveMoments_truncSq_nonneg γ r xs x hγ)]
        exact solveMoments_truncSq_le_norm_sq γ r xs x hγ)
  have hSqint : Integrable (fun x : E => truncSq γ r xs x ^ 2) ν :=
    Integrable.mono' (hsq.const_mul (γ ^ 2 * r ^ 2)) (hS.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact solveMoments_truncSq_sq_le γ r xs x)
  have h4 : ∫ x, truncInner γ r w xs x ^ 2 ∂ν ≤ γ ^ 2 * ‖w‖ ^ 2 * m :=
    calc ∫ x, truncInner γ r w xs x ^ 2 ∂ν ≤ ∫ x, γ ^ 2 * ‖w‖ ^ 2 * ‖x - xs‖ ^ 2 ∂ν :=
          integral_mono hIsq (hsq.const_mul (γ ^ 2 * ‖w‖ ^ 2)) fun x => solveMoments_truncInner_sq_le γ r w xs x
      _ = γ ^ 2 * ‖w‖ ^ 2 * ∫ x, ‖x - xs‖ ^ 2 ∂ν := integral_const_mul _ _
      _ ≤ γ ^ 2 * ‖w‖ ^ 2 * m := mul_le_mul_of_nonneg_left hm (by positivity)
  have h8 : ∫ x, truncSq γ r xs x ∂ν ≤ γ * m :=
    calc ∫ x, truncSq γ r xs x ∂ν ≤ ∫ x, γ * ‖x - xs‖ ^ 2 ∂ν :=
          integral_mono hSint (hsq.const_mul γ) fun x => solveMoments_truncSq_le_norm_sq γ r xs x hγ
      _ = γ * ∫ x, ‖x - xs‖ ^ 2 ∂ν := integral_const_mul _ _
      _ ≤ γ * m := mul_le_mul_of_nonneg_left hm hγ
  have h9 : ∫ x, truncSq γ r xs x ^ 2 ∂ν ≤ γ ^ 2 * r ^ 2 * m :=
    calc ∫ x, truncSq γ r xs x ^ 2 ∂ν ≤ ∫ x, γ ^ 2 * r ^ 2 * ‖x - xs‖ ^ 2 ∂ν :=
          integral_mono hSqint (hsq.const_mul (γ ^ 2 * r ^ 2)) fun x => solveMoments_truncSq_sq_le γ r xs x
      _ = γ ^ 2 * r ^ 2 * ∫ x, ‖x - xs‖ ^ 2 ∂ν := integral_const_mul _ _
      _ ≤ γ ^ 2 * r ^ 2 * m := mul_le_mul_of_nonneg_left hm (by positivity)
  exact ⟨fun x => (abs_le.mp (solveMoments_truncInner_abs_le γ r w xs x hγ hr)).2, hIint, hIsq, h4,
    fun x => solveMoments_truncSq_le_const γ r xs x hγ, hSint, hSqint, h8, h9⟩

end BcoDim.Count
