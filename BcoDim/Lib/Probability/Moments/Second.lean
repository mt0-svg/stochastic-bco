/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Moments.SpecSecond
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Lemma

/-!
# Second moments of a square integrable random vector

For `f ∈ L²` with values in a real inner product space and a probability measure `μ`, with `m = E f`, the
expansion `‖f - Y‖² = ‖f - m‖² + 2 ⟪m - Y, f - m⟫ + ‖m - Y‖²` integrates to
`E ‖f - Y‖² = E ‖f - m‖² + ‖m - Y‖²`, the cross term having mean zero. This gives Jensen's inequality for the square
of the norm (at `Y = 0`), the mean within the root mean square distance of any point, and the second moment about the
mean at most the second moment about any point.

Junk values: `MemLp f 2 μ` makes every integral a true one.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The second moment about any point is the second moment about the mean plus the squared distance of the mean to
that point. -/
private lemma integral_norm_sq_sub_eq_add {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (f : Ω → E) (Y : E)
    (hf : MemLp f 2 μ) :
    ∫ ω, ‖f ω - Y‖ ^ 2 ∂μ = ∫ ω, ‖f ω - ∫ ω', f ω' ∂μ‖ ^ 2 ∂μ + ‖(∫ ω, f ω ∂μ) - Y‖ ^ 2 := by
  have hfi : Integrable f μ := hf.integrable one_le_two
  have hc : Integrable (fun ω => f ω - ∫ ω', f ω' ∂μ) μ := hfi.sub (integrable_const _)
  have hcross : Integrable (fun ω => ⟪(∫ ω', f ω' ∂μ) - Y, f ω - ∫ ω', f ω' ∂μ⟫) μ := hc.const_inner _
  have hsq : Integrable (fun ω => ‖f ω - ∫ ω', f ω' ∂μ‖ ^ 2) μ :=
    (hf.sub (memLp_const (∫ ω', f ω' ∂μ))).integrable_norm_pow two_ne_zero
  have hmean : ∫ ω, (f ω - ∫ ω', f ω' ∂μ) ∂μ = 0 := by
    rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hcross_int : ∫ ω, ⟪(∫ ω', f ω' ∂μ) - Y, f ω - ∫ ω', f ω' ∂μ⟫ ∂μ = 0 := by
    rw [integral_inner hc, hmean, inner_zero_right]
  have hpw : (fun ω => ‖f ω - Y‖ ^ 2) = fun ω =>
      ‖(∫ ω', f ω' ∂μ) - Y‖ ^ 2 + 2 * ⟪(∫ ω', f ω' ∂μ) - Y, f ω - ∫ ω', f ω' ∂μ⟫
        + ‖f ω - ∫ ω', f ω' ∂μ‖ ^ 2 := by
    funext ω
    have e : f ω - Y = ((∫ ω', f ω' ∂μ) - Y) + (f ω - ∫ ω', f ω' ∂μ) := by abel
    rw [e, norm_add_sq_real]
  have hk : Integrable (fun _ : Ω => ‖(∫ ω', f ω' ∂μ) - Y‖ ^ 2) μ := integrable_const _
  have hx : Integrable (fun ω => 2 * ⟪(∫ ω', f ω' ∂μ) - Y, f ω - ∫ ω', f ω' ∂μ⟫) μ := hcross.const_mul 2
  have hkx : Integrable (fun ω => ‖(∫ ω', f ω' ∂μ) - Y‖ ^ 2 + 2 * ⟪(∫ ω', f ω' ∂μ) - Y, f ω - ∫ ω', f ω' ∂μ⟫)
      μ := hk.add hx
  rw [hpw, integral_add hkx hsq, integral_add hk hx, integral_const, integral_const_mul, hcross_int,
    probReal_univ, one_smul]
  ring

/-- Jensen's inequality for the square of the norm. -/
theorem norm_integral_sq_le_integral_norm_sq : NormIntegralSqLeSpec := by
  intro Ω _ μ _ E _ _ _ f hf
  have h := integral_norm_sq_sub_eq_add μ f 0 hf
  simp only [sub_zero] at h
  have hnn : 0 ≤ ∫ ω, ‖f ω - ∫ ω', f ω' ∂μ‖ ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  linarith [sq_nonneg ‖∫ ω, f ω ∂μ‖]

/-- The mean is within the root mean square distance of any point. -/
theorem norm_integral_sub_le_sqrt : NormIntegralSubLeSpec := by
  intro Ω _ μ _ E _ _ _ f Y hf
  have h := integral_norm_sq_sub_eq_add μ f Y hf
  have hnn : 0 ≤ ∫ ω, ‖f ω - ∫ ω', f ω' ∂μ‖ ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hle : ‖(∫ ω, f ω ∂μ) - Y‖ ^ 2 ≤ ∫ ω, ‖f ω - Y‖ ^ 2 ∂μ := by
    rw [h]
    linarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt hle)

/-- The second moment about the mean is at most the second moment about any point. -/
theorem integral_norm_sq_sub_integral_le : IntegralNormSqSubMeanLeSpec := by
  intro Ω _ μ _ E _ _ _ f Y hf
  rw [integral_norm_sq_sub_eq_add μ f Y hf]
  have : 0 ≤ ‖(∫ ω, f ω ∂μ) - Y‖ ^ 2 := sq_nonneg _
  linarith

end BcoDim.Lib
