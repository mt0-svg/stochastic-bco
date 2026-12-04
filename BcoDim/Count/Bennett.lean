/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Mart
public import LMLExplore.Analysis.SpecialFunctions.Exp

/-!
# Bennett's one-step bound and Chernoff's level

The two closed statements of `BcoDim.Count.Spec.Mart`: `BennettStepSpec`, the exponential moment of one step
bounded above by `b`, and `ChernoffLevelSpec`, Chernoff's bound at Bernstein's level.

The one-step bound is the pointwise inequality `exp(tX) ≤ 1 + tX + ψ_b(t) X²` for `X ≤ b`, integrated under a
probability measure, with `ψ_b(t) = (exp(tb) - 1 - tb)/b²` nonnegative. Chernoff's bound takes the exponential
moment at the parameter `t` given by the closed-form inversion of the sub-gamma bound.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace BcoDim.Count

/-- `ψ_b(t)` is nonnegative for every `b` and `t`, since `exp(tb) ≥ 1 + tb`. -/
private lemma bennett_psi_nonneg (b t : ℝ) : 0 ≤ bennettPsi b t := by
  unfold bennettPsi
  apply div_nonneg
  · linarith [Real.add_one_le_exp (t * b)]
  · positivity

/-- Bennett's one-step bound: the exponential moment of a step bounded by `b`, with mean at most `c` and second
moment at most `v`, is at most `exp(tc + ψ_b(t) v)`. -/
theorem lintegral_exp_mul_le_of_le : BennettStepSpec := by
  intro α _ μ _ X b c v t hb ht hX hX2 hXb hc hv
  have hψ : 0 ≤ bennettPsi b t := bennett_psi_nonneg b t
  have hpw : ∀ᵐ x ∂μ, Real.exp (t * X x) ≤ 1 + t * X x + bennettPsi b t * X x ^ 2 := by
    filter_upwards [hXb] with x hx
    exact Real.exp_mul_le_one_add_mul_add_mul_sq hb ht hx
  have hA : Integrable (fun x => 1 + t * X x) μ := (integrable_const 1).add (hX.const_mul t)
  have hB : Integrable (fun x => bennettPsi b t * X x ^ 2) μ := hX2.const_mul _
  have hg : Integrable (fun x => 1 + t * X x + bennettPsi b t * X x ^ 2) μ := hA.add hB
  have hpos : 0 ≤ᵐ[μ] (fun x => 1 + t * X x + bennettPsi b t * X x ^ 2) := by
    filter_upwards [hpw] with x hx
    exact le_trans (Real.exp_pos _).le hx
  have hlin : ∫⁻ x, ENNReal.ofReal (Real.exp (t * X x)) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (1 + t * X x + bennettPsi b t * X x ^ 2) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hpw] with x hx
    exact ENNReal.ofReal_le_ofReal hx
  have hint : ∫ x, (1 + t * X x + bennettPsi b t * X x ^ 2) ∂μ =
      1 + t * ∫ x, X x ∂μ + bennettPsi b t * ∫ x, X x ^ 2 ∂μ := by
    rw [integral_add hA hB, integral_add (integrable_const 1) (hX.const_mul t), integral_const,
      integral_const_mul, integral_const_mul]
    simp
  have hnn : ∫⁻ x, ENNReal.ofReal (1 + t * X x + bennettPsi b t * X x ^ 2) ∂μ =
      ENNReal.ofReal (∫ x, (1 + t * X x + bennettPsi b t * X x ^ 2) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hg hpos).symm
  have hmain : ∫ x, (1 + t * X x + bennettPsi b t * X x ^ 2) ∂μ ≤
      1 + t * c + bennettPsi b t * v := by
    rw [hint]
    have h1 : t * ∫ x, X x ∂μ ≤ t * c := mul_le_mul_of_nonneg_left hc ht
    have h2 : bennettPsi b t * ∫ x, X x ^ 2 ∂μ ≤ bennettPsi b t * v :=
      mul_le_mul_of_nonneg_left hv hψ
    linarith
  have hexp : 1 + t * c + bennettPsi b t * v ≤ Real.exp (t * c + bennettPsi b t * v) := by
    linarith [Real.add_one_le_exp (t * c + bennettPsi b t * v)]
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (t * X x)) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (1 + t * X x + bennettPsi b t * X x ^ 2) ∂μ := hlin
    _ = ENNReal.ofReal (∫ x, (1 + t * X x + bennettPsi b t * X x ^ 2) ∂μ) := hnn
    _ ≤ ENNReal.ofReal (1 + t * c + bennettPsi b t * v) := ENNReal.ofReal_le_ofReal hmain
    _ ≤ ENNReal.ofReal (Real.exp (t * c + bennettPsi b t * v)) := ENNReal.ofReal_le_ofReal hexp

/-- Chernoff's bound at Bernstein's level: if the exponential moment of `S` is at most
`exp(tC + ψ_b(t) V)` for every `t ≥ 0`, then `S ≥ C + (2Vλ)^{1/2} + bλ/3` has measure at most `exp(-λ)`. -/
theorem measure_le_exp_neg_of_lintegral_exp : ChernoffLevelSpec := by
  intro α _ μ S b C V L hb hV hL hS hcgf
  obtain ⟨t, ht, hLt⟩ := Real.exists_pos_le_mul_sqrt_add_sub_mul_exp_sub_one_sub hb hV hL
  set a : ℝ := √(2 * V * L) + b * L / 3 with ha
  have hf : Measurable (fun x => ENNReal.ofReal (Real.exp (t * S x))) := by fun_prop
  have hεpos : ENNReal.ofReal (Real.exp (t * (C + a))) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hεtop : ENNReal.ofReal (Real.exp (t * (C + a))) ≠ ∞ := ENNReal.ofReal_ne_top
  have hsub : {x | C + a ≤ S x} ⊆
      {x | ENNReal.ofReal (Real.exp (t * (C + a))) ≤ ENNReal.ofReal (Real.exp (t * S x))} := by
    intro x hx
    have hx' : C + a ≤ S x := hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx' ht.le))
  have hmarkov : ENNReal.ofReal (Real.exp (t * (C + a))) * μ {x | C + a ≤ S x} ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * S x)) ∂μ :=
    le_trans (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le)
      (mul_meas_ge_le_lintegral₀ hf.aemeasurable _)
  have hbound := hcgf t ht.le
  have hexp : Real.exp (t * C + bennettPsi b t * V) ≤ Real.exp (t * (C + a)) * Real.exp (-L) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    unfold bennettPsi
    linarith [hLt]
  have hkey : ENNReal.ofReal (Real.exp (t * (C + a))) * μ {x | C + a ≤ S x} ≤
      ENNReal.ofReal (Real.exp (t * (C + a))) * ENNReal.ofReal (Real.exp (-L)) := by
    calc ENNReal.ofReal (Real.exp (t * (C + a))) * μ {x | C + a ≤ S x}
        ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (t * S x)) ∂μ := hmarkov
      _ ≤ ENNReal.ofReal (Real.exp (t * C + bennettPsi b t * V)) := hbound
      _ ≤ ENNReal.ofReal (Real.exp (t * (C + a)) * Real.exp (-L)) := ENNReal.ofReal_le_ofReal hexp
      _ = ENNReal.ofReal (Real.exp (t * (C + a))) * ENNReal.ofReal (Real.exp (-L)) :=
          ENNReal.ofReal_mul (Real.exp_pos _).le
  exact (ENNReal.mul_le_mul_iff_right hεpos hεtop).1 hkey

end BcoDim.Count
