/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.Spec.Moments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The solve's moments in the count

`driftMom` proves `DriftMomSpec` and `failMom` proves `FailMomSpec` (BcoDim/PRun/Spec/Moments.lean). Both bound the
function by an integrable majorant, polynomial of degree two in the error `ε = v - v₀`, and integrate it: the mean of
`⟪ε, c⟫` is `⟪c, 𝔼 v - v₀⟫`, at most `‖c‖ β`, and the mean of `‖ε‖²` is at most `β`.

* For the drift, `1{‖v‖ ≤ C_v} (D + ⟪ε, c⟫ + q ‖ε‖²) ≤ D + ⟪ε, c⟫ + (‖c‖/δ + q) ‖ε‖²`: off the event
  `‖ε‖ > δ`, so `-⟪ε, c⟫ ≤ ‖c‖ ‖ε‖ ≤ ‖c‖ ‖ε‖²/δ`.
* For the failure potential, Chebyshev on `{‖ε‖ > δ}`, `(max(y + d, 0))² ≤ (max(y, 0) + d)²` and the expansion of
  `𝔼 (max(Y, 0) + L - m)²` with `|𝔼 L| ≤ m`, `𝔼 L² ≤ ‖c‖² β`; Markov on the square.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.PRun

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma mom_int_sub (h : MemLp id 2 μ) (v0 : E) : Integrable (fun v : E => v - v0) μ :=
  (h.integrable one_le_two).sub (integrable_const v0)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma mom_int_sq (h : MemLp id 2 μ) (v0 : E) : Integrable (fun v : E => ‖v - v0‖ ^ 2) μ := by
  have h2 : MemLp (fun v : E => v - v0) 2 μ := h.sub (memLp_const v0)
  exact (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma mom_int_inner (h : MemLp id 2 μ) (v0 c : E) : Integrable (fun v : E => ⟪v - v0, c⟫) μ :=
  (mom_int_sub h v0).inner_const c

omit [BorelSpace E] in
lemma mom_integral_inner (h : MemLp id 2 μ) (v0 c : E) :
    ∫ v, ⟪v - v0, c⟫ ∂μ = ⟪∫ v, v ∂μ - v0, c⟫ := by
  have e1 : (fun v : E => ⟪v - v0, c⟫) = fun v => ⟪c, v - v0⟫ := by
    funext v; exact real_inner_comm _ _
  have hid : Integrable (fun v : E => v) μ := h.integrable one_le_two
  rw [e1, integral_inner (mom_int_sub h v0) c, integral_sub hid (integrable_const v0),
    integral_const, probReal_univ, one_smul, real_inner_comm]

omit [BorelSpace E] in
lemma mom_abs_integral_inner_le (h : MemLp id 2 μ) {v0 : E} (c : E) {β : ℝ} (hb : ‖∫ v, v ∂μ - v0‖ ≤ β) :
    |∫ v, ⟪v - v0, c⟫ ∂μ| ≤ ‖c‖ * β := by
  rw [mom_integral_inner h v0 c]
  calc |⟪∫ v, v ∂μ - v0, c⟫| ≤ ‖∫ v, v ∂μ - v0‖ * ‖c‖ := abs_real_inner_le_norm _ _
    _ ≤ β * ‖c‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = ‖c‖ * β := mul_comm _ _

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma mom_int_inner_sq (h : MemLp id 2 μ) (v0 c : E) : Integrable (fun v : E => ⟪v - v0, c⟫ ^ 2) μ := by
  refine ((mom_int_sq h v0).const_mul (‖c‖ ^ 2)).mono ?_ (Filter.Eventually.of_forall fun v => ?_)
  · exact ((mom_int_inner h v0 c).aestronglyMeasurable.pow 2)
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have h1 := abs_real_inner_le_norm (v - v0) c
    calc ⟪v - v0, c⟫ ^ 2 = |⟪v - v0, c⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖v - v0‖ * ‖c‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = ‖c‖ ^ 2 * ‖v - v0‖ ^ 2 := by ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure μ] in
/-- The mean of the lower integral of a nonnegative function under an integrable majorant. -/
lemma lintegral_ofReal_le_of_le {F G : E → ℝ} (hF : ∀ v, 0 ≤ F v) (hFG : ∀ v, F v ≤ G v) (hG : Integrable G μ) :
    ∫⁻ v, ENNReal.ofReal (F v) ∂μ ≤ ENNReal.ofReal (∫ v, G v ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hG (Filter.Eventually.of_forall fun v => (hF v).trans (hFG v))]
  exact lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hFG v)

end

/-- The solve's part of Lemma "Drift". -/
theorem driftMom : DriftMomSpec := by
  intro E _ _ _ _ _ μ _ v0 c β δ Cv Ψ D q F hL2 hmean hsq hδ hCv hD hq hF0 hF
  set G : E → ℝ := fun v => Ψ + D + ⟪v - v0, c⟫ + (‖c‖ / δ + q) * ‖v - v0‖ ^ 2 with hG
  have hFG : ∀ v, F v ≤ G v := by
    intro v
    refine (hF v).trans ?_
    have hc0 : 0 ≤ ‖c‖ / δ * ‖v - v0‖ ^ 2 := mul_nonneg (div_nonneg (norm_nonneg _) hδ.le) (sq_nonneg _)
    have hq0 : 0 ≤ q * ‖v - v0‖ ^ 2 := mul_nonneg hq (sq_nonneg _)
    split_ifs with hv
    · simp only [hG]; nlinarith
    · simp only [hG]
      have hlt : δ < ‖v - v0‖ := by
        have h1 : ‖v‖ ≤ ‖v - v0‖ + ‖v0‖ := by
          calc ‖v‖ = ‖(v - v0) + v0‖ := by rw [sub_add_cancel]
            _ ≤ ‖v - v0‖ + ‖v0‖ := norm_add_le _ _
        linarith [not_le.1 hv]
      have h2 : -⟪v - v0, c⟫ ≤ ‖c‖ / δ * ‖v - v0‖ ^ 2 := by
        have h3 : -⟪v - v0, c⟫ ≤ ‖v - v0‖ * ‖c‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        have h4 : ‖v - v0‖ * ‖c‖ ≤ ‖c‖ / δ * ‖v - v0‖ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          have := mul_le_mul_of_nonneg_left hlt.le (mul_nonneg (norm_nonneg (v - v0)) (norm_nonneg c))
          nlinarith [norm_nonneg c, norm_nonneg (v - v0)]
        linarith
      nlinarith
  have hGi : Integrable G μ :=
    (((integrable_const (Ψ + D)).add (mom_int_inner hL2 v0 c)).add ((mom_int_sq hL2 v0).const_mul _))
  refine (lintegral_ofReal_le_of_le hF0 hFG hGi).trans (ENNReal.ofReal_le_ofReal ?_)
  have hval : ∫ v, G v ∂μ = Ψ + D + ∫ v, ⟪v - v0, c⟫ ∂μ + (‖c‖ / δ + q) * ∫ v, ‖v - v0‖ ^ 2 ∂μ := by
    have i1 : Integrable (fun v : E => Ψ + D + ⟪v - v0, c⟫) μ := (integrable_const _).add (mom_int_inner hL2 v0 c)
    have i2 : Integrable (fun v : E => (‖c‖ / δ + q) * ‖v - v0‖ ^ 2) μ := (mom_int_sq hL2 v0).const_mul _
    simp only [hG]
    rw [integral_add i1 i2, integral_add (integrable_const _) (mom_int_inner hL2 v0 c), integral_const,
      probReal_univ, one_smul, integral_const_mul]
  rw [hval]
  have h1 := (le_abs_self _).trans (mom_abs_integral_inner_le hL2 c hmean)
  have h2 : (‖c‖ / δ + q) * ∫ v, ‖v - v0‖ ^ 2 ∂μ ≤ (‖c‖ / δ + q) * β :=
    mul_le_mul_of_nonneg_left hsq (add_nonneg (div_nonneg (norm_nonneg _) hδ.le) hq)
  have h3 : ‖c‖ * β * (1 + 1 / δ) + q * β = ‖c‖ * β + (‖c‖ / δ + q) * β := by
    field_simp
    ring
  linarith

/-- `(max(y + d, 0))² ≤ (max(y, 0) + d)²`. -/
lemma max_add_sq_le (y d : ℝ) : max (y + d) 0 ^ 2 ≤ (max y 0 + d) ^ 2 := by
  rcases le_total (y + d) 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg (max y 0 + d)]
  · rw [max_eq_left h]
    rcases le_total y 0 with hy | hy
    · rw [max_eq_right hy, zero_add]
      nlinarith
    · rw [max_eq_left hy]

/-- The solve's part of the failure potential. -/
theorem failMom : FailMomSpec := by
  intro E _ _ _ _ _ μ _ v0 c β δ Y m w q a a' R F hL2 hmean hsq hδ ha ha' hm hw hq hF
  set Yp := max Y 0 with hYp
  set L : E → ℝ := fun v => ⟪v - v0, c⟫ with hL
  have hLi : Integrable L μ := mom_int_inner hL2 v0 c
  have hL2i : Integrable (fun v => L v ^ 2) μ := mom_int_inner_sq hL2 v0 c
  have hSi : Integrable (fun v : E => ‖v - v0‖ ^ 2) μ := mom_int_sq hL2 v0
  have hmL : |∫ v, L v ∂μ| ≤ ‖c‖ * β := mom_abs_integral_inner_le hL2 c hmean
  have hβ : 0 ≤ β := (norm_nonneg _).trans hmean
  have hm0 : 0 ≤ m := (mul_nonneg (norm_nonneg c) hβ).trans hm
  -- the three summands
  set I1 : E → ℝ≥0∞ := fun v => if δ < ‖v - v0‖ then 1 else 0 with hI1
  set I2 : E → ℝ≥0∞ := fun v => ENNReal.ofReal ((Yp + L v - m) ^ 2 / a ^ 2) with hI2
  set I3 : E → ℝ≥0∞ := fun v => ENNReal.ofReal (q * ‖v - v0‖ ^ 2 / a') with hI3
  have hFle : ∀ v, F v ≤ R + I1 v + I2 v + I3 v := by
    intro v
    refine (hF v).trans (add_le_add (add_le_add le_rfl ?_) (le_of_eq ?_))
    · simp only [hI2]
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (sq_nonneg a))
      have := max_add_sq_le Y (⟪v - v0, c⟫ - m)
      simpa [hYp, hL, add_sub_assoc] using this
    · rfl
  have hm1 : Measurable I1 := by
    simp only [hI1]
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_id.sub_const v0).norm)
      measurable_const measurable_const
  have hLc : Continuous L := (continuous_id.sub continuous_const).inner continuous_const
  have hm2 : Measurable I2 :=
    ENNReal.measurable_ofReal.comp ((((continuous_const.add hLc).sub continuous_const).pow 2).div_const _).measurable
  have hm3 : Measurable I3 := by
    simp only [hI3]
    exact ENNReal.measurable_ofReal.comp ((((measurable_id.sub_const v0).norm.pow_const 2).const_mul q).div_const _)
  -- Chebyshev
  have hC : ∫⁻ v, I1 v ∂μ ≤ ENNReal.ofReal (β / δ ^ 2) := by
    have hset : MeasurableSet {v : E | δ < ‖v - v0‖} :=
      measurableSet_lt measurable_const (measurable_id.sub_const v0).norm
    have he : I1 = {v : E | δ < ‖v - v0‖}.indicator 1 := by
      funext v; simp only [hI1, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    rw [he, lintegral_indicator_one hset]
    have hsub : {v : E | δ < ‖v - v0‖} ⊆ {v | δ ^ 2 ≤ ‖v - v0‖ ^ 2} := by
      intro v hv
      exact pow_le_pow_left₀ hδ.le (le_of_lt hv) 2
    refine (measure_mono hsub).trans ?_
    have hmk := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun v => sq_nonneg ‖v - v0‖)
      hSi (δ ^ 2)
    have hδ2 : 0 < δ ^ 2 := by positivity
    have hr : μ.real {v | δ ^ 2 ≤ ‖v - v0‖ ^ 2} ≤ β / δ ^ 2 := by
      rw [le_div_iff₀ hδ2]; linarith
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hr
  -- Kolmogorov's step
  have hK : ∫⁻ v, I2 v ∂μ ≤ ENNReal.ofReal ((Yp ^ 2 + w) / a ^ 2) := by
    have hsqi : Integrable (fun v => (Yp + L v - m) ^ 2 / a ^ 2) μ := by
      have e : (fun v => (Yp + L v - m) ^ 2 / a ^ 2) =
          fun v => ((Yp - m) ^ 2 + 2 * (Yp - m) * L v + L v ^ 2) / a ^ 2 := by
        funext v; ring
      rw [e]
      exact (((integrable_const _).add (hLi.const_mul _)).add hL2i).div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hsqi
      (Filter.Eventually.of_forall fun v => div_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg a)
    have e : ∫ v, (Yp + L v - m) ^ 2 ∂μ = (Yp - m) ^ 2 + 2 * (Yp - m) * ∫ v, L v ∂μ + ∫ v, L v ^ 2 ∂μ := by
      have e1 : (fun v => (Yp + L v - m) ^ 2) = fun v => ((Yp - m) ^ 2 + 2 * (Yp - m) * L v) + L v ^ 2 := by
        funext v; ring
      have i1 : Integrable (fun v => (Yp - m) ^ 2 + 2 * (Yp - m) * L v) μ :=
        (integrable_const _).add (hLi.const_mul _)
      have i2 : Integrable (fun v => 2 * (Yp - m) * L v) μ := hLi.const_mul _
      rw [e1, integral_add i1 hL2i, integral_add (integrable_const _) i2, integral_const, probReal_univ,
        one_smul, integral_const_mul]
    rw [e]
    have hL2le : ∫ v, L v ^ 2 ∂μ ≤ ‖c‖ ^ 2 * β := by
      calc ∫ v, L v ^ 2 ∂μ ≤ ∫ v, ‖c‖ ^ 2 * ‖v - v0‖ ^ 2 ∂μ := by
            refine integral_mono hL2i (hSi.const_mul _) fun v => ?_
            have h1 := abs_real_inner_le_norm (v - v0) c
            calc L v ^ 2 = |⟪v - v0, c⟫| ^ 2 := (sq_abs _).symm
              _ ≤ (‖v - v0‖ * ‖c‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
              _ = ‖c‖ ^ 2 * ‖v - v0‖ ^ 2 := by ring
        _ = ‖c‖ ^ 2 * ∫ v, ‖v - v0‖ ^ 2 ∂μ := integral_const_mul _ _
        _ ≤ ‖c‖ ^ 2 * β := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    have hY0 : 0 ≤ Yp := le_max_right _ _
    have hab := abs_le.1 hmL
    nlinarith [mul_le_mul_of_nonneg_left (hab.2.trans hm) hY0, mul_le_mul_of_nonneg_left
      (neg_le.1 (hab.1)) hm0]
  -- Markov
  have hM : ∫⁻ v, I3 v ∂μ ≤ ENNReal.ofReal (q * β / a') := by
    have hi : Integrable (fun v : E => q * ‖v - v0‖ ^ 2 / a') μ := (hSi.const_mul q).div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun v => div_nonneg (mul_nonneg hq (sq_nonneg _)) ha'.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_div, integral_const_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hq) ha'.le
  calc ∫⁻ v, F v ∂μ ≤ ∫⁻ v, (R + I1 v + I2 v + I3 v) ∂μ := lintegral_mono hFle
    _ = R + ∫⁻ v, I1 v ∂μ + ∫⁻ v, I2 v ∂μ + ∫⁻ v, I3 v ∂μ := by
      rw [lintegral_add_right _ hm3, lintegral_add_right _ hm2, lintegral_add_right _ hm1, lintegral_const,
        measure_univ, mul_one]
    _ ≤ R + ENNReal.ofReal (β / δ ^ 2) + ENNReal.ofReal ((Yp ^ 2 + w) / a ^ 2) + ENNReal.ofReal (q * β / a') := by
      gcongr

end BcoDim.PRun
