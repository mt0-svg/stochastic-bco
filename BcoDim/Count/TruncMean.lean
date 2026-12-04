/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Mart

/-!
# The mean of the truncated inner increment

For a probability law `ν` with bias `‖ς̄‖ ≤ β`, second moment `∫ ‖x - xs‖² ≤ m` and tail
`ν {‖ς^c‖ > ρ₀} ≤ p` with `ρ₀ + β ≤ r`, the mean of `γ ⟪w, x - xs⟫ 1{‖x - xs‖ ≤ r}` is at most
`γ ‖w‖ (β + (m p)^{1/2})` (`TruncMeanSpec`). The truncated increment is the untruncated one minus its
tail part. The untruncated mean is the bias term, bounded by the Cauchy inequality. The tail part is bounded
pointwise by `‖d‖ 1_B ≤ ‖d‖² / (2s) + (s/2) 1_B` for every `s > 0`, optimised at `s = √m / √p`.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Count

/-- The tail integral for one `s > 0`: `∫ ‖x - xs‖ 1{r < ‖x - xs‖} ≤ m / (2s) + (s/2) p`. -/
private lemma truncMean_tail_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (xs : E) (r m p s : ℝ)
    (hs : 0 < s) (hsq : Integrable (fun x : E => ‖x - xs‖ ^ 2) ν) (hm : ∫ x, ‖x - xs‖ ^ 2 ∂ν ≤ m)
    (hA : MeasurableSet {x : E | r < ‖x - xs‖}) (hp : 0 ≤ p)
    (hνA : ν {x : E | r < ‖x - xs‖} ≤ ENNReal.ofReal p) :
    ∫ x, {x : E | r < ‖x - xs‖}.indicator (fun y => ‖y - xs‖) x ∂ν ≤ 1 / (2 * s) * m + s / 2 * p := by
  have hs' : s ≠ 0 := hs.ne'
  have hc : 0 ≤ 1 / (2 * s) := div_nonneg zero_le_one (by linarith)
  have hRi : Integrable (fun x : E => 1 / (2 * s) * ‖x - xs‖ ^ 2 +
      s / 2 * {x : E | r < ‖x - xs‖}.indicator (fun _ => (1 : ℝ)) x) ν :=
    (hsq.const_mul (1 / (2 * s))).add (((integrable_const (1 : ℝ)).indicator hA).const_mul (s / 2))
  have hpt : ∀ x : E, {x : E | r < ‖x - xs‖}.indicator (fun y => ‖y - xs‖) x ≤
      1 / (2 * s) * ‖x - xs‖ ^ 2 +
        s / 2 * {x : E | r < ‖x - xs‖}.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : r < ‖x - xs‖
    · have h1 : {x : E | r < ‖x - xs‖}.indicator (fun y => ‖y - xs‖) x = ‖x - xs‖ := by
        simp [hx]
      have h2 : {x : E | r < ‖x - xs‖}.indicator (fun _ => (1 : ℝ)) x = 1 := by
        simp [hx]
      have key : 1 / (2 * s) * ‖x - xs‖ ^ 2 + s / 2 * 1 - ‖x - xs‖ =
          (‖x - xs‖ - s) ^ 2 / (2 * s) := by
        field_simp
        ring
      have hnn : 0 ≤ (‖x - xs‖ - s) ^ 2 / (2 * s) := div_nonneg (sq_nonneg _) (by linarith)
      rw [h1, h2]
      linarith
    · have h1 : {x : E | r < ‖x - xs‖}.indicator (fun y => ‖y - xs‖) x = 0 := by
        simp [hx]
      have h2 : 0 ≤ {x : E | r < ‖x - xs‖}.indicator (fun _ => (1 : ℝ)) x := by
        simp [hx]
      rw [h1]
      have h3 : 0 ≤ 1 / (2 * s) * ‖x - xs‖ ^ 2 := mul_nonneg hc (sq_nonneg _)
      have h4 : 0 ≤ s / 2 * {x : E | r < ‖x - xs‖}.indicator (fun _ => (1 : ℝ)) x :=
        mul_nonneg (by linarith) h2
      linarith
  have hRint : ∫ x, (1 / (2 * s) * ‖x - xs‖ ^ 2 +
      s / 2 * {x : E | r < ‖x - xs‖}.indicator (fun _ => (1 : ℝ)) x) ∂ν =
      1 / (2 * s) * ∫ x, ‖x - xs‖ ^ 2 ∂ν + s / 2 * ν.real {x : E | r < ‖x - xs‖} := by
    rw [integral_add (hsq.const_mul (1 / (2 * s))) (((integrable_const (1 : ℝ)).indicator hA).const_mul (s / 2)),
      integral_const_mul, integral_const_mul, integral_indicator_const _ hA]
    simp
  have hmono : ∫ x, {x : E | r < ‖x - xs‖}.indicator (fun y => ‖y - xs‖) x ∂ν ≤
      ∫ x, (1 / (2 * s) * ‖x - xs‖ ^ 2 +
        s / 2 * {x : E | r < ‖x - xs‖}.indicator (fun _ => (1 : ℝ)) x) ∂ν :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
      Set.indicator_nonneg (fun y _ => norm_nonneg _) x) hRi (Filter.Eventually.of_forall hpt)
  rw [hRint] at hmono
  have hA' : ν.real {x : E | r < ‖x - xs‖} ≤ p := ENNReal.toReal_le_of_le_ofReal hp hνA
  have h1 := mul_le_mul_of_nonneg_left hm hc
  have h2 := mul_le_mul_of_nonneg_left hA' (by linarith : (0 : ℝ) ≤ s / 2)
  linarith

/-- The tail integral with the second moment `m` and the tail `p`: `∫ ‖x - xs‖ 1{r < ‖x - xs‖} ≤ (m p)^{1/2}`. -/
private lemma truncMean_tail_sqrt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (xs : E) (r m p : ℝ)
    (hsq : Integrable (fun x : E => ‖x - xs‖ ^ 2) ν) (hm : ∫ x, ‖x - xs‖ ^ 2 ∂ν ≤ m)
    (hA : MeasurableSet {x : E | r < ‖x - xs‖}) (hp : 0 ≤ p)
    (hνA : ν {x : E | r < ‖x - xs‖} ≤ ENNReal.ofReal p) :
    ∫ x, {x : E | r < ‖x - xs‖}.indicator (fun y => ‖y - xs‖) x ∂ν ≤ √(m * p) := by
  have hint0 : 0 ≤ ∫ x, ‖x - xs‖ ^ 2 ∂ν := integral_nonneg fun x => by positivity
  have hm0 : 0 ≤ m := le_trans hint0 hm
  obtain ⟨a, ha0, rfl⟩ : ∃ a : ℝ, 0 ≤ a ∧ m = a ^ 2 :=
    ⟨√m, Real.sqrt_nonneg _, (Real.sq_sqrt hm0).symm⟩
  obtain ⟨b, hb0, rfl⟩ : ∃ b : ℝ, 0 ≤ b ∧ p = b ^ 2 :=
    ⟨√p, Real.sqrt_nonneg _, (Real.sq_sqrt hp).symm⟩
  rw [show a ^ 2 * b ^ 2 = (a * b) ^ 2 by ring, Real.sqrt_sq (mul_nonneg ha0 hb0)]
  rcases ha0.eq_or_lt with ha | ha
  · -- a = 0: the squared distance vanishes almost surely, hence so does the tail integrand
    subst ha
    have h0 : ∫ x, ‖x - xs‖ ^ 2 ∂ν = 0 := le_antisymm (by simpa using hm) hint0
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hsq).1 h0
    have hJ : ∫ x, {x : E | r < ‖x - xs‖}.indicator (fun y => ‖y - xs‖) x ∂ν = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hae] with x hx
      have hx2 : ‖x - xs‖ ^ 2 = 0 := hx
      have hx1 : ‖x - xs‖ = 0 := (pow_eq_zero_iff two_ne_zero).mp hx2
      simp [hx1]
    rw [hJ]
    simp
  rcases hb0.eq_or_lt with hb | hb
  · -- b = 0: the tail set is null
    subst hb
    have h0 : ν {x : E | r < ‖x - xs‖} = 0 := le_antisymm (by simpa using hνA) zero_le
    have hae := measure_eq_zero_iff_ae_notMem.mp h0
    have hJ : ∫ x, {x : E | r < ‖x - xs‖}.indicator (fun y => ‖y - xs‖) x ∂ν = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hae] with x hx
      have hx' : ¬ (r < ‖x - xs‖) := hx
      simp [hx']
    rw [hJ]
    simp
  -- a, b > 0: optimise the tail bound at s = a / b
  have hs : 0 < a / b := div_pos ha hb
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  have key := truncMean_tail_bound ν xs r (a ^ 2) (b ^ 2) (a / b) hs hsq hm hA hp hνA
  have hkey : 1 / (2 * (a / b)) * a ^ 2 + a / b / 2 * b ^ 2 = a * b := by
    field_simp
    ring
  exact key.trans hkey.le

/-- The mean of the truncated increment `γ ⟪w, x - xs⟫ 1{‖x - xs‖ ≤ r}` is at most
`γ ‖w‖ (β + (m p)^{1/2})`. -/
theorem integral_truncInner_le : TruncMeanSpec := by
  intro E _ _ _ _ _ ν _ xs w γ r ρ₀ β m p hγ hp hL hsb hm htail hr
  have hid : Integrable (fun x : E => x) ν := hL.integrable one_le_two
  have hd : Integrable (fun x : E => x - xs) ν := hid.sub (integrable_const xs)
  have hA : MeasurableSet {x : E | r < ‖x - xs‖} :=
    measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable
  have hsq : Integrable (fun x : E => ‖x - xs‖ ^ 2) ν :=
    (hL.sub (memLp_const xs)).norm.integrable_sq
  -- the bias: `∫ ⟪w, x - xs⟫ = ⟪w, sbar⟫`
  have hbias : ∫ x, ⟪w, x - xs⟫ ∂ν = ⟪w, Solve.sbar ν xs⟫ := by
    rw [integral_inner hd w]
    unfold Solve.sbar
    rw [integral_sub hid (integrable_const xs), integral_const]
    simp
  have hint : ∫ x, γ * ⟪w, x - xs⟫ ∂ν = γ * ⟪w, Solve.sbar ν xs⟫ := by
    rw [integral_const_mul, hbias]
  have hF : Integrable (fun x : E => γ * ⟪w, x - xs⟫) ν :=
    (hd.const_inner w).const_mul γ
  have hJi : Integrable (fun x : E => {x : E | r < ‖x - xs‖}.indicator (fun y => ‖y - xs‖) x) ν :=
    hd.norm.indicator hA
  -- the truncated increment is the increment minus its tail part
  have hsplit : ∀ x : E, truncInner γ r w xs x =
      γ * ⟪w, x - xs⟫ - {x : E | r < ‖x - xs‖}.indicator (fun y => γ * ⟪w, y - xs⟫) x := by
    intro x
    by_cases hx : r < ‖x - xs‖
    · have hx' : ¬ ‖x - xs‖ ≤ r := not_le.mpr hx
      simp [truncInner, hx, hx']
    · have hx' : ‖x - xs‖ ≤ r := not_lt.mp hx
      simp [truncInner, hx, hx']
  have heq : ∫ x, truncInner γ r w xs x ∂ν =
      ∫ x, (γ * ⟪w, x - xs⟫ - {x : E | r < ‖x - xs‖}.indicator (fun y => γ * ⟪w, y - xs⟫) x) ∂ν := by
    congr 1
    funext x
    exact hsplit x
  -- the tail part of the increment is at least minus `γ ‖w‖` times the tail of the distance
  have hpt2 : ∀ x : E, -(γ * ‖w‖ * {x : E | r < ‖x - xs‖}.indicator (fun y => ‖y - xs‖) x) ≤
      {x : E | r < ‖x - xs‖}.indicator (fun y => γ * ⟪w, y - xs⟫) x := by
    intro x
    by_cases hx : r < ‖x - xs‖
    · have h1 : {x : E | r < ‖x - xs‖}.indicator (fun y => ‖y - xs‖) x = ‖x - xs‖ := by
        simp [hx]
      have h2 : {x : E | r < ‖x - xs‖}.indicator (fun y => γ * ⟪w, y - xs⟫) x =
          γ * ⟪w, x - xs⟫ := by
        simp [hx]
      have h3 : -(‖w‖ * ‖x - xs‖) ≤ ⟪w, x - xs⟫ :=
        (abs_le.mp (abs_real_inner_le_norm w (x - xs))).1
      have h4 : γ * (-(‖w‖ * ‖x - xs‖)) ≤ γ * ⟪w, x - xs⟫ := mul_le_mul_of_nonneg_left h3 hγ
      rw [h1, h2]
      linarith
    · have h1 : {x : E | r < ‖x - xs‖}.indicator (fun y => ‖y - xs‖) x = 0 := by
        simp [hx]
      have h2 : {x : E | r < ‖x - xs‖}.indicator (fun y => γ * ⟪w, y - xs⟫) x = 0 := by
        simp [hx]
      rw [h1, h2]
      simp
  have hnegi : Integrable (fun x : E =>
      -(γ * ‖w‖ * {x : E | r < ‖x - xs‖}.indicator (fun y => ‖y - xs‖) x)) ν :=
    (hJi.const_mul (γ * ‖w‖)).neg
  have hmono : ∫ x, -(γ * ‖w‖ * {x : E | r < ‖x - xs‖}.indicator (fun y => ‖y - xs‖) x) ∂ν ≤
      ∫ x, {x : E | r < ‖x - xs‖}.indicator (fun y => γ * ⟪w, y - xs⟫) x ∂ν :=
    integral_mono hnegi (hF.indicator hA) hpt2
  rw [integral_neg, integral_const_mul] at hmono
  -- the tail has probability at most `p`
  have hνA : ν {x : E | r < ‖x - xs‖} ≤ ENNReal.ofReal p := by
    refine le_trans (measure_mono ?_) htail
    intro x hx
    have hx' : r < ‖x - xs‖ := hx
    have hsplit' : x - xs = Solve.scent ν x + Solve.sbar ν xs := by
      unfold Solve.scent Solve.sbar
      abel
    have h1 : ‖x - xs‖ ≤ ‖Solve.scent ν x‖ + ‖Solve.sbar ν xs‖ := by
      rw [hsplit']
      exact norm_add_le _ _
    show ρ₀ < ‖Solve.scent ν x‖
    linarith
  have hJb := truncMean_tail_sqrt ν xs r m p hsq hm hA hp hνA
  have hsbar : γ * ⟪w, Solve.sbar ν xs⟫ ≤ γ * ‖w‖ * β := by
    have h1 : ⟪w, Solve.sbar ν xs⟫ ≤ ‖w‖ * β :=
      (real_inner_le_norm w _).trans (mul_le_mul_of_nonneg_left hsb (norm_nonneg w))
    calc γ * ⟪w, Solve.sbar ν xs⟫ ≤ γ * (‖w‖ * β) := mul_le_mul_of_nonneg_left h1 hγ
      _ = γ * ‖w‖ * β := by ring
  have hJ2 : γ * ‖w‖ * ∫ x, {x : E | r < ‖x - xs‖}.indicator (fun y => ‖y - xs‖) x ∂ν ≤
      γ * ‖w‖ * √(m * p) :=
    mul_le_mul_of_nonneg_left hJb (mul_nonneg hγ (norm_nonneg w))
  rw [heq, integral_sub hF (hF.indicator hA)]
  linarith [hint, hsbar, hmono, hJ2]

end BcoDim.Count
