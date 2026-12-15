/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Persp.Spec.Tele
public import BcoDim.Field.Persp.RunMeas
public import BcoDim.Persp.RunHyp

/-!
# Lemma "Moments of the estimate", SAD, CAP and PROJ at the solve's parameters, against a random oracle

`psRunHypF_of : PSReadSpecF → PSRunHypSpecF`, the field form of BcoDim/Persp/RunHyp.lean. The saddle point, the
projection, Lemma "The point x⋆" and the rows of a step are those of the N3 proof (imported); what changes is the read: its
moments and almost sure bounds come from Lemma "Reads of random losses" (`PSReadSpecF`) under the one step law
`N(0, I) ⊗ O.P ⊗ O.P`, its measurability from `psRunMeasF_aux_est`, and Lemma "The multiplier stays in [0,2]" reads the screen's bound on the
observations `O.ev θ± (R w ± W/2)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

/-- A read's value is at most `B + (B₂ + 1)/h`, and within `B₂/h + |B|` of `B`. -/
theorem psRunHypF_aux_read {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : PSParams}
    (hP : P.Valid) {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F} (hH : PSHyp P φ b fs i)
    (O : ROracle E) (x : E × ℝ × ℝ) (ξ : E × O.Θ × O.Θ) :
    (psEstF P O i x ξ).1 - P.B ≤ (P.B2 + 1) / P.h ∧ |(psEstF P O i x ξ).1 - P.B| ≤ P.B2 / P.h + |P.B| := by
  have hh := hP.h_pos
  have hB2 : 0 ≤ P.B2 := by
    unfold PSParams.B2
    have := Real.sqrt_nonneg P.t
    linarith [hP.CE_ge]
  have hF : fs ≤ Count.smoothed φ (1 / 2) (P.R • (0 : E)) :=
    Stage.le_smoothed (by positivity : (0 : ℝ) ≤ 5 / 2 * ‖i.2.1‖) (psKernel_lip hH) hH.ge _ _
  have hfr := (abs_le.1 hH.fref).2
  have hM0 : -1 / P.h ≤ psM P φ i.2.2.1 0 := by
    unfold psM
    rw [div_le_div_iff_of_pos_right hh]
    linarith
  have hB : -1 / P.h ≤ P.B := hM0.trans hH.level_le
  unfold psEstF psReadF psReadObs
  split_ifs with hs
  · have h5 := abs_le.1 hs.2.2.2.2
    set Y := (O.ev ξ.2.1 (P.R • (x.2.1⁻¹ • x.1) + (1 / 2 : ℝ) • ξ.1) +
      O.ev ξ.2.2 (P.R • (x.2.1⁻¹ • x.1) - (1 / 2 : ℝ) • ξ.1)) / 2 - i.2.2.1 with hY
    have hY1 : Y / P.h ≤ P.B2 / P.h := div_le_div_of_nonneg_right h5.2 hh.le
    have hY2 : -(P.B2 / P.h) ≤ Y / P.h := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right h5.1 hh.le
    have e : (P.B2 + 1) / P.h = P.B2 / P.h + 1 / P.h := add_div _ _ _
    have e' : -1 / P.h = -(1 / P.h) := neg_div _ _
    refine ⟨by linarith, ?_⟩
    have := neg_abs_le P.B
    have := le_abs_self P.B
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp only [sub_self, abs_zero]
    exact ⟨by positivity, by positivity⟩

/-- Lemma "Moments of the estimate", the second moment: at an alive state the step's mean square in the dual metric is at most `V`. -/
theorem psRunHypF_second (hRead : PSReadSpecF) {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {P : PSParams} (hP : P.Valid)
    (hd : Module.finrank ℝ E = P.d) {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F} (hH : PSHyp P φ b fs i)
    {O : ROracle E} (hO : PSOracleF O φ i) (x : E × ℝ × ℝ)
    (hx : (x.1, x.2.1) ∈ perspCone (psCut P i.1 i.2.1) P.lam) (hq : x.2.2 ∈ Set.Icc (0 : ℝ) 2)
    (hN : sadNormSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ (x - sadStart P.lam) ≤ (3 * P.Δ0) ^ 2) :
    ∫ ξ, sadDualSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ
      (sadG (Submodule.span ℝ {i.2.2.2.2}) P.pen (psDP P) P.B P.b P.ρ P.ω i.2.2.2.1 x (psEstF P O i x ξ))
        ∂psStepLawF O ≤ P.V := by
  obtain ⟨hz0, hzZ, hV, hUp, hwc, hwn⟩ := psRunHyp_aux_alive hP i x hx hN
  obtain ⟨-, hVs, -, hGs, hGu, hab, hgn, hgs, hgw⟩ :=
    hRead E F P O φ b fs i (x.2.1⁻¹ • x.1) hP hd hH hO hwc
  obtain ⟨hlam, hρ, hσ, hΔ, -⟩ := psParam_pos P hP
  obtain ⟨-, -, hpen, hdp, -, -⟩ := psPen_facts P hP
  have h0 := (psRunMeasF_aux_est E F P O i).comp (measurable_prodMk_left (x := x))
  have hr : Measurable fun ξ => psEstF P O i x ξ := h0
  have m1 : Measurable fun ξ => ‖(psEstF P O i x ξ).2‖ := hr.snd.norm
  have m2 : Measurable fun ξ => ⟪(psEstF P O i x ξ).2, ‖i.2.2.2.2‖⁻¹ • i.2.2.2.2⟫ := hr.snd.inner measurable_const
  have m3 : Measurable fun ξ => (psEstF P O i x ξ).1 - P.B := hr.fst.sub_const _
  have m4 : Measurable fun ξ => ⟪(psEstF P O i x ξ).2, x.2.1⁻¹ • x.1⟫ := hr.snd.inner measurable_const
  have i1 := psRunHyp_aux_int_sq (μ := psStepLawF O) m1 _ (fun ξ => by rw [abs_norm]; exact hgn ξ)
  have i2 := psRunHyp_aux_int_sq (μ := psStepLawF O) m2 _ (fun ξ => hgs ξ)
  have i3 := psRunHyp_aux_int_sq (μ := psStepLawF O) m3 _ (fun ξ => hab ξ)
  have i4 := psRunHyp_aux_int_sq (μ := psStepLawF O) m4 _ (fun ξ => hgw ξ)
  have hgi := psRunHyp_aux_int4 (psStepLawF O) i1 i2 i3 i4
    (2 * (3 * P.Δ0 + P.Ca) ^ 2 + 2 * (3 * P.Δ0) ^ 2 + 4 * ((P.Z + 1) ^ 2 + (2 + 4 * P.H1) ^ 2) +
      2 * P.Z ^ 2 / P.σ * (2 + 2 * (P.ell : ℝ) * P.H1) ^ 2) 8 (8 / P.ρ) (16 + 2 * P.Z ^ 2 / P.σ) 16
  have hint : Integrable (fun ξ => (2 * (3 * P.Δ0 + P.Ca) ^ 2 + 2 * (3 * P.Δ0) ^ 2 +
      4 * ((P.Z + 1) ^ 2 + (2 + 4 * P.H1) ^ 2) + 2 * P.Z ^ 2 / P.σ * (2 + 2 * (P.ell : ℝ) * P.H1) ^ 2) +
      8 * ‖(psEstF P O i x ξ).2‖ ^ 2 + 8 / P.ρ * ⟪(psEstF P O i x ξ).2, ‖i.2.2.2.2‖⁻¹ • i.2.2.2.2⟫ ^ 2 +
      (16 + 2 * P.Z ^ 2 / P.σ) * ((psEstF P O i x ξ).1 - P.B) ^ 2 +
      16 * ⟪(psEstF P O i x ξ).2, x.2.1⁻¹ • x.1⟫ ^ 2) (psStepLawF O) :=
    ((((integrable_const _).add (i1.const_mul _)).add (i2.const_mul _)).add (i3.const_mul _)).add (i4.const_mul _)
  have hpt : ∀ ξ, sadDualSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ
      (sadG (Submodule.span ℝ {i.2.2.2.2}) P.pen (psDP P) P.B P.b P.ρ P.ω i.2.2.2.1 x (psEstF P O i x ξ)) ≤
      (2 * (3 * P.Δ0 + P.Ca) ^ 2 + 2 * (3 * P.Δ0) ^ 2 +
      4 * ((P.Z + 1) ^ 2 + (2 + 4 * P.H1) ^ 2) + 2 * P.Z ^ 2 / P.σ * (2 + 2 * (P.ell : ℝ) * P.H1) ^ 2) +
      8 * ‖(psEstF P O i x ξ).2‖ ^ 2 + 8 / P.ρ * ⟪(psEstF P O i x ξ).2, ‖i.2.2.2.2‖⁻¹ • i.2.2.2.2⟫ ^ 2 +
      (16 + 2 * P.Z ^ 2 / P.σ) * ((psEstF P O i x ξ).1 - P.B) ^ 2 +
      16 * ⟪(psEstF P O i x ξ).2, x.2.1⁻¹ • x.1⟫ ^ 2 := fun ξ => by
    have hrow := psRows_sq E (Submodule.span ℝ {i.2.2.2.2}) P.pen (psDP P) P.B P.b P.ρ P.ω P.σ P.Δ0 P.Ca P.Z
      (2 + 4 * P.H1) (2 + 2 * (P.ell : ℝ) * P.H1) i.2.2.2.1 x (psEstF P O i x ξ) hρ hσ hP.ω_pos.le hP.ω_le
      hP.b_pos.le hP.b_le hz0 hzZ hq.1 hq.2 hV hUp hH.a_le (hpen x.2.2 hq).1 (hpen x.2.2 hq).2
      (by rw [abs_of_nonneg (hdp x.2.2 hq).1]; exact (hdp x.2.2 hq).2)
    rw [psRunHyp_aux_projU, sq_abs] at hrow
    exact hrow.trans (le_of_eq (by ring))
  have hu : ‖‖i.2.2.2.2‖⁻¹ • i.2.2.2.2‖ ^ 2 ≤ 1 := by
    have := psRunHyp_aux_unit_le i.2.2.2.2
    have := norm_nonneg (‖i.2.2.2.2‖⁻¹ • i.2.2.2.2)
    nlinarith
  have hh2 : 0 < P.h ^ 2 := by have := hP.h_pos; positivity
  have a2 : ∫ ξ, ⟪(psEstF P O i x ξ).2, ‖i.2.2.2.2‖⁻¹ • i.2.2.2.2⟫ ^ 2 ∂psStepLawF O ≤ 15 * P.R ^ 2 / P.h ^ 2 := by
    refine (hGu _).trans ?_
    rw [div_le_div_iff_of_pos_right hh2]
    nlinarith [sq_nonneg P.R]
  have a4 : ∫ ξ, ⟪(psEstF P O i x ξ).2, x.2.1⁻¹ • x.1⟫ ^ 2 ∂psStepLawF O ≤
      15 * P.R ^ 2 * (P.CK * P.K) ^ 2 / P.h ^ 2 := by
    refine (hGu _).trans ?_
    rw [div_le_div_iff_of_pos_right hh2]
    have := pow_le_pow_left₀ (norm_nonneg _) hwn 2
    nlinarith [sq_nonneg P.R]
  have hfin := psRunHyp_aux_V P hP _ _ _ _ hGs a2 hVs a4
  calc ∫ ξ, sadDualSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ
        (sadG (Submodule.span ℝ {i.2.2.2.2}) P.pen (psDP P) P.B P.b P.ρ P.ω i.2.2.2.1 x (psEstF P O i x ξ))
          ∂psStepLawF O
      ≤ ∫ ξ, ((2 * (3 * P.Δ0 + P.Ca) ^ 2 + 2 * (3 * P.Δ0) ^ 2 +
          4 * ((P.Z + 1) ^ 2 + (2 + 4 * P.H1) ^ 2) + 2 * P.Z ^ 2 / P.σ * (2 + 2 * (P.ell : ℝ) * P.H1) ^ 2) +
          8 * ‖(psEstF P O i x ξ).2‖ ^ 2 + 8 / P.ρ * ⟪(psEstF P O i x ξ).2, ‖i.2.2.2.2‖⁻¹ • i.2.2.2.2⟫ ^ 2 +
          (16 + 2 * P.Z ^ 2 / P.σ) * ((psEstF P O i x ξ).1 - P.B) ^ 2 +
          16 * ⟪(psEstF P O i x ξ).2, x.2.1⁻¹ • x.1⟫ ^ 2) ∂psStepLawF O :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => sadDualSq_nonneg _ hρ.le hσ.le _) hint
          (Filter.Eventually.of_forall hpt)
    _ = _ := hgi
    _ ≤ P.V := hfin

/-- Lemma "Moments of the estimate", the almost sure bound: at an alive state a step is at most `Γ` in the dual metric. -/
theorem psRunHypF_bound (hRead : PSReadSpecF) {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {P : PSParams} (hP : P.Valid)
    (hd : Module.finrank ℝ E = P.d) {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F} (hH : PSHyp P φ b fs i)
    {O : ROracle E} (hO : PSOracleF O φ i) (x : E × ℝ × ℝ)
    (hx : (x.1, x.2.1) ∈ perspCone (psCut P i.1 i.2.1) P.lam) (hq : x.2.2 ∈ Set.Icc (0 : ℝ) 2)
    (hN : sadNormSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ (x - sadStart P.lam) ≤ (3 * P.Δ0) ^ 2)
    (ξ : E × O.Θ × O.Θ) :
    sadDualSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ
      (sadG (Submodule.span ℝ {i.2.2.2.2}) P.pen (psDP P) P.B P.b P.ρ P.ω i.2.2.2.1 x (psEstF P O i x ξ)) ≤
      P.Γ ^ 2 := by
  obtain ⟨hz0, hzZ, hV, hUp, hwc, hwn⟩ := psRunHyp_aux_alive hP i x hx hN
  obtain ⟨-, -, -, -, -, hab, hgn, hgs, hgw⟩ :=
    hRead E F P O φ b fs i (x.2.1⁻¹ • x.1) hP hd hH hO hwc
  obtain ⟨hlam, hρ, hσ, hΔ, -⟩ := psParam_pos P hP
  obtain ⟨-, -, hpen, hdp, -, -⟩ := psPen_facts P hP
  have hB1 : 0 ≤ P.B1 := by unfold PSParams.B1; positivity
  have hc : 0 ≤ P.R / P.h * P.B1 * √(2 * P.t) :=
    mul_nonneg (mul_nonneg (div_nonneg (zero_le_one.trans hP.R_ge) hP.h_pos.le) hB1) (Real.sqrt_nonneg _)
  have hU : ‖(Submodule.span ℝ {i.2.2.2.2}).starProjection (psEstF P O i x ξ).2‖ ≤
      P.R / P.h * P.B1 * √(2 * P.t) := by
    rw [psRunHyp_aux_projU]
    exact hgs ξ
  have hW : |⟪(psEstF P O i x ξ).2, x.2.1⁻¹ • x.1⟫| ≤ P.R / P.h * P.B1 * √(2 * P.t) * (P.CK * P.K) :=
    (hgw ξ).trans (mul_le_mul_of_nonneg_left hwn hc)
  have hrow := psRows_bound E (Submodule.span ℝ {i.2.2.2.2}) P.pen (psDP P) P.B P.b P.ρ P.ω P.σ P.Δ0 P.Ca P.Z
    (2 + 4 * P.H1) (2 + 2 * (P.ell : ℝ) * P.H1) P.H1 (P.R / P.h * P.B1 * (√(P.d : ℝ) + √(2 * P.t)))
    (P.R / P.h * P.B1 * √(2 * P.t)) (P.R / P.h * P.B1 * √(2 * P.t) * (P.CK * P.K)) i.2.2.2.1 x
    (psEstF P O i x ξ) hρ hσ hP.ω_pos.le hP.ω_le hP.b_pos.le hP.b_le hz0 hzZ hq.1 hq.2 hV hUp hH.a_le
    (hpen x.2.2 hq).1 (hpen x.2.2 hq).2 (by rw [abs_of_nonneg (hdp x.2.2 hq).1]; exact (hdp x.2.2 hq).2)
    (hab ξ) (hgn ξ) hU hW
  exact hrow.trans (le_of_eq (psRunHyp_aux_Γ P hP))

/-- Lemma "Moments of the estimate", the bias: at an alive state the step's mean, paired with `y`, is within `β ‖y‖` of the field. -/
theorem psRunHypF_bias (hRead : PSReadSpecF) {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {P : PSParams} (hP : P.Valid)
    (hd : Module.finrank ℝ E = P.d) {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F} (hH : PSHyp P φ b fs i)
    {O : ROracle E} (hO : PSOracleF O φ i) (x : E × ℝ × ℝ)
    (hx : (x.1, x.2.1) ∈ perspCone (psCut P i.1 i.2.1) P.lam) (hq : x.2.2 ∈ Set.Icc (0 : ℝ) 2)
    (hN : sadNormSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ (x - sadStart P.lam) ≤ (3 * P.Δ0) ^ 2)
    (y : E × ℝ × ℝ) :
    |∫ ξ, sadPair (sadG (Submodule.span ℝ {i.2.2.2.2}) P.pen (psDP P) P.B P.b P.ρ P.ω i.2.2.2.1 x
        (psEstF P O i x ξ)) y ∂psStepLawF O -
      sadPair (sadF (Submodule.span ℝ {i.2.2.2.2}) (psM P φ i.2.2.1) (psGM P φ) P.pen (psDP P) P.B P.b P.ρ P.ω
        i.2.2.2.1 x) y| ≤ P.β * √(sadNormSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ y) := by
  obtain ⟨hz0, hzZ, -, -, hwc, hwn⟩ := psRunHyp_aux_alive hP i x hx hN
  obtain ⟨hVb, -, hGb, -, -, hab, hgn, -, hgw⟩ :=
    hRead E F P O φ b fs i (x.2.1⁻¹ • x.1) hP hd hH hO hwc
  obtain ⟨hlam, hρ, hσ, hΔ, -⟩ := psParam_pos P hP
  have h0 := (psRunMeasF_aux_est E F P O i).comp (measurable_prodMk_left (x := x))
  have hr : Measurable fun ξ => psEstF P O i x ξ := h0
  have m1 : Measurable fun ξ => ⟪(psEstF P O i x ξ).2, y.1⟫ := hr.snd.inner measurable_const
  have m2 : Measurable fun ξ => (psEstF P O i x ξ).1 := hr.fst
  have m3 : Measurable fun ξ => ⟪(psEstF P O i x ξ).2, x.2.1⁻¹ • x.1⟫ := hr.snd.inner measurable_const
  have i1 : Integrable (fun ξ => ⟪(psEstF P O i x ξ).2, y.1⟫) (psStepLawF O) :=
    sadLevel_integrable m1 _ fun ξ =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hgn ξ) (norm_nonneg _))
  have i2 : Integrable (fun ξ => (psEstF P O i x ξ).1) (psStepLawF O) :=
    sadLevel_integrable m2 (P.H1 + |P.B|) fun ξ => by
      have h1 := hab ξ
      have h2 := abs_sub_abs_le_abs_sub (psEstF P O i x ξ).1 P.B
      have h3 : |(psEstF P O i x ξ).1 - P.B| ≤ P.H1 := h1
      linarith
  have i3 : Integrable (fun ξ => ⟪(psEstF P O i x ξ).2, x.2.1⁻¹ • x.1⟫) (psStepLawF O) :=
    sadLevel_integrable m3 _ fun ξ => hgw ξ
  have e : ∫ ξ, sadPair (sadG (Submodule.span ℝ {i.2.2.2.2}) P.pen (psDP P) P.B P.b P.ρ P.ω i.2.2.2.1 x
        (psEstF P O i x ξ)) y ∂psStepLawF O =
      ∫ ξ, ((sadPair (sadF (Submodule.span ℝ {i.2.2.2.2}) (psM P φ i.2.2.1) (psGM P φ) P.pen (psDP P) P.B P.b
          P.ρ P.ω i.2.2.2.1 x) y - x.2.2 * ⟪psGM P φ (x.2.1⁻¹ • x.1), y.1⟫ -
          (x.2.2 * y.2.1 - x.2.1 * y.2.2) * psM P φ i.2.2.1 (x.2.1⁻¹ • x.1) +
          x.2.2 * y.2.1 * ⟪psGM P φ (x.2.1⁻¹ • x.1), x.2.1⁻¹ • x.1⟫) +
        x.2.2 * ⟪(psEstF P O i x ξ).2, y.1⟫ + (x.2.2 * y.2.1 - x.2.1 * y.2.2) * (psEstF P O i x ξ).1 +
        -(x.2.2 * y.2.1) * ⟪(psEstF P O i x ξ).2, x.2.1⁻¹ • x.1⟫) ∂psStepLawF O :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
      psRunHyp_aux_pair (Submodule.span ℝ {i.2.2.2.2}) (psM P φ i.2.2.1) (psGM P φ) P.pen (psDP P) P.B P.b P.ρ
        P.ω i.2.2.2.1 x (psEstF P O i x ξ) y)
  have e2 := e.trans (psRunHyp_aux_int3 (psStepLawF O) i1 i2 i3 _ _ _ _)
  have hc1 : 0 ≤ √15 * P.R * √P.δtr / P.h :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hP.R_ge)) (Real.sqrt_nonneg _))
      hP.h_pos.le
  have hG : 0 ≤ P.CK * (P.K : ℝ) := mul_nonneg (zero_le_one.trans hP.CK_ge) (Nat.cast_nonneg _)
  have hA1 : |∫ ξ, ⟪(psEstF P O i x ξ).2, y.1⟫ ∂psStepLawF O - ⟪psGM P φ (x.2.1⁻¹ • x.1), y.1⟫| ≤
      √15 * P.R * √P.δtr / P.h * ‖y.1‖ := (hGb y.1).trans (le_of_eq (by ring))
  have hA3 : |∫ ξ, ⟪(psEstF P O i x ξ).2, x.2.1⁻¹ • x.1⟫ ∂psStepLawF O -
      ⟪psGM P φ (x.2.1⁻¹ • x.1), x.2.1⁻¹ • x.1⟫| ≤ √15 * P.R * √P.δtr / P.h * (P.CK * P.K) := by
    refine (hGb _).trans ?_
    rw [show √15 * P.R * ‖x.2.1⁻¹ • x.1‖ * √P.δtr / P.h = √15 * P.R * √P.δtr / P.h * ‖x.2.1⁻¹ • x.1‖ by ring]
    exact mul_le_mul_of_nonneg_left hwn hc1
  have hA2 : |∫ ξ, (psEstF P O i x ξ).1 ∂psStepLawF O - psM P φ i.2.2.1 (x.2.1⁻¹ • x.1)| ≤ P.βM := hVb
  have hb := psRows_bias E (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ x.2.1 x.2.2 P.Z (√15 * P.R * √P.δtr / P.h) P.βM
    (P.CK * P.K) _ _ _ y hρ hσ hz0 hzZ hq.1 hq.2 hc1 hG hA1 hA2 hA3
  rw [psRunHyp_aux_β P hP] at hb
  rw [e2]
  refine le_of_eq_of_le ?_ hb
  congr 1
  ring

/-! ### The assembly -/

/-- **Lemma "Moments of the estimate", SAD, CAP and PROJ at the solve's parameters**: at a level satisfying (C_j), the run of the
solve meets `SadRunHyp` at the saddle point whose `(p, z)` part is the minimiser of problem (1). -/
theorem psRunHypF_of (hRead : PSReadSpecF) : PSRunHypSpecF := by
  intro E F _ _ _ _ _ _ _ _ _ _ P O φ b fs i j hP hd hH hO hC
  obtain ⟨hlam, hρ, hσ, hΔ, -, -, -, hβ0, -, -, -, hj⟩ := psParam_pos P hP
  obtain ⟨-, -, hη0, hηω, -⟩ := hj j
  obtain ⟨hderiv, hstrong, -, -, hH1dp, hcap⟩ := psPen_facts P hP
  obtain ⟨hlam1, hσ1, hωσ⟩ := psRunHyp_aux_small P hP
  have hD := psPerspData P hP hH
  have hm : ‖i.1‖ < P.CE := lt_of_le_of_lt hH.m_le hP.Cm_lt
  have hK0 : 0 ≤ P.CK * (P.K : ℝ) := mul_nonneg (zero_le_one.trans hP.CK_ge) (Nat.cast_nonneg _)
  have hcl := psRunMeas_aux_cut_closed E F P i.1 i.2.1
  have hcv := psRunMeas_aux_cut_convex E F P i.1 i.2.1
  have h0 := psRunMeas_aux_zero_mem E F P i.1 i.2.1 hK0 hm
  -- the minimiser of problem (1)
  have hex := (perspMin_spec E (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psM P φ i.2.2.1) P.pen P.B P.b
    P.ρ P.ω P.lam (3 / 2) i.2.2.2.1 hD).exists
  have hu : perspMin (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psM P φ i.2.2.1) P.pen P.B P.b P.ρ P.ω
      P.lam i.2.2.2.1 ∈ perspCone (psCut P i.1 i.2.1) P.lam ∧
      ∀ y ∈ perspCone (psCut P i.1 i.2.1) P.lam,
        perspObj (Submodule.span ℝ {i.2.2.2.2}) (psM P φ i.2.2.1) P.pen P.B P.b P.ρ P.ω i.2.2.2.1
            (perspMin (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psM P φ i.2.2.1) P.pen P.B P.b P.ρ P.ω
              P.lam i.2.2.2.1) ≤
          perspObj (Submodule.span ℝ {i.2.2.2.2}) (psM P φ i.2.2.1) P.pen P.B P.b P.ρ P.ω i.2.2.2.1 y :=
    Classical.epsilon_spec hex
  set u := perspMin (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psM P φ i.2.2.1) P.pen P.B P.b P.ρ P.ω
    P.lam i.2.2.2.1 with hu_def
  -- Lemma "The point x⋆"
  obtain ⟨q, hq, -, hmono⟩ := sad E (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psM P φ i.2.2.1)
    (psGM P φ) P.pen (psDP P) P.B P.b P.ρ P.ω P.lam P.σ i.2.2.2.1 u hcv (psM_grad hP hH) (psM_continuous hH)
    (psRunHyp_aux_gM_cont hH) (fun q _ => hderiv q) hstrong hρ hP.ω_pos hP.ω_le hlam hσ hωσ hu.1 hu.2
  obtain ⟨hdist, -⟩ := sad_dist E (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psM P φ i.2.2.1) P.pen P.B
    P.b P.ρ P.ω P.lam (3 / 2) P.σ P.Ca i.2.2.2.1 u q hD hP.ω_le hP.b_le hlam1 hσ1 hσ.le hH.a_le hu.1 hu.2 hq
  have hΔ2 : P.Δ0 ^ 2 = (6 * P.Ca ^ 2 + 16) / P.ω := by
    unfold PSParams.Δ0
    rw [Real.sq_sqrt (by have := hP.ω_pos; positivity)]
  -- the projection
  have hpe : psProj P i = sadProj (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) P.ρ P.lam := by
    funext y
    unfold psProj
    simp only [hm, ↓reduceIte]
  have hproj := sadProj_spec E (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) P.ρ P.lam hcl hcv h0 hρ hlam
  -- Lemma "The multiplier stays in [0,2]"
  have hB2H1 : (P.B2 + 1) / P.h ≤ P.H1 := by
    unfold PSParams.H1
    have hh := hP.h_pos
    have : (P.B2 + 1) / P.h ≤ (P.B2 + 1 + P.γmax * P.h) / P.h :=
      div_le_div_of_nonneg_right (by have := mul_nonneg hP.γmax_nonneg hh.le; linarith) hh.le
    linarith [hP.βB_nonneg]
  have hH1 : 0 ≤ P.H1 := psLevels_aux_H1_nonneg P hP
  refine ⟨(u.1, u.2, q), rfl, ?_⟩
  exact
    { ρ_pos := hρ, σ_pos := hσ, ω_pos := hP.ω_pos, ω_le := hP.ω_le, lam_pos := hlam, η_pos := hη0,
      ηω_le := hηω, Δ0_pos := hΔ, β_nonneg := hβ0, b_nonneg := hP.b_pos.le,
      proj_mem := fun y => by rw [hpe]; exact (hproj y).1,
      proj_fejer := fun y => by rw [hpe]; exact (hproj y).2.1,
      proj_z := fun y => by rw [hpe]; exact (hproj y).2.2,
      proj_meas := psRunMeas_aux_proj E F P i hK0 hρ hlam hm,
      est_meas := psRunMeasF_aux_est E F P O i,
      P_meas := psRunMeas_aux_pen P, dP_meas := psRunMeas_aux_dP P,
      xs_mem := hu.1, xs_q := hq, xs_mono := hmono,
      xs_start := by
        rw [hΔ2]
        exact hdist,
      bias := fun n x hx hq hN y => psRunHypF_bias hRead hP hd hH hO x hx hq hN y,
      second := fun n x hx hq hN => psRunHypF_second hRead hP hd hH hO x hx hq hN,
      bound := fun x hx hq hN ξ => psRunHypF_bound hRead hP hd hH hO x hx hq hN ξ,
      value_bias := fun n x _ _ hN =>
        (hRead E F P O φ b fs i _ hP hd hH hO (psRunHyp_aux_alive hP i x ‹_› hN).2.2.2.2.1).1,
      read_cap := fun x ξ => ((psRunHypF_aux_read hP hH O x ξ).1.trans hB2H1).trans hH1dp,
      read_bdd := ⟨P.B2 / P.h + |P.B|, fun x ξ => (psRunHypF_aux_read hP hH O x ξ).2⟩,
      LP_nonneg := by positivity,
      cap_P := hcap,
      cap_step := by
        have e : P.lam + 3 * P.Δ0 = P.Z := rfl
        rw [e]
        exact hC }

end BcoDim.Persp
