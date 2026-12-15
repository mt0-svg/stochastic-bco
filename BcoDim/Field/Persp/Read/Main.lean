/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Persp.Read.Raw
public import BcoDim.Persp.Read.Screen
public import BcoDim.Persp.Read.Main
public import BcoDim.Persp.Read.Level
public import BcoDim.Persp.Read.Point

/-!
# Lemma "Reads of random losses": the screened read against a random oracle

`psReadF_spec : PSReadSpecF` (BcoDim/Field/Persp/Spec/Read.lean; Lemma "Reads of random losses" (d) of the paper).

* The screen (`screenF`, Lemma "Reads of random losses" (c)): the centred observations `ξ± = O.ev θ± (R w ± W/2) - φ(R w ± W/2)` satisfy
  `|ξ±| ≤ 1` on every path, and `t = log(17/δ_tr) ≥ log 17 > 1`, so `|ξ₊ - ξ₋| ≤ 2 < 2 t^{1/2}` and
  `|ξ₊ + ξ₋|/2 ≤ 1 < t^{1/2}`: the N3 lemma `screen_good` applies with `ζ± = ξ±`, and the screen fails only on the
  three Gaussian tails, with probability at most `5 e^{-t} = 5 δ_tr/17`.
* The assembly is that of `ReadAux.psRead_of_specs` with the field raw moments (`rawValueF`, `rawGradF`), whose
  noise terms `1/8` and `|u|²/2` are within the room of the N3 constants (`L²/4 + 1/8 ≤ 1`, `3 e L² + 1/2 ≤ 15` at
  `L² ≤ 25/128`), the deterministic level (`level_spec`) and almost sure bounds (`point_spec`), and measurability in
  place of continuity in the parameters.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp.ReadAux

/-- The screen's level exceeds `1`: `t = log(17/δ_tr) ≥ log 17 > 1`. -/
theorem param_one_lt_t (P : PSParams) (hP : P.Valid) : 1 < P.t := by
  have hδ := param_δtr_pos P hP
  unfold PSParams.t
  rw [Real.lt_log_iff_exp_lt (div_pos (by norm_num) hδ)]
  have h1 : Real.exp 1 < 3 := (Real.exp_one_lt_d9).trans (by norm_num)
  have h2 : (17 : ℝ) ≤ 17 / P.δtr := by
    rw [le_div_iff₀ hδ]
    nlinarith [param_δtr_le_one P hP]
  linarith

/-- **Lemma "Reads of random losses" (c)**: at a point of the cut, the screen of a read against an oracle of `PSOracleF` is measurable and
fails with probability at most `δ_tr`. -/
theorem screenF {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams) (O : ROracle E)
    (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F) (w : E) (hP : P.Valid) (hd : Module.finrank ℝ E = P.d)
    (hH : PSHyp P φ b fs i) (hO : PSOracleF O φ i) (hw : w ∈ psCut P i.1 i.2.1) :
    MeasurableSet {ξ : E × O.Θ × O.Θ | psScreenObs P i.2.2.1 i.2.2.2.2 w ξ.1 (obsPF O (P.R • w) ξ)
      (obsMF O (P.R • w) ξ)} ∧
    (psStepLawF O).real {ξ : E × O.Θ × O.Θ | ¬ psScreenObs P i.2.2.1 i.2.2.2.2 w ξ.1 (obsPF O (P.R • w) ξ)
      (obsMF O (P.R • w) ξ)} ≤ P.δtr := by
  have ht := param_t_nonneg P hP
  have h1t := param_one_lt_t P hP
  have hst : 1 < √P.t := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) h1t
  set y : E := P.R • w with hy
  set fref := i.2.2.1 with hfref
  set s := i.2.2.2.2 with hs
  have hp := measurable_obsPF O y
  have hm := measurable_obsMF O y
  refine ⟨?_, ?_⟩
  · unfold psScreenObs
    simp only [Set.ofPred_and]
    refine (measurableSet_le (by fun_prop) measurable_const).inter
      ((measurableSet_le (by fun_prop) measurable_const).inter
      ((measurableSet_le (by fun_prop) measurable_const).inter
      ((measurableSet_le (continuous_abs.measurable.comp (hp.sub hm)) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp (((hp.add hm).div_const 2).sub measurable_const))
        measurable_const))))
  · set thr : ℝ := (P.d : ℝ) + 2 * √((P.d : ℝ) * P.t) + 2 * P.t with hthr
    set S1 : Set E := {W : E | thr ≤ ‖W‖ ^ 2} with hS1
    set S2 : Set E := {W : E | √(2 * P.t) ≤ |⟪W, ‖s‖⁻¹ • s⟫|} with hS2
    set S3 : Set E := {W : E | √(2 * P.t) ≤ |⟪W, ‖w‖⁻¹ • w⟫|} with hS3
    have hsub : {ξ : E × O.Θ × O.Θ | ¬ psScreenObs P fref s w ξ.1 (obsPF O y ξ) (obsMF O y ξ)} ⊆
        {ξ : E × O.Θ × O.Θ | ξ.1 ∈ S1} ∪ {ξ | ξ.1 ∈ S2} ∪ {ξ | ξ.1 ∈ S3} := by
      intro ξ hξ
      by_contra hn
      simp only [Set.mem_union, not_or] at hn
      obtain ⟨⟨n1, n2⟩, n3⟩ := hn
      have n1' : ¬ thr ≤ ‖ξ.1‖ ^ 2 := n1
      have n2' : ¬ √(2 * P.t) ≤ |⟪ξ.1, ‖s‖⁻¹ • s⟫| := n2
      have n3' : ¬ √(2 * P.t) ≤ |⟪ξ.1, ‖w‖⁻¹ • w⟫| := n3
      set z₁ := O.ev ξ.2.1 (y + (1 / 2 : ℝ) • ξ.1) - φ (y + (1 / 2 : ℝ) • ξ.1) with hz₁
      set z₂ := O.ev ξ.2.2 (y - (1 / 2 : ℝ) • ξ.1) - φ (y - (1 / 2 : ℝ) • ξ.1) with hz₂
      have a1 : |z₁| ≤ 1 := hO.abs_ev_sub_le _ _
      have a2 : |z₂| ≤ 1 := hO.abs_ev_sub_le _ _
      have h4 : |z₁ - z₂| < 2 * √P.t := by
        have := abs_sub z₁ z₂
        linarith
      have h5 : |(z₁ + z₂) / 2| < √P.t := by
        rw [abs_div, abs_two]
        have := abs_add_le z₁ z₂
        linarith
      have hg := screen_good P φ b fs i w hP hH hw ht ξ.1 z₁ z₂ (not_le.1 n1') (not_le.1 n2') (not_le.1 n3') h4 h5
      have e1 : obsP φ (P.R • w) (ξ.1, z₁, z₂) = obsPF O y ξ := by
        simp only [obsP, obsPF, hz₁, hy]
        ring
      have e2 : obsM φ (P.R • w) (ξ.1, z₁, z₂) = obsMF O y ξ := by
        simp only [obsM, obsMF, hz₂, hy]
        ring
      rw [e1, e2] at hg
      exact hξ hg
    have hpos : 0 < Module.finrank ℝ E := by have := hP.d_ge; omega
    have h1 : (stdGaussian E).real S1 ≤ Real.exp (-P.t) := by
      have h := chiTail_spec E P.t ht hpos
      rw [hd] at h
      exact h
    have h2 : (stdGaussian E).real S2 ≤ 2 * Real.exp (-P.t) := dirTail_spec E _ P.t (screen_unit_le s) ht
    have h3 : (stdGaussian E).real S3 ≤ 2 * Real.exp (-P.t) := dirTail_spec E _ P.t (screen_unit_le w) ht
    have hexp := param_exp_neg_t P hP
    have hδ := param_δtr_pos P hP
    unfold psStepLawF
    set γ := stdGaussian E
    set ρ := O.P.prod O.P
    calc (γ.prod ρ).real {ξ : E × O.Θ × O.Θ | ¬ psScreenObs P fref s w ξ.1 (obsPF O y ξ) (obsMF O y ξ)}
        ≤ (γ.prod ρ).real ({ξ : E × O.Θ × O.Θ | ξ.1 ∈ S1} ∪ {ξ | ξ.1 ∈ S2} ∪ {ξ | ξ.1 ∈ S3}) :=
          measureReal_mono hsub
      _ ≤ (γ.prod ρ).real {ξ : E × O.Θ × O.Θ | ξ.1 ∈ S1} + (γ.prod ρ).real {ξ : E × O.Θ × O.Θ | ξ.1 ∈ S2} +
            (γ.prod ρ).real {ξ : E × O.Θ × O.Θ | ξ.1 ∈ S3} := by
          refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measureReal_union_le _ _
      _ = γ.real S1 + γ.real S2 + γ.real S3 := by
          rw [screen_real_fst, screen_real_fst, screen_real_fst]
      _ ≤ 5 * Real.exp (-P.t) := by linarith
      _ ≤ P.δtr := by rw [hexp]; linarith

/-- **Lemma "Reads of random losses"**: biases, second moments and almost sure bounds of the screened read at a point of the cut,
against every oracle of `PSOracleF`. -/
theorem psReadF_spec : PSReadSpecF := by
  intro E F _ _ _ _ _ _ _ _ _ _ P O φ b fs i w hP hd hH hO hw
  have hh := hP.h_pos
  have hR : 0 ≤ P.R := by linarith [hP.R_ge]
  set fref := i.2.2.1 with hfref
  set s := i.2.2.2.2 with hs
  set y : E := P.R • w with hy
  -- the mean's Lipschitz constant
  set Lφ : ℝ := 5 / 2 * ‖i.2.1‖ with hLφ
  have hLφ0 : 0 ≤ Lφ := by positivity
  have hφL : ∀ x x', |φ x - φ x'| ≤ Lφ * ‖x - x'‖ := fun x x' =>
    (hH.lip x x').trans (by rw [hLφ, mul_assoc]; exact mul_le_mul_of_nonneg_left (i.2.1.le_opNorm _) (by norm_num))
  have hLφ2 : Lφ ^ 2 ≤ 25 / 128 := by
    have hd64 : (64 : ℝ) ≤ P.d := by exact_mod_cast hP.d_ge
    have h2 : ‖i.2.1‖ ^ 2 ≤ 2 / (P.d : ℝ) :=
      (pow_le_pow_left₀ (norm_nonneg _) hH.L_le 2).trans_eq (Real.sq_sqrt (by positivity))
    have h3 : 2 / (P.d : ℝ) ≤ 2 / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd64
    rw [hLφ, mul_pow]
    nlinarith
  -- the pieces
  obtain ⟨hGm, hGp⟩ := screenF P O φ b fs i w hP hd hH hO hw
  obtain ⟨hlev, hB⟩ := level_spec E F P φ b fs i w hP hH hw
  obtain ⟨hVi, hVm, hV2i, hV2⟩ := rawValueF hO y hLφ0 hφL
  obtain ⟨hDi, hDm, hDu⟩ := rawGradF hO y hLφ0 hφL
  set μ : Measure (E × O.Θ × O.Θ) := psStepLawF O with hμ
  set G : Set (E × O.Θ × O.Θ) := {ξ | psScreenObs P fref s w ξ.1 (obsPF O y ξ) (obsMF O y ξ)} with hG
  have hGc : MeasurableSet Gᶜ := hGm.compl
  have hp : μ.real Gᶜ ≤ P.δtr := hGp
  have hp0 : √(μ.real Gᶜ) ≤ √P.δtr := Real.sqrt_le_sqrt hp
  -- the raw reads
  set Mh : E × O.Θ × O.Θ → ℝ := fun ξ => ((obsPF O y ξ + obsMF O y ξ) / 2 - fref) / P.h with hMh
  set mh : E × O.Θ × O.Θ → E := fun ξ => (P.R / P.h * (obsPF O y ξ - obsMF O y ξ)) • ξ.1 with hmh
  have hin : ∀ ξ, ξ ∈ G → psReadF P O fref s w ξ = (Mh ξ, mh ξ) := fun ξ hξ => by
    have hξ' : psScreenObs P fref s w ξ.1 (obsPF O y ξ) (obsMF O y ξ) := hξ
    show psReadObs P fref s w ξ.1 (obsPF O y ξ) (obsMF O y ξ) = _
    unfold psReadObs
    simp only [hξ', ↓reduceIte]
    rfl
  have hout : ∀ ξ, ξ ∉ G → psReadF P O fref s w ξ = (P.B, 0) := fun ξ hξ => by
    have hξ' : ¬ psScreenObs P fref s w ξ.1 (obsPF O y ξ) (obsMF O y ξ) := hξ
    show psReadObs P fref s w ξ.1 (obsPF O y ξ) (obsMF O y ξ) = _
    unfold psReadObs
    simp only [hξ', ↓reduceIte]
  have hobs := measurable_obsPF O y
  have hobs' := measurable_obsMF O y
  have hMhc : Measurable Mh := ((((hobs.add hobs').div_const 2).sub measurable_const).div_const _)
  have hmhc : Measurable mh := ((hobs.sub hobs').const_mul _).smul measurable_fst
  -- the value read
  set sm := Count.smoothed φ (1 / 2) y with hsm
  set T : E × O.Θ × O.Θ → ℝ := fun ξ => (obsPF O y ξ + obsMF O y ξ) / 2 - sm with hT
  have hTi : Integrable T μ := hVi.sub (integrable_const sm)
  have hT0 : ∫ ξ, T ξ ∂μ = 0 := by
    rw [hT, integral_sub hVi (integrable_const sm), hVm, integral_const, probReal_univ, one_smul, sub_self]
  have hT2 : ∫ ξ, T ξ ^ 2 ∂μ ≤ 1 := by
    have := hV2
    linarith
  have hM : psM P φ fref w = (sm - fref) / P.h := rfl
  set c := psM P φ fref w - P.B with hc
  have hc2 : c ^ 2 ≤ P.HM ^ 2 := by
    have := sq_le_sq' (abs_le.1 hlev).1 (abs_le.1 hlev).2
    exact this
  have eMB : ∀ ξ, Mh ξ - P.B = T ξ / P.h + c := fun ξ => by
    simp only [hMh, hT, hc, hM]
    field_simp
    ring
  have hT2i : Integrable (fun ξ => T ξ ^ 2) μ := hV2i
  have hA1 : Integrable (fun ξ => T ξ ^ 2 / P.h ^ 2) μ := hT2i.div_const _
  have hA2 : Integrable (fun ξ => 2 * c / P.h * T ξ) μ := hTi.const_mul _
  have hA12 : Integrable (fun ξ => T ξ ^ 2 / P.h ^ 2 + 2 * c / P.h * T ξ) μ := hA1.add hA2
  have eMB2 : (fun ξ => (Mh ξ - P.B) ^ 2) = fun ξ => T ξ ^ 2 / P.h ^ 2 + 2 * c / P.h * T ξ + c ^ 2 := by
    funext ξ; rw [eMB]; field_simp; ring
  have hMBi : Integrable (fun ξ => (Mh ξ - P.B) ^ 2) μ := by
    rw [eMB2]
    exact hA12.add (integrable_const _)
  have hMB : ∫ ξ, (Mh ξ - P.B) ^ 2 ∂μ ≤ (P.HM + 1 / P.h) ^ 2 := by
    rw [eMB2, integral_add hA12 (integrable_const _), integral_add hA1 hA2, integral_div, integral_const_mul, hT0,
      integral_const, probReal_univ, one_smul]
    have hHM := param_HM_nonneg P hP
    have h1 : (∫ ξ, T ξ ^ 2 ∂μ) / P.h ^ 2 ≤ 1 / P.h ^ 2 := div_le_div_of_nonneg_right hT2 (by positivity)
    have h2 : 0 ≤ P.HM * (1 / P.h) := mul_nonneg hHM (by positivity)
    have h3 : (P.HM + 1 / P.h) ^ 2 = P.HM ^ 2 + 2 * (P.HM * (1 / P.h)) + 1 / P.h ^ 2 := by ring
    rw [h3]
    linarith
  have hMhi : Integrable Mh μ := by
    have e : Mh = fun ξ => T ξ / P.h + (sm - fref) / P.h := by
      funext ξ; simp only [hMh, hT]; ring
    rw [e]
    exact (hTi.div_const _).add (integrable_const _)
  have hMhm : ∫ ξ, Mh ξ ∂μ = psM P φ fref w := by
    have e : Mh = fun ξ => T ξ / P.h + (sm - fref) / P.h := by
      funext ξ; simp only [hMh, hT]; ring
    rw [e, integral_add (hTi.div_const _) (integrable_const _), integral_div, hT0, integral_const, probReal_univ,
      one_smul, zero_div, zero_add, hM]
  have hsq1 : √(∫ ξ, (Mh ξ - P.B) ^ 2 ∂μ) ≤ P.HM + 1 / P.h := by
    have hHM := param_HM_nonneg P hP
    calc √(∫ ξ, (Mh ξ - P.B) ^ 2 ∂μ) ≤ √((P.HM + 1 / P.h) ^ 2) := Real.sqrt_le_sqrt hMB
      _ = P.HM + 1 / P.h := Real.sqrt_sq (by positivity)
  -- (1) the value's bias
  have p1 : |∫ ξ, (psReadF P O fref s w ξ).1 ∂μ - psM P φ fref w| ≤ P.βM := by
    have e : ∀ ξ, (psReadF P O fref s w ξ).1 = Mh ξ + Gᶜ.indicator (fun ξ => -(Mh ξ - P.B)) ξ := fun ξ => by
      by_cases hξ : ξ ∈ G
      · rw [hin ξ hξ, Set.indicator_of_notMem (by simpa using hξ)]
        simp
      · rw [hout ξ hξ, Set.indicator_of_mem (by simpa using hξ)]
        ring
    have hIi : Integrable (Gᶜ.indicator fun ξ => -(Mh ξ - P.B)) μ :=
      ((hMhi.sub (integrable_const _)).neg).indicator hGc
    simp only [e]
    rw [integral_add hMhi hIi, hMhm, add_sub_cancel_left]
    have h := main_abs_integral_indicator_le hGc ((hMhc.sub measurable_const).neg.aestronglyMeasurable)
      (f := fun ξ => -(Mh ξ - P.B)) (by simpa only [neg_sq] using hMBi)
    simp only [neg_sq] at h
    calc _ ≤ _ := h
      _ ≤ (P.HM + 1 / P.h) * √P.δtr := mul_le_mul hsq1 hp0 (Real.sqrt_nonneg _) (by
          have := param_HM_nonneg P hP; positivity)
      _ = P.βM := rfl
  -- (2) the value's second moment
  have p2 : ∫ ξ, ((psReadF P O fref s w ξ).1 - P.B) ^ 2 ∂μ ≤ (P.HM + 1 / P.h) ^ 2 := by
    have e : ∀ ξ, ((psReadF P O fref s w ξ).1 - P.B) ^ 2 = G.indicator (fun ξ => (Mh ξ - P.B) ^ 2) ξ :=
      fun ξ => by
        by_cases hξ : ξ ∈ G
        · rw [hin ξ hξ, Set.indicator_of_mem hξ]
        · rw [hout ξ hξ, Set.indicator_of_notMem hξ]
          ring
    simp only [e]
    exact (main_integral_indicator_le hGm hMBi fun ξ => sq_nonneg _).trans hMB
  -- the gradient read
  set D : E × O.Θ × O.Θ → ℝ := fun ξ => obsPF O y ξ - obsMF O y ξ with hD
  have emh : ∀ ξ, mh ξ = (P.R / P.h) • (D ξ • ξ.1) := fun ξ => by
    simp only [hmh, hD, smul_smul]
  have hmhi : Integrable mh μ := by
    have e : mh = fun ξ => (P.R / P.h) • (D ξ • ξ.1) := funext emh
    rw [e]
    exact hDi.smul (P.R / P.h)
  have hmhm : ∫ ξ, mh ξ ∂μ = psGM P φ w := by
    have e : mh = fun ξ => (P.R / P.h) • (D ξ • ξ.1) := funext emh
    rw [e, integral_smul, hDm]
    rfl
  have hu1 : ∀ u : E, ∀ ξ, ⟪mh ξ, u⟫ = P.R / P.h * (D ξ * ⟪ξ.1, u⟫) := fun u ξ => by
    rw [emh, real_inner_smul_left, real_inner_smul_left]
  have hu2i : ∀ u : E, Integrable (fun ξ => ⟪mh ξ, u⟫ ^ 2) μ := fun u => by
    have e : (fun ξ => ⟪mh ξ, u⟫ ^ 2) = fun ξ => (P.R / P.h) ^ 2 * (D ξ * ⟪ξ.1, u⟫) ^ 2 := by
      funext ξ; rw [hu1]; ring
    rw [e]
    exact ((hDu u).1).const_mul _
  have hu2 : ∀ u : E, ∫ ξ, ⟪mh ξ, u⟫ ^ 2 ∂μ ≤ 15 * P.R ^ 2 * ‖u‖ ^ 2 / P.h ^ 2 := fun u => by
    have e : (fun ξ => ⟪mh ξ, u⟫ ^ 2) = fun ξ => (P.R / P.h) ^ 2 * (D ξ * ⟪ξ.1, u⟫) ^ 2 := by
      funext ξ; rw [hu1]; ring
    rw [e, integral_const_mul]
    have h1 := (hDu u).2
    have he : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
    have hk : 3 * Real.exp 1 * Lφ ^ 2 + 1 / 2 ≤ 15 := by nlinarith [sq_nonneg Lφ]
    have hu0 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    have h2 : ∫ ξ, (D ξ * ⟪ξ.1, u⟫) ^ 2 ∂μ ≤ 15 * ‖u‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right hk hu0)
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (P.R / P.h))
    calc _ ≤ (P.R / P.h) ^ 2 * (15 * ‖u‖ ^ 2) := h3
      _ = 15 * P.R ^ 2 * ‖u‖ ^ 2 / P.h ^ 2 := by field_simp
  -- (3) the gradient's bias
  have p3 : ∀ u : E, |∫ ξ, ⟪(psReadF P O fref s w ξ).2, u⟫ ∂μ - ⟪psGM P φ w, u⟫| ≤
      √15 * P.R * ‖u‖ * √P.δtr / P.h := fun u => by
    have e : ∀ ξ, ⟪(psReadF P O fref s w ξ).2, u⟫ = ⟪mh ξ, u⟫ + Gᶜ.indicator (fun ξ => -⟪mh ξ, u⟫) ξ :=
      fun ξ => by
        by_cases hξ : ξ ∈ G
        · rw [hin ξ hξ, Set.indicator_of_notMem (by simpa using hξ)]
          simp
        · rw [hout ξ hξ, Set.indicator_of_mem (by simpa using hξ)]
          simp
    have hi1 : Integrable (fun ξ => ⟪mh ξ, u⟫) μ := by
      have := hmhi.inner_const (𝕜 := ℝ) u
      exact this
    have hIi : Integrable (Gᶜ.indicator fun ξ => -⟪mh ξ, u⟫) μ := hi1.neg.indicator hGc
    have hm1 : ∫ ξ, ⟪mh ξ, u⟫ ∂μ = ⟪psGM P φ w, u⟫ := by
      have h := integral_inner (𝕜 := ℝ) hmhi u
      calc ∫ ξ, ⟪mh ξ, u⟫ ∂μ = ∫ ξ, ⟪u, mh ξ⟫ ∂μ :=
            integral_congr_ae (ae_of_all _ fun ξ => real_inner_comm _ _)
        _ = ⟪u, ∫ ξ, mh ξ ∂μ⟫ := h
        _ = ⟪psGM P φ w, u⟫ := by rw [hmhm, real_inner_comm]
    simp only [e]
    rw [integral_add hi1 hIi, hm1, add_sub_cancel_left]
    have h := main_abs_integral_indicator_le hGc ((hmhc.inner measurable_const).neg.aestronglyMeasurable)
      (f := fun ξ => -⟪mh ξ, u⟫) (by simpa only [neg_sq] using hu2i u)
    simp only [neg_sq] at h
    have hq : √(∫ ξ, ⟪mh ξ, u⟫ ^ 2 ∂μ) ≤ √15 * P.R * ‖u‖ / P.h := by
      have hnn : 0 ≤ √15 * P.R * ‖u‖ / P.h := by positivity
      calc √(∫ ξ, ⟪mh ξ, u⟫ ^ 2 ∂μ) ≤ √((√15 * P.R * ‖u‖ / P.h) ^ 2) := by
            refine Real.sqrt_le_sqrt ((hu2 u).trans_eq ?_)
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        _ = _ := Real.sqrt_sq hnn
    calc _ ≤ _ := h
      _ ≤ √15 * P.R * ‖u‖ / P.h * √P.δtr := mul_le_mul hq hp0 (Real.sqrt_nonneg _) (by positivity)
      _ = √15 * P.R * ‖u‖ * √P.δtr / P.h := by ring
  -- (5) the gradient's directional second moments
  have p5 : ∀ u : E, ∫ ξ, ⟪(psReadF P O fref s w ξ).2, u⟫ ^ 2 ∂μ ≤ 15 * P.R ^ 2 * ‖u‖ ^ 2 / P.h ^ 2 :=
    fun u => by
      have e : ∀ ξ, ⟪(psReadF P O fref s w ξ).2, u⟫ ^ 2 = G.indicator (fun ξ => ⟪mh ξ, u⟫ ^ 2) ξ := fun ξ => by
        by_cases hξ : ξ ∈ G
        · rw [hin ξ hξ, Set.indicator_of_mem hξ]
        · rw [hout ξ hξ, Set.indicator_of_notMem hξ]
          simp
      simp only [e]
      exact (main_integral_indicator_le hGm (hu2i u) fun ξ => sq_nonneg _).trans (hu2 u)
  -- the almost sure bounds
  have hpt := fun ξ : E × O.Θ × O.Θ => point_spec E P fref s w ξ.1 (obsPF O y ξ) (obsMF O y ξ) hP hB
  -- (4) the trace
  have p4 : ∫ ξ, ‖(psReadF P O fref s w ξ).2‖ ^ 2 ∂μ ≤ 15 * P.d * P.R ^ 2 / P.h ^ 2 := by
    have e : (fun ξ => (psReadF P O fref s w ξ).2) = G.indicator mh := by
      funext ξ
      by_cases hξ : ξ ∈ G
      · rw [hin ξ hξ, Set.indicator_of_mem hξ]
      · rw [hout ξ hξ, Set.indicator_of_notMem hξ]
    have hmeas : AEStronglyMeasurable (fun ξ => (psReadF P O fref s w ξ).2) μ := by
      rw [e]
      exact hmhc.aestronglyMeasurable.indicator hGm
    have hmem : MemLp (fun ξ => (psReadF P O fref s w ξ).2) 2 μ :=
      MemLp.of_bound hmeas _ (ae_of_all _ fun ξ => (hpt ξ).2.1)
    have h := integral_norm_sq_le_finrank_mul (E × O.Θ × O.Θ) μ E (fun ξ => (psReadF P O fref s w ξ).2)
      (15 * P.R ^ 2 / P.h ^ 2) hmem (fun u => by
        calc ∫ ξ, ⟪u, (psReadF P O fref s w ξ).2⟫ ^ 2 ∂μ = ∫ ξ, ⟪(psReadF P O fref s w ξ).2, u⟫ ^ 2 ∂μ :=
              integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; rw [real_inner_comm])
          _ ≤ _ := p5 u
          _ = 15 * P.R ^ 2 / P.h ^ 2 * ‖u‖ ^ 2 := by ring)
    rw [hd] at h
    calc _ ≤ _ := h
      _ = 15 * P.d * P.R ^ 2 / P.h ^ 2 := by ring
  exact ⟨p1, p2, p3, p4, p5, fun ξ => (hpt ξ).1, fun ξ => (hpt ξ).2.1, fun ξ => (hpt ξ).2.2.1,
    fun ξ => (hpt ξ).2.2.2⟩

end BcoDim.Persp.ReadAux
