/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Item4Inv
public import BcoDim.Field.Stage.Item4Mart

@[expose] public section

/-!
# Item 4 pathwise (Lemma "Item 4 for random losses")

`item4_tail`: on the ledger chain, the four events (some step with `c² > c̄²`, by the deviation bound of the
calibration and Markov; the three exponential supermartingales of the cross term, the chi-square term and
`Σ (X̄ - 1)²`, by `meas_pathMap_ge_le`) each have probability at most `δ`; off their union the invariant and the
collection bound `‖x̄̃ - x̄̂‖²` (`led_out_sq_le`). So the window means of `x̃` and `x̂` differ by more than any `B` with
`B²` above the collection bound with probability at most `4δ`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

variable {P : OctParams} {O : ROracle E} {φ : E → ℝ}

/-- Item 4 pathwise at the level of the step parameters: the four events of the ledger chain cost `4δ`. -/
theorem item4_tail {ℓ : ℝ} (hR : RegimeCore P) (hO : StageOracleF O φ ℓ) {L : ℝ} (hS : StepHyp P φ L)
    {cb mu t cbias δ Bd : ℝ} (hcb : 0 < cb) (ht : 0 ≤ t) (hcbt : 2 * (P.h / 2) * P.ν * (t + cbias) ^ 2 ≤ cb)
    (hm : ∀ z : E, -(4 * cbias) ≤ calMean O φ P.s z)
    (hmu : ∀ q : StState E, ∫ ζ, (calX P O φ q ζ - 1) ^ 2 ∂cinLawF E O P.B0 ≤ mu)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hdev : (nstepsN P : ℝ) * (2 * Real.exp (-16 * P.B0 * t ^ 2)) ≤ δ)
    (hh : 0 ≤ 2 * (P.h / 2) * P.ν) (hBd : 0 ≤ Bd)
    (hbound : 2 * (P.h / 2) * P.ν / (2 * P.TB)⁻¹ * (12 * Module.finrank ℝ E * mu +
        3 / 16 * Module.finrank ℝ E * Real.log (1 / δ) / burnN P) +
        8 * cb * Real.log (1 / δ) / ((2 * P.TB)⁻¹ * burnN P) +
        8 * cb * Real.log (1 / δ) / ((2 * P.TB)⁻¹ ^ 2 * burnN P) ≤ Bd ^ 2) (y : E) :
    (Measure.pi fun _ : Fin (nstepsN P) => cinLawF E O P.B0)
      {ω | Bd < ‖stageOutN P (triPathF P O φ y ω).2.1 - stageOutN P (triPathF P O φ y ω).2.2‖} ≤
        ENNReal.ofReal (4 * δ) := by
  have hφ : Measurable φ := hO.measurable_mean
  have hB : 0 < P.B0 := hS.B0_pos
  have hb : 0 < burnN P := stageN_burn_pos P hR
  have h2a : (2 * P.TB)⁻¹ = P.TB⁻¹ / 2 := by rw [mul_inv]; ring
  have ha0 : 0 < (2 * P.TB)⁻¹ := by rw [h2a]; have := hS.a_pos; positivity
  have ha1 : (2 * P.TB)⁻¹ ≤ 1 / 2 := by rw [h2a]; have := hS.a_le; linarith
  set Lg := Real.log (1 / δ) with hLg
  have hL0 : 0 ≤ Lg := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hexp : Real.exp (-Lg) = δ := by
    rw [hLg, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  set lam := lamI P cb with hlam_def
  have hlam : 0 ≤ lam := by
    have hρ0 : 0 < 1 - (2 * P.TB)⁻¹ := by linarith
    have hr : 0 < 1 - (1 - (2 * P.TB)⁻¹) ^ 2 := by nlinarith
    rw [hlam_def]
    unfold lamI
    positivity
  set μ := Measure.pi fun _ : Fin (nstepsN P) => cinLawF E O P.B0 with hμ
  have hstepM := measurable_ledStep (P := P) (O := O) hφ hS cb lam mu
  set X := fun ω : Fin (nstepsN P) → CInF E P.B0 O.Θ => ledPath P O φ cb lam mu y ω with hX
  -- the four events
  set A1 := {ω : Fin (nstepsN P) → CInF E P.B0 O.Θ | 1 ≤ (X ω).2.1} with hA1
  set A2 := {ω : Fin (nstepsN P) → CInF E P.B0 O.Θ |
    lam * (ledInit y : LState E).2.2.1 + Lg ≤ lam * (X ω).2.2.1} with hA2
  set A3 := {ω : Fin (nstepsN P) → CInF E P.B0 O.Θ |
    1 / (4 * cb) * (ledInit y : LState E).2.2.2.1 + Lg ≤ 1 / (4 * cb) * (X ω).2.2.2.1} with hA3
  set A4 := {ω : Fin (nstepsN P) → CInF E P.B0 O.Θ |
    16 * (ledInit y : LState E).2.2.2.2.1 + Lg ≤ 16 * (X ω).2.2.2.2.1} with hA4
  have hsub : {ω | Bd < ‖stageOutN P (triPathF P O φ y ω).2.1 - stageOutN P (triPathF P O φ y ω).2.2‖} ⊆
      A1 ∪ A2 ∪ A3 ∪ A4 := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
    simp only [hA1, hA2, hA3, hA4, Set.mem_ofPred_eq, not_le] at h1 h2 h3 h4
    have e0 : (ledInit y : LState E).2.2.1 = 0 := rfl
    have e1 : (ledInit y : LState E).2.2.2.1 = 0 := rfl
    have e2 : (ledInit y : LState E).2.2.2.2.1 = 0 := rfl
    rw [e0, mul_zero, zero_add] at h2
    rw [e1, mul_zero, zero_add] at h3
    rw [e2, mul_zero, zero_add] at h4
    have hinv := ledInv_path hR hO hS hcb.le hlam y ω (mu := mu)
    have hk := ledPath_count (P := P) (O := O) (φ := φ) cb lam mu y ω
    have hle := led_out_sq_le hcb hL0 ha0 ha1 hh hb hinv hk h1 h2 h3 h4
    rw [ledPath_fst] at hle
    have hsq : Bd ^ 2 < ‖stageOutN P (triPathF P O φ y ω).2.1 - stageOutN P (triPathF P O φ y ω).2.2‖ ^ 2 :=
      pow_lt_pow_left₀ hω hBd two_ne_zero
    linarith
  -- the count of the truncations, by Markov
  have hμ1 : μ A1 ≤ ENNReal.ofReal δ := by
    have hF : Measurable fun x : LState E => ENNReal.ofReal x.2.1 :=
      ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd)
    have hint := lintegral_pathMap_le_add (ledStep P O φ cb lam mu) (cinLawF E O P.B0) hstepM hF
      (ENNReal.ofReal (2 * Real.exp (-16 * P.B0 * t ^ 2)))
      (fun x => ledStep_bad hO hB hh ht hcbt hm lam mu x) (nstepsN P) (ledInit y)
    have hXm : Measurable fun ω => ENNReal.ofReal (X ω).2.1 := by
      have h : Measurable fun ω : Fin (nstepsN P) → CInF E P.B0 O.Θ => ((ledInit y : LState E), ω) :=
        measurable_const.prodMk measurable_id
      have h2 := hF.comp ((measurable_pathMap (ledStep P O φ cb lam mu) hstepM (nstepsN P)).comp h)
      exact h2
    have hmk := mul_meas_ge_le_lintegral₀ hXm.aemeasurable 1 (μ := μ)
    have hset : A1 = {ω | (1 : ℝ≥0∞) ≤ ENNReal.ofReal (X ω).2.1} := by
      ext ω
      simp only [hA1, Set.mem_ofPred_eq, ENNReal.one_le_ofReal]
    rw [hset]
    rw [one_mul] at hmk
    refine hmk.trans (hint.trans ?_)
    have e0 : ENNReal.ofReal (ledInit y : LState E).2.1 = 0 := by
      show ENNReal.ofReal 0 = 0
      exact ENNReal.ofReal_zero
    rw [e0, zero_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hdev
  -- the three supermartingales
  have hμ2 : μ A2 ≤ ENNReal.ofReal δ := by
    have hA : Measurable fun x : LState E => lam * x.2.2.1 :=
      (measurable_fst.comp (measurable_snd.comp measurable_snd)).const_mul _
    have h := meas_pathMap_ge_le (ledStep P O φ cb lam mu) (cinLawF E O P.B0) hstepM hA
      (fun x => ledStep_cross hO hB hcb.le lam mu x) (nstepsN P) (ledInit y) Lg
    rw [hexp] at h
    exact h
  have hμ3 : μ A3 ≤ ENNReal.ofReal δ := by
    have hA : Measurable fun x : LState E => 1 / (4 * cb) * x.2.2.2.1 :=
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).const_mul _
    have h := meas_pathMap_ge_le (ledStep P O φ cb lam mu) (cinLawF E O P.B0) hstepM hA
      (fun x => ledStep_chi hO hB hcb lam mu x) (nstepsN P) (ledInit y) Lg
    rw [hexp] at h
    exact h
  have hμ4 : μ A4 ≤ ENNReal.ofReal δ := by
    have hA : Measurable fun x : LState E => 16 * x.2.2.2.2.1 :=
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        measurable_snd)))).const_mul _
    have h := meas_pathMap_ge_le (ledStep P O φ cb lam mu) (cinLawF E O P.B0) hstepM hA
      (fun x => ledStep_Y hO hB hmu cb lam x) (nstepsN P) (ledInit y) Lg
    rw [hexp] at h
    exact h
  calc μ {ω | Bd < ‖stageOutN P (triPathF P O φ y ω).2.1 - stageOutN P (triPathF P O φ y ω).2.2‖}
      ≤ μ (A1 ∪ A2 ∪ A3 ∪ A4) := measure_mono hsub
    _ ≤ μ A1 + μ A2 + μ A3 + μ A4 :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ :=
        add_le_add (add_le_add (add_le_add hμ1 hμ2) hμ3) hμ4
    _ = ENNReal.ofReal (4 * δ) := by
        rw [← ENNReal.ofReal_add hδ0.le hδ0.le, ← ENNReal.ofReal_add (by positivity) hδ0.le,
          ← ENNReal.ofReal_add (by positivity) hδ0.le]
        ring_nf

end

end BcoDim.Stage.N3
