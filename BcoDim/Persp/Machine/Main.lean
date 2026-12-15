/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Machine.Meas
public import BcoDim.Persp.Machine.Bill
public import BcoDim.Persp.Levels
public import BcoDim.Persp.Seed

/-!
# The machine of Theorem "The solve"

`svM`: the machine that keeps its history (`histM`) with the seed law `psSeedLaw`, the plays `svPlay`, the halting
set `svHalt` and the output `svOut`, within `6 N_{j₁}` plays (the three runs have lengths at most `N_{j₁}`, since
`N_j` is nondecreasing and every level is at most `j₁`).

`psMachine_spec_of : PSProjMeasSpec → PSMachineSpec`. Against the frame oracle `φ` and the noise `z`, the decoded
history `decHist` is the machine's history and its first round in the halting set is `6 max_r T_r` (Bill.lean); so
the output is `psHat` and the bill `psBillHat` on every seed whose level lies in `(j₀, j₁]`, that is almost surely
under the seed law. The projection's measurability (`PSProjMeasSpec`) makes the machine's step measurable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp.MachineAux

/-- The level law `π` is a probability measure in the regime. -/
theorem psJLaw_isProb (P : PSParams) (hR : P.Regime) : IsProbabilityMeasure (psJLaw P) := by
  constructor
  unfold psJLaw
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => psSeed_aux_piJ_nonneg P hR j, psLevels_aux_pi_sum P hR,
    ENNReal.ofReal_one]

instance shift_isProb : IsProbabilityMeasure ((3 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 3)) := by
  constructor
  rw [smul_apply, Measure.count_univ, smul_eq_mul]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  norm_num [ENNReal.inv_mul_cancel]

/-- The seed law is a probability measure in the regime. -/
theorem psSeedLaw_isProb (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (P : PSParams) (hR : P.Regime) :
    IsProbabilityMeasure (psSeedLaw (E := E) P) := by
  have := psJLaw_isProb P hR
  unfold psSeedLaw
  infer_instance

/-- Almost surely under the seed law and the noise, the level lies in `(j₀, j₁]`. -/
theorem ae_level (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (P : PSParams) (N : NoiseSeq) :
    ∀ᵐ p ∂(psSeedLaw (E := E) P).prod (noiseOf N), p.1.1 ∈ Finset.Ioc P.j0 P.j1 := by
  rw [ae_iff]
  have hS : MeasurableSet {p : (ℕ × Fin 3 × (ℕ → E)) × (ℕ → ℝ) | ¬ p.1.1 ∈ Finset.Ioc P.j0 P.j1} :=
    (measurable_fst.comp measurable_fst) (MeasurableSet.of_discrete (s := {j : ℕ | ¬ j ∈ Finset.Ioc P.j0 P.j1}))
  rw [← lintegral_indicator_one hS, psSeed_lintegral E P N _ (measurable_one.indicator hS)]
  refine Finset.sum_eq_zero fun j hj => ?_
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ ?_)
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun q => ?_)
  exact Set.indicator_of_notMem (fun h : ¬ j ∈ Finset.Ioc P.j0 P.j1 => h hj) _

/-- Every run of the schedule has length at most `N_{j₁}`. -/
theorem nst_svLev_le (P : PSParams) (hV : P.Valid) (hR : P.Regime) (J : ℕ) (u r : Fin 3) :
    P.Nst (svLev P J u r) ≤ P.Nst P.j1 := by
  have hmono := (psPlays P hV hR).1
  have hj := hR.j_lt
  apply hmono
  unfold svLev psLev
  split_ifs <;> omega

section Machine

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] in
/-- Every state of round `6 N_{j₁}` is halted. -/
theorem svHalt_bound (P : PSParams) (hV : P.Valid) (hR : P.Regime) :
    ∀ s : HState (PSIn E F) (Seed E), s.1 = 6 * P.Nst P.j1 → s ∈ svHalt P := by
  intro s hs
  refine ⟨by omega, fun r h => ?_⟩
  have h1 := h.1
  rw [show s.1 / 6 = P.Nst P.j1 by omega] at h1
  exact absurd (nst_svLev_le P hV hR _ _ r) (not_le.2 h1)

/-- The machine of Theorem "The solve". -/
noncomputable def svM (P : PSParams) (hV : P.Valid) (hR : P.Regime) (hproj : PSProjMeasSpec) :
    Machine E (PSIn E F) E :=
  have := psSeedLaw_isProb E P hR
  histM (psSeedLaw P) (6 * P.Nst P.j1) (measurable_svPlay P hproj hV) (measurableSet_svHalt P hproj hV)
    (svHalt_bound P hV hR) (measurable_svOut P hproj hV)

variable (P : PSParams) (hV : P.Valid) (hR : P.Regime) (hproj : PSProjMeasSpec) (φ : E → ℝ) (i : PSIn E F)
  (ω : Seed E) (z : ℕ → ℝ)

theorem svM_bound : (svM (E := E) (F := F) P hV hR hproj).bound = 6 * P.Nst P.j1 := rfl

theorem svM_mu : (svM (E := E) (F := F) P hV hR hproj).μ = psSeedLaw P := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] in
include hV hR in
theorem haltN_le_bound : 6 * haltN P φ i ω z ≤ 6 * P.Nst P.j1 :=
  Nat.mul_le_mul_left 6 (haltN_le P φ i ω z fun r => nst_svLev_le P hV hR _ _ r)

/-- The output of the machine on the seed `ω` and the noise `z` is the output at the halting round. -/
theorem svM_out_final :
    (svM P hV hR hproj).out ((svM P hV hR hproj).final φ ((svM P hV hR hproj).init i ω) z) =
      svOut P ((6 * haltN P φ i ω z, ((i, ω), trunc (6 * haltN P φ i ω z) (decHist P φ i ω z))) :
        HState (PSIn E F) (Seed E)) := by
  have := psSeedLaw_isProb E P hR
  have h := histM_final (psSeedLaw P) (6 * P.Nst P.j1) (measurable_svPlay P hproj hV)
    (measurableSet_svHalt P hproj hV) (svHalt_bound P hV hR) (measurable_svOut P hproj hV)
    (ℓ := φ) (i := i) (ω := ω) (z := z) (H := decHist P φ i ω z) (fun t => decHist_eq P φ i ω z t)
    (haltN_le_bound P hV hR φ i ω z) (halt_at P φ i ω z) (not_halt_before P φ i ω z)
  show svOut P ((svM P hV hR hproj).final φ ((svM P hV hR hproj).init i ω) z) = _
  rw [← h]
  rfl

/-- The bill of the machine on the seed `ω` and the noise `z` is the bill of the plays before the halting round. -/
theorem svM_cost (b : E → ℝ≥0∞) :
    (svM P hV hR hproj).cost φ b ((svM P hV hR hproj).init i ω) z =
      ∑ t ∈ Finset.range (6 * haltN P φ i ω z), b (svPlay P t ((i, ω), trunc t (decHist P φ i ω z))) := by
  have := psSeedLaw_isProb E P hR
  have h := histM_cost (psSeedLaw P) (6 * P.Nst P.j1) (measurable_svPlay P hproj hV)
    (measurableSet_svHalt P hproj hV) (svHalt_bound P hV hR) (measurable_svOut P hproj hV)
    (ℓ := φ) (b := b) (i := i) (ω := ω) (z := z) (H := decHist P φ i ω z) (fun t => decHist_eq P φ i ω z t)
    (haltN_le_bound P hV hR φ i ω z) (halt_at P φ i ω z) (not_halt_before P φ i ω z)
  exact h

end Machine

end BcoDim.Persp.MachineAux

namespace BcoDim.Persp

open MachineAux

/-- **The machine of Theorem "The solve"**, from the measurability of the run's projection: at most `6 N_{j₁}` plays on every
path; against the frame oracle under the noise laws `N`, its output has the law of the decoded output and its expected
bill is the mean of the decoded bill. -/
theorem psMachine_spec_of (hproj : PSProjMeasSpec) : PSMachineSpec := by
  intro E F _ _ _ _ _ _ _ _ _ _ P hV hR
  refine ⟨svM P hV hR hproj, (svM_bound P hV hR hproj).le, fun φ b i N _ _ => ⟨?_, ?_⟩⟩
  · unfold Machine.olawN Machine.PN
    rw [svM_mu]
    refine Measure.map_congr ?_
    filter_upwards [ae_level E P N] with p hp
    exact (svM_out_final P hV hR hproj φ i p.1 p.2).trans
      (svOut_final P φ i p.1 p.2 (Finset.mem_Ioc.1 hp).2)
  · unfold Machine.ecostN Machine.PN
    rw [svM_mu]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_level E P N] with p hp
    exact (svM_cost P hV hR hproj φ i p.1 p.2 b).trans
      (bill_final P φ i p.1 p.2 (Finset.mem_Ioc.1 hp).2 b)

end BcoDim.Persp
