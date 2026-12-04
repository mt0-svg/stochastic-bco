/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Valid.CountT

@[expose] public section

/-!
# The count's bounds at a small smallness parameter

At `t = 0` the bounds `bud`, `pot` and `cfin` of `CntT` take the values of the limits of `Abs` (`budgetLim`, `potLim`,
`cfinLim`), which lie below their bounds `Emax`, `Pbar` and `cfinBar` by `Abs.LimValid`. The three bounds are
continuous in `t`, so a small positive `t` keeps all three below their bounds (`cntT_exists`).
-/

open Real Filter Topology

namespace BcoDim.Main

theorem tlim_Gamma_zero (A : Abs) : CntT.Γ A 0 = 2 * √A.Emax := by
  unfold CntT.Γ
  ring

theorem tlim_kr_zero : CntT.kr 0 = 8 * √2 := by
  unfold CntT.kr
  ring

theorem tlim_span_zero (A : Abs) : CntT.span A 0 = 0 := by
  unfold CntT.span
  ring

theorem tlim_B_zero (A : Abs) : CntT.B A 0 = 0 := by
  unfold CntT.B
  ring

theorem tlim_sg_zero (A : Abs) : CntT.sg A 0 = 0 := by
  unfold CntT.sg
  ring

theorem tlim_csp_zero (A : Abs) : CntT.csp A 0 = 0 := by
  unfold CntT.csp
  ring

theorem tlim_L_zero (A : Abs) : CntT.L A 0 = A.cσ * √(1 / 2) + A.cσ * A.ellLim / 6 := by
  unfold CntT.L
  rw [show ((1 : ℝ) + 0) / 2 = 1 / 2 by norm_num]
  ring

theorem tlim_pert_zero (A : Abs) : CntT.pert A 0 = A.pertLim := by
  unfold CntT.pert
  rw [tlim_kr_zero, tlim_Gamma_zero]
  unfold Abs.pertLim
  ring

theorem tlim_csign_zero (A : Abs) : CntT.csign A 0 = A.cW + 8 * A.cδ := by
  unfold CntT.csign
  rw [tlim_sg_zero, tlim_csp_zero]
  ring

theorem tlim_Bpi_zero (A : Abs) : CntT.Bpi A 0 = A.cW + 8 * A.cδ + A.pertLim := by
  unfold CntT.Bpi
  rw [tlim_csign_zero, tlim_pert_zero, tlim_B_zero]
  ring

theorem tlim_cLead_zero (A : Abs) : CntT.cLead A 0 = A.cLeadLim := by
  unfold CntT.cLead
  ring

theorem tlim_ellLim_nonneg (A : Abs) (hA : A.Valid) : 0 ≤ A.ellLim := by
  unfold Abs.ellLim
  exact div_nonneg hA.cσ_pos.le (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hA.bsv_pos.le)

theorem tlim_M_zero_le (A : Abs) (hA : A.Valid) : CntT.M A 0 ≤ A.mE2Lim := by
  unfold CntT.M
  rw [tlim_Gamma_zero, tlim_L_zero]
  unfold Abs.mE2Lim
  have h1 : 0 ≤ 2 * √A.Emax := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  nlinarith [mul_nonneg h1 (mul_nonneg hA.cσ_pos.le (tlim_ellLim_nonneg A hA))]

theorem tlim_bud_zero (A : Abs) (hA : A.Valid) : CntT.bud A 0 < A.Emax := by
  have hM := tlim_M_zero_le A hA
  have hb := hA.budget
  unfold Abs.budgetLim at hb
  unfold CntT.bud
  rw [tlim_span_zero, tlim_Bpi_zero]
  linarith

theorem tlim_cpot_zero (A : Abs) (hA : A.Valid) : CntT.cpot A 0 ≤ A.cpotLim := by
  have hM := tlim_M_zero_le A hA
  have e : CntT.cpot A 0 = CntT.Bpi A 0 + 2 * CntT.M A 0 + A.bsv := by
    unfold CntT.cpot
    ring
  rw [e, tlim_Bpi_zero]
  unfold Abs.cpotLim
  linarith

theorem tlim_mu_zero (A : Abs) (hA : A.Valid) : CntT.mu A 0 ≤ A.muLim := by
  have hρ : 0 ≤ A.ρo := by
    unfold Abs.ρo
    exact div_nonneg (mul_nonneg hA.dTest_pos.le hA.C1_pos.le) hA.cp_pos.le
  have hp : 0 ≤ 8 * √2 / (1 + A.ρo) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
  have hin : A.cσ * √(1 / 2) + A.cσ * A.ellLim / 6 ≤ A.cσ * (√(1 / 2) + A.ellLim / 3) := by
    nlinarith [mul_nonneg hA.cσ_pos.le (tlim_ellLim_nonneg A hA)]
  have e : A.muLim = 8 * √2 / (1 + A.ρo) * (A.cσ * (√(1 / 2) + A.ellLim / 3)) := by
    unfold Abs.muLim
    ring
  unfold CntT.mu
  rw [tlim_kr_zero, tlim_L_zero, e]
  exact mul_le_mul_of_nonneg_left hin hp

theorem tlim_pot_zero (A : Abs) (hA : A.Valid) (hL : A.LimValid) : CntT.pot A 0 < A.Pbar := by
  have hk : (8 * √2) ^ 2 = 128 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have e : CntT.pot A 0 = A.startLim + 64 * A.cLeadLim / A.τDen + CntT.mu A 0 + 64 * CntT.cpot A 0 := by
    unfold CntT.pot
    rw [tlim_kr_zero, tlim_cLead_zero, hk]
    ring
  have hpot : A.potLim = A.startLim + 64 * A.cLeadLim / A.τDen + A.muLim + 64 * A.cpotLim := by
    unfold Abs.potLim
    ring
  have hmu := tlim_mu_zero A hA
  have hcp := tlim_cpot_zero A hA
  have hL' := hL.pot
  rw [e]
  linarith

theorem tlim_cout_zero (A : Abs) (hA : A.Valid) : CntT.cout A 0 ≤ A.coutLim := by
  have hmu := tlim_mu_zero A hA
  have hcp := tlim_cpot_zero A hA
  have e : CntT.cout A 0 =
      A.cmpLev + A.gapE + (A.startLim + CntT.mu A 0) / 16 + 2 * A.cLeadLim / A.τDen + CntT.cpot A 0 := by
    unfold CntT.cout
    rw [tlim_cLead_zero]
  rw [e]
  unfold Abs.coutLim
  linarith

theorem tlim_cfin_zero (A : Abs) (hA : A.Valid) (hL : A.LimValid) : CntT.cfin A 0 < A.cfinBar := by
  have hc := tlim_cout_zero A hA
  have hd : (A.gapE + 4 * CntT.cout A 0) / (2 * A.finReg) ≤ (A.gapE + 4 * A.coutLim) / (2 * A.finReg) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith [hA.finReg_pos])
  have e : CntT.cfin A 0 = CntT.cout A 0 + (A.gapE + 4 * CntT.cout A 0) / (2 * A.finReg) + A.finTol := rfl
  have f : A.cfinLim = A.coutLim + (A.gapE + 4 * A.coutLim) / (2 * A.finReg) + A.finTol := rfl
  have hL' := hL.cfin
  rw [e]
  linarith

theorem tlim_bud_cont (A : Abs) : Continuous fun t : ℝ => CntT.bud A t := by
  simp only [CntT.bud, CntT.span, CntT.Bpi, CntT.csign, CntT.sg, CntT.csp, CntT.pert, CntT.Γ, CntT.B, CntT.M,
    CntT.L, CntT.kr, CntT.cg]
  fun_prop

theorem tlim_pot_cont (A : Abs) : Continuous fun t : ℝ => CntT.pot A t := by
  simp only [CntT.pot, CntT.mu, CntT.cLead, CntT.cZB, CntT.cpot, CntT.Bpi, CntT.csign, CntT.sg, CntT.csp,
    CntT.pert, CntT.span, CntT.M, CntT.L, CntT.B, CntT.Γ, CntT.kr, CntT.cg]
  fun_prop

theorem tlim_cfin_cont (A : Abs) : Continuous fun t : ℝ => CntT.cfin A t := by
  simp only [CntT.cfin, CntT.cout, CntT.mu, CntT.cLead, CntT.cZB, CntT.cpot, CntT.Bpi, CntT.csign,
    CntT.sg, CntT.csp, CntT.pert, CntT.span, CntT.M, CntT.L, CntT.B, CntT.Γ, CntT.kr, CntT.cg]
  fun_prop

theorem cntT_exists {A : Abs} (hA : A.Valid) (hL : A.LimValid) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ CntT.bud A t < A.Emax ∧ CntT.pot A t < A.Pbar ∧ CntT.cfin A t < A.cfinBar := by
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), CntT.bud A t < A.Emax :=
    (tlim_bud_cont A).continuousAt.eventually_lt (continuousAt_const : ContinuousAt (fun _ : ℝ => A.Emax) 0)
      (tlim_bud_zero A hA)
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), CntT.pot A t < A.Pbar :=
    (tlim_pot_cont A).continuousAt.eventually_lt (continuousAt_const : ContinuousAt (fun _ : ℝ => A.Pbar) 0)
      (tlim_pot_zero A hA hL)
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), CntT.cfin A t < A.cfinBar :=
    (tlim_cfin_cont A).continuousAt.eventually_lt
      (continuousAt_const : ContinuousAt (fun _ : ℝ => A.cfinBar) 0) (tlim_cfin_zero A hA hL)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_nhdsWithin_of_forall fun t ht => ht
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
  have hb' : ∀ᶠ t in 𝓝[>] (0 : ℝ), CntT.bud A t < A.Emax := Filter.Eventually.filter_mono nhdsWithin_le_nhds hb
  have hc' : ∀ᶠ t in 𝓝[>] (0 : ℝ), CntT.pot A t < A.Pbar := Filter.Eventually.filter_mono nhdsWithin_le_nhds hc
  have hf' : ∀ᶠ t in 𝓝[>] (0 : ℝ), CntT.cfin A t < A.cfinBar :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hf
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t ∧ t ≤ 1 ∧ CntT.bud A t < A.Emax ∧ CntT.pot A t < A.Pbar ∧ CntT.cfin A t < A.cfinBar := by
    filter_upwards [hpos, hle, hb', hc', hf'] with t h1 h2 h3 h4 h5
    exact ⟨h1, h2.le, h3, h4, h5⟩
  obtain ⟨t, ht⟩ := hall.exists
  exact ⟨t, ht⟩

end BcoDim.Main
