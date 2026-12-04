/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Params
public import BcoDim.Count.Weights

@[expose] public section

/-!
# The count's constants as the induction reads them

Identities and inequalities between the constants of `CountParams` (Spec/Params) in the forms that the induction of
the count (Spec/Induction) feeds to `EnergyPathSpec`, `PotPathSpec`, `SignSumsSpec`, `LeadSumSpec` and `OutputSpec`:
`κ_f/λ' = τ₀/(C_B h)`, the per-stage span term summed, the budget and the upper sums' constant, `X_max`, the sign
sums' constant, the lead's constant, the bound of the weight, the closing inequality of the potential, and the signs of
the constants.
-/

open Real

namespace BcoDim.CountParams

variable {C : CountParams}

private lemma indAlg_n_pos (hP : C.toPeelParams.Valid) : (0 : ℝ) < C.n := by
  have h : 0 < C.n := by have := hP.pos_n; omega
  exact Nat.cast_pos.mpr h

private lemma indAlg_K_one (hP : C.toPeelParams.Valid) : (1 : ℝ) ≤ C.K := by
  exact_mod_cast hP.K_pos

private lemma indAlg_lam_pos (hP : C.toPeelParams.Valid) : 0 < C.lam := by
  unfold PeelParams.lam
  exact div_pos (mul_pos (mul_pos hP.Ap_pos (indAlg_n_pos hP)) hP.CB_pos) hP.τ0_pos

private lemma indAlg_κf_pos (hP : C.toPeelParams.Valid) : 0 < C.κf := by
  unfold PeelParams.κf
  exact div_pos (mul_pos hP.Ap_pos (indAlg_n_pos hP)) hP.h_pos

private lemma indAlg_ε_pos (hP : C.toPeelParams.Valid) : 0 < C.ε :=
  lt_of_lt_of_le (by positivity) hP.ε_ge

private lemma indAlg_γa_pos (hP : C.toPeelParams.Valid) : 0 < C.γa := by
  unfold CountParams.γa
  exact div_pos (pow_pos hP.R0_pos 2) (mul_pos two_pos hP.pos_G)

private lemma indAlg_cut2_pos (hP : C.toPeelParams.Valid) (hC : C.Valid) : 0 < C.cut2 := by
  by_contra h
  have h' : C.cut2 ≤ 0 := not_lt.mp h
  nlinarith [hC.noise_cut, hP.pos_G, hP.τ0_pos]

theorem κf_div_lam (hP : C.toPeelParams.Valid) : C.κf / C.lam = C.τ0 / (C.CB * C.h) := by
  have hA : C.Ap ≠ 0 := hP.Ap_pos.ne'
  have hn : (C.n : ℝ) ≠ 0 := (indAlg_n_pos hP).ne'
  have hCB : C.CB ≠ 0 := hP.CB_pos.ne'
  have hh : C.h ≠ 0 := hP.h_pos.ne'
  have ht : C.τ0 ≠ 0 := hP.τ0_pos.ne'
  unfold PeelParams.κf PeelParams.lam
  field_simp

theorem cmax_eq (hP : C.toPeelParams.Valid) : C.cmax = C.κf / C.lam * (C.clip * C.η) := by
  rw [κf_div_lam hP]
  rfl

theorem wB_eq (hP : C.toPeelParams.Valid) : C.wB = 2 * √C.Emax * C.G / C.R0 + 2 * (C.eN + C.t0star) := by
  have hG : C.G ≠ 0 := hP.pos_G.ne'
  have hR : C.R0 ≠ 0 := hP.R0_pos.ne'
  unfold CountParams.wB CountParams.ΓB
  field_simp
  ring

theorem K_mul_spanStep :
    C.K * (C.R0 / C.D * (2 * C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D))) = C.spanE := by
  unfold CountParams.spanE CountParams.kr
  ring

theorem cZB_eq : C.E0 + C.spanE + C.mς + C.bς = C.cZB := by
  unfold CountParams.mς CountParams.bς CountParams.cZB CountParams.pert CountParams.kr
  ring

theorem budget_le (hC : C.Valid) : C.E0 + C.spanE + C.csign + C.mς + C.bς ≤ C.Emax := by
  have h := hC.budget
  have e : C.E0 + C.spanE + C.csign + C.mς + C.bς = C.E0 + C.spanE + C.Bpi + C.mE2 := by
    unfold CountParams.mς CountParams.bς CountParams.Bpi CountParams.pert CountParams.kr
    ring
  rw [e]
  exact h

theorem Xmax_eq (hP : C.toPeelParams.Valid) :
    2 * (4 * C.Emax * C.G / C.γa) + 2 * (C.bς * C.G / C.γa) = C.Xmax := by
  have hG : C.G ≠ 0 := hP.pos_G.ne'
  have hR : C.R0 ≠ 0 := hP.R0_pos.ne'
  have hD : C.D ≠ 0 := hP.D_pos.ne'
  unfold CountParams.γa CountParams.bς CountParams.kr CountParams.Xmax
  field_simp
  ring

theorem csign_eq (hP : C.toPeelParams.Valid) :
    C.γa * C.K * (2 * C.bF * C.G / C.lam)
      + C.γa * (1 + C.ρ) * (C.κf / C.lam * (C.clip * C.η)) * (√(C.K * C.Xmax) + C.amax + C.t0star)
      + C.γa * C.K * (((2 * (C.κf / C.lam) * C.δt) ^ 2 + ((C.bF + C.bS) * C.G / C.D) ^ 2) / C.ε) =
    C.csign * C.G := by
  have hG : C.G ≠ 0 := hP.pos_G.ne'
  have hε : C.ε ≠ 0 := (indAlg_ε_pos hP).ne'
  have hlam : C.lam ≠ 0 := (indAlg_lam_pos hP).ne'
  have hD : C.D ≠ 0 := hP.D_pos.ne'
  unfold CountParams.csign CountParams.cnoise CountParams.sg CountParams.ctilt CountParams.csp
  rw [cmax_eq hP]
  field_simp
  ring

theorem lead_eq (hP : C.toPeelParams.Valid) :
    2 * C.lam * (C.cZB * C.G / C.γa)
      + C.K * (2 * (2 * C.bF * C.G) + C.κf / C.lam * (2 * (C.lo * (C.C1 * C.h)) + C.leadAdd)
        + 2 * C.cmax * C.pOff + C.lam * C.cmax ^ 2 / C.ε + C.ε * C.pOff ^ 2 / (4 * C.lam)
        + C.lam * ((C.bF + C.bS) * C.G / C.D) ^ 2 / C.ε) =
    C.cLead * C.τ0 * C.K := by
  have hG : C.G ≠ 0 := hP.pos_G.ne'
  have hε : C.ε ≠ 0 := (indAlg_ε_pos hP).ne'
  have hlam : C.lam ≠ 0 := (indAlg_lam_pos hP).ne'
  have hD : C.D ≠ 0 := hP.D_pos.ne'
  have hτ : C.τ0 ≠ 0 := hP.τ0_pos.ne'
  have hγ : C.γa ≠ 0 := (indAlg_γa_pos hP).ne'
  have hK : (C.K : ℝ) ≠ 0 := by
    have := indAlg_K_one hP
    intro h
    linarith
  unfold CountParams.cLead CountParams.leadAdd
  field_simp
  ring

/-- The signs of the constants that the induction reads. -/
theorem consts_nonneg (hP : C.toPeelParams.Valid) (hC : C.Valid) :
    0 < C.γa ∧ 0 < C.lam ∧ 0 < C.κf ∧ 0 < C.ε ∧ 0 ≤ C.ρ ∧ 0 ≤ C.cmax ∧ 0 ≤ C.t0star ∧ 0 ≤ C.ΓB ∧ 0 ≤ C.wB ∧
      0 ≤ C.rς ∧ 0 ≤ C.Xmax ∧ 0 ≤ C.csign ∧ 0 ≤ C.mE2 ∧ 0 ≤ C.mς ∧ 0 ≤ C.bς ∧ 0 ≤ C.bu ∧ 0 ≤ C.mu ∧
      0 ≤ C.spanE ∧ 0 ≤ C.cZB ∧ 0 ≤ C.leadAdd ∧ 0 ≤ C.pOff ∧ 0 ≤ C.cLead ∧ 0 ≤ C.cpot C.Pbar ∧ 0 < C.kr ∧
      0 < C.Alo := by
  have hG : 0 < C.G := hP.pos_G
  have hR : 0 < C.R0 := hP.R0_pos
  have hD : 0 < C.D := hP.D_pos
  have hτ : 0 < C.τ0 := hP.τ0_pos
  have hh : 0 < C.h := hP.h_pos
  have hCB : 0 < C.CB := hP.CB_pos
  have hCb : 0 < C.Cb := hP.Cb_pos
  have hη : 0 < C.η := hP.η_pos
  have hbF : 0 < C.bF := hP.bF_pos
  have hD1 : 0 < C.D1 := hC.D1_pos
  have hbS : 0 ≤ C.bS := hC.bS_nonneg
  have heN : 0 ≤ C.eN := hC.eN_nonneg
  have hEmax : 0 < C.Emax := hC.Emax_pos
  have hE0 : 0 < C.E0 := hC.E0_pos
  have hσ : 0 < C.σh := hC.σh_pos
  have hbsv : 0 < C.bsv := hC.bsv_pos
  have hℓB : 0 ≤ C.ℓB := hC.ℓB_nonneg
  have hpv : 0 ≤ C.pv := hC.pv_nonneg
  have hδc : 0 < C.δc := hC.δc_pos
  have hδ1 : C.δc ≤ 1 := hC.δc_le
  have hcmp : 0 < C.cmpLev := hC.cmpLev_pos
  have hPbar : 0 < C.Pbar := hC.Pbar_pos
  have hρo : 0 ≤ C.ρo := hC.ρo_nonneg
  have hC1 : 0 ≤ C.C1 := hC.C1_nonneg
  have hlo : 0 ≤ C.lo := hC.lo_nonneg
  have hclip : 0 ≤ C.clip := hC.clip_nonneg
  have habort : 0 ≤ C.abortS := hC.abortS_nonneg
  have hgap : 0 < C.gapE := hC.gapE_pos
  have hK1 : (1 : ℝ) ≤ C.K := indAlg_K_one hP
  have hKpos : (0 : ℝ) < C.K := by linarith
  have hγ : 0 < C.γa := indAlg_γa_pos hP
  have hlam : 0 < C.lam := indAlg_lam_pos hP
  have hκ : 0 < C.κf := indAlg_κf_pos hP
  have hε : 0 < C.ε := indAlg_ε_pos hP
  have hcut : 0 < C.cut2 := indAlg_cut2_pos hP hC
  have hρ : 0 ≤ C.ρ := by
    unfold PeelParams.ρ
    positivity
  have hcm : 0 ≤ C.cmax := by
    unfold PeelParams.cmax
    positivity
  have ht0 : 0 ≤ C.t0star := by
    unfold PeelParams.t0star
    positivity
  have ham : 0 ≤ C.amax := by
    unfold PeelParams.amax
    positivity
  have hlamδ : 0 ≤ C.lamδ := by
    unfold CountParams.lamδ
    apply Real.log_nonneg
    rw [le_div_iff₀ hδc]
    linarith
  have hℓV : 0 ≤ C.ℓV := by
    unfold CountParams.ℓV
    positivity
  have hω : 1 ≤ C.omg := by
    unfold CountParams.omg
    have : 0 ≤ C.K * C.bsv ^ 2 * C.R0 ^ 2 / (C.σh ^ 2 * C.D ^ 2) := by positivity
    linarith
  have hω0 : 0 ≤ C.omg := by linarith
  have hβ : 0 ≤ C.βB := by
    unfold CountParams.βB
    positivity
  have hkr : 0 < C.kr := by
    unfold CountParams.kr
    positivity
  have hXmax : 0 ≤ C.Xmax := by
    unfold CountParams.Xmax
    positivity
  have hΓB : 0 ≤ C.ΓB := by
    unfold CountParams.ΓB
    positivity
  have hwB : 0 ≤ C.wB := by
    unfold CountParams.wB
    positivity
  have hrς : 0 ≤ C.rς := by
    unfold CountParams.rς
    positivity
  have hmLev : 0 ≤ C.mLev := by
    unfold CountParams.mLev
    positivity
  have hmE2 : 0 ≤ C.mE2 := by
    unfold CountParams.mE2
    positivity
  have hspanE : 0 ≤ C.spanE := by
    unfold CountParams.spanE
    positivity
  have hpert : 0 ≤ C.pert := by
    unfold CountParams.pert
    positivity
  have hcnoise : 0 ≤ C.cnoise := by
    unfold CountParams.cnoise
    positivity
  have hsg : 0 ≤ C.sg := by
    unfold CountParams.sg
    positivity
  have hctilt : 0 ≤ C.ctilt := by
    unfold CountParams.ctilt
    positivity
  have hcsp : 0 ≤ C.csp := by
    unfold CountParams.csp
    positivity
  have hcsign : 0 ≤ C.csign := by
    unfold CountParams.csign
    positivity
  have hmς : 0 ≤ C.mς := by
    unfold CountParams.mς
    positivity
  have hbς : 0 ≤ C.bς := by
    unfold CountParams.bς
    positivity
  have hbu : 0 ≤ C.bu := by
    unfold CountParams.bu
    positivity
  have hmu : 0 ≤ C.mu := by
    unfold CountParams.mu
    positivity
  have hcZB : 0 ≤ C.cZB := by
    unfold CountParams.cZB
    positivity
  have hleadAdd : 0 ≤ C.leadAdd := by
    unfold CountParams.leadAdd
    positivity
  have hpOff : 0 ≤ C.pOff := by
    unfold CountParams.pOff
    positivity
  have hcLead : 0 ≤ C.cLead := by
    unfold CountParams.cLead
    positivity
  have hBpi : 0 ≤ C.Bpi := by
    unfold CountParams.Bpi
    positivity
  have hcpot : 0 ≤ C.cpot C.Pbar := by
    unfold CountParams.cpot
    positivity
  have hAlo : 0 < C.Alo := by
    unfold CountParams.Alo
    positivity
  exact ⟨hγ, hlam, hκ, hε, hρ, hcm, ht0, hΓB, hwB, hrς, hXmax, hcsign, hmE2, hmς, hbς, hbu, hmu, hspanE, hcZB,
    hleadAdd, hpOff, hcLead, hcpot, hkr, hAlo⟩

private lemma indAlg_mul_bound {A X G c : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hX : X ≤ c) :
    A * X * G ≤ A * c * G :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hA) hG

/-- The closing inequality of the potential (`PotPathSpec`) from `CountParams.Valid.pot`, for `k ≤ K` stages and a
start `p₀ ≤ P₀`. -/
theorem pot_close (hP : C.toPeelParams.Valid) (hC : C.Valid) {k : ℕ} (hk : k ≤ C.K)
    {p₀ : ℝ} (hp₀ : p₀ ≤ C.P0) :
    p₀ + Count.wA C.γa C.K * (k * (C.R0 / C.D * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D))) + C.csign + C.mς
        + C.bς + (C.bF + C.bS * (1 + √(2 * C.Pbar + C.uLev * C.kr ^ 2))) + C.bu) * C.G
      + Count.wa C.γa C.K * (C.cLead * C.τ0 * C.K) + C.mu * C.D ^ 2 ≤ C.Pbar * C.D ^ 2 := by
  obtain ⟨hγ, -, -, -, -, -, -, -, -, -, -, -, hmE2, -, -, -, -, -, -, -, -, hcL, hcpot, hkr, -⟩ :=
    consts_nonneg hP hC
  have hG : 0 < C.G := hP.pos_G
  have hD : 0 < C.D := hP.D_pos
  have hG' : C.G ≠ 0 := hG.ne'
  have hD' : C.D ≠ 0 := hD.ne'
  have hK1 : (1 : ℝ) ≤ C.K := indAlg_K_one hP
  have hkK : (k : ℝ) ≤ C.K := Nat.cast_le.mpr hk
  have hsps0 : 0 ≤ C.R0 / C.D * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D)) := by
    have := hP.R0_pos
    have := hC.bS_nonneg
    positivity
  have hks : (k : ℝ) * (C.R0 / C.D * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D)))
      ≤ C.kr * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D)) := by
    calc (k : ℝ) * (C.R0 / C.D * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D)))
        ≤ (C.K : ℝ) * (C.R0 / C.D * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D))) :=
          mul_le_mul_of_nonneg_right hkK hsps0
      _ = C.kr * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D)) := by
          unfold CountParams.kr
          ring
  have hsum : C.csign + C.mς + C.bς = C.Bpi + C.mE2 := by
    unfold CountParams.mς CountParams.bς CountParams.Bpi CountParams.pert CountParams.kr
    ring
  have hbu : C.bu ≤ C.bsv := by
    unfold CountParams.bu
    rw [div_le_iff₀ hD]
    exact mul_le_mul_of_nonneg_left hC.D1_le hC.bsv_pos.le
  have hX : (k : ℝ) * (C.R0 / C.D * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D))) + C.csign + C.mς
      + C.bς + (C.bF + C.bS * (1 + √(2 * C.Pbar + C.uLev * C.kr ^ 2))) + C.bu ≤ C.cpot C.Pbar := by
    unfold CountParams.cpot
    linarith [hks, hsum, hbu, hmE2]
  have hA0 : 0 ≤ Count.wA C.γa C.K := Count.wA_nonneg hγ _
  have hA1 : Count.wA C.γa C.K ≤ C.γa * (C.K : ℝ) ^ 2 := (Count.wA_le_and_wa_le hγ C.K).1
  have ha1 : Count.wa C.γa C.K ≤ C.γa * (C.K : ℝ) := (Count.wA_le_and_wa_le hγ C.K).2
  have h1 := indAlg_mul_bound hA0 hG.le hX
  have h2 : Count.wA C.γa C.K * C.cpot C.Pbar * C.G ≤ C.γa * (C.K : ℝ) ^ 2 * C.cpot C.Pbar * C.G :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA1 hcpot) hG.le
  have hId1 : C.γa * (C.K : ℝ) ^ 2 * C.G = C.kr ^ 2 / 2 * C.D ^ 2 := by
    unfold CountParams.γa CountParams.kr
    field_simp
  have h3 : C.γa * (C.K : ℝ) ^ 2 * C.cpot C.Pbar * C.G = C.kr ^ 2 / 2 * C.D ^ 2 * C.cpot C.Pbar := by
    rw [← hId1]
    ring
  have hY0 : 0 ≤ C.cLead * C.τ0 * C.K := by
    have := hP.τ0_pos
    positivity
  have h4 : Count.wa C.γa C.K * (C.cLead * C.τ0 * C.K) ≤ C.γa * (C.K : ℝ) * (C.cLead * C.τ0 * C.K) :=
    mul_le_mul_of_nonneg_right ha1 hY0
  have hId2 : C.γa * (C.K : ℝ) * (C.cLead * C.τ0 * C.K) = C.cℓ * C.D ^ 2 := by
    unfold CountParams.cℓ
    field_simp
  have h5 : (C.P0 / C.D ^ 2 + C.cℓ + C.mu + C.kr ^ 2 / 2 * C.cpot C.Pbar) * C.D ^ 2 ≤ C.Pbar * C.D ^ 2 :=
    mul_le_mul_of_nonneg_right hC.pot (by positivity)
  have h6 : C.P0 / C.D ^ 2 * C.D ^ 2 = C.P0 := div_mul_cancel₀ _ (pow_ne_zero 2 hD')
  linarith [h1, h2, h3, h4, hId2, h5, h6, hp₀]

end BcoDim.CountParams
