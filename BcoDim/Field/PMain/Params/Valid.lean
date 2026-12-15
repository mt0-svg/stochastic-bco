/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.PMain.Params.CountValid

/-!
# The point of the run by route PS is valid at every large dimension

`eventually12_validF`: `(psPointAtF D G).Valid` at every large `D`, uniformly in `G` in the middle range. Each field
of `PSPoint.Valid` comes from `Base` and `Absorb` (`PSAtF.Shares.valid`):

* link 1's centre (`rho`): `ρ_v ≤ 1` at a centre of excess at most `G`, by `Main.linkRho_le_one_of` with
  `G (c_η/(C_D C_F)) (2^{100} L₁⁴/(h/2) + 1) ≤ (1 + 1)/(75·10⁸)`, from `G/(h/2) = 80/κ`, `L₁ ≤ 2ℓ` and
  `2^{100}·1280 ℓ⁴ ≤ κ`;
* the reference value: `v_ref = 107/100 ≥ 1 + 25/(4D)`, and `N_ref = ⌈69/h²⌉ ≥ 64 v_ref/h²`;
* the scales and the stage: `Scales`, `Shares`, `stage_regime`; the count: `count_valid`;
* the solve: its standing hypotheses, and its regime by `solveRegime` at `K ≤ D`, `R ≤ D²`,
  `exp(-D^{1/20}) ≤ h` (`eventually12_level_ge`) and `K² ≤ D^{1/10} R²`.

Junk values: `δ₁ = G²/D⁴` and the divisions by `h`, `N_ref` are read at `D ≥ 10⁶`, `G > 0`, `N_ref ≥ 1`.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

open BcoDim.Anchor

namespace PSAtF

variable {D : ℕ} {G : ℝ}

namespace Shares

variable (B : Base D G) (A : Absorb D G)
include B A

/-- Link 1's centre at the point: `ρ_v ≤ 1` whenever `φ(v) - φ(x_o) ≤ G`. -/
theorem rho_coef_le : G * (kStar.ceta / (kStar.CD * kStar.CF) *
    (√kStar.Chor * Real.log (2 * D / (h D G / 2)) ^ 4 / (h D G / 2) + 1)) ≤ 1 := by
  have hG := B.G_pos
  have hκ := B.kap_pos
  have hh := B.h_pos
  have hL := B.L1_le
  have hL0 := B.L1_nonneg
  have hℓ := B.ell_pos
  have hs : √kStar.Chor = 2 ^ 100 := by
    rw [kStar_Chor, show (2 : ℝ) ^ 200 = (2 ^ 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs, kStar_ceta, kStar_CD, kStar_CF]
  have hL1 : Real.log (2 * D / (h D G / 2)) = L1 D G := rfl
  rw [hL1]
  have e : G * (1 / 5 / (15 * 10 ^ 8) * (2 ^ 100 * L1 D G ^ 4 / (h D G / 2) + 1)) =
      (2 ^ 100 * 80 * L1 D G ^ 4 / kap D + G) / (75 * 10 ^ 8) := by
    have : h D G = kap D * G / 40 := rfl
    rw [this]
    field_simp
    ring
  rw [e, div_le_one (by norm_num)]
  have h4 : L1 D G ^ 4 ≤ (2 * ell D G) ^ 4 := pow_le_pow_left₀ hL0 hL 4
  have ha := A.a5
  have hk : (D : ℝ) ^ (1 / 6 : ℝ) = kap D := rfl
  rw [hk] at ha
  have h1 : 2 ^ 100 * 80 * L1 D G ^ 4 / kap D ≤ 1 := by
    rw [div_le_one hκ]
    nlinarith
  have := B.G_le_one
  linarith

/-- The solve's standing hypotheses at the point. -/
theorem solve_valid : (solve D G).Valid := by
  have hh := B.h_pos
  have hh40 := B.h_le
  have hK8 := Scales.eight_le_K B A
  exact
    { d_ge := by
        show 64 ≤ D
        have : (64 : ℝ) ≤ D := le_trans (by norm_num) B.D_ge
        exact_mod_cast this
      K_ge := by show 8 ≤ K D G; exact_mod_cast hK8
      R_ge := Scales.one_le_R B A
      h_pos := hh
      h_le := by show h D G ≤ 1; linarith
      CK_ge := by show (1 : ℝ) ≤ 1; norm_num
      CE_ge := by show (2 : ℝ) ≤ 2; norm_num
      Cm_nonneg := by show (0 : ℝ) ≤ 3 / 2; norm_num
      Cm_lt := by show (3 / 2 : ℝ) < 2; norm_num
      βB_nonneg := by show (0 : ℝ) ≤ 3 / 2; norm_num
      γmax_nonneg := by show (0 : ℝ) ≤ 1; norm_num
      ω_pos := by show (0 : ℝ) < (4 / 10 ^ 6) ^ 2; norm_num
      ω_le := by show ((4 : ℝ) / 10 ^ 6) ^ 2 ≤ 1; norm_num
      b_pos := by show (0 : ℝ) < 1 / 10 ^ 4; norm_num
      b_le := by show (1 : ℝ) / 10 ^ 4 ≤ 1; norm_num
      cρ_pos := by show (0 : ℝ) < (8 / 10 ^ 6) ^ 2; norm_num
      cρ_le := by show ((8 : ℝ) / 10 ^ 6) ^ 2 ≤ 1; norm_num
      cσ_pos := by show (0 : ℝ) < 1; norm_num
      cσ_le := by show (1 : ℝ) ≤ 1; norm_num
      c_pos := by show (0 : ℝ) < 1 / 10 ^ 11; norm_num
      c_le := by show (1 : ℝ) / 10 ^ 11 ≤ 1; norm_num
      Ca_nonneg := by show (0 : ℝ) ≤ 12; norm_num }

/-- **The point is valid**, under `Base` and `Absorb` and the solve's regime at the point. -/
theorem valid (hreg : (solve D G).Regime) : (psPointAtF D G).Valid := by
  have hD := B.D_pos
  have hG := B.G_pos
  have hG1 := B.G_le_one
  have hh := B.h_pos
  have hh40 := B.h_le
  have hκ := B.kap_pos
  have hR := Scales.R_pos B
  have hK0 : (0 : ℝ) ≤ K D G := Nat.cast_nonneg _
  have hs2 : √(2 : ℝ) ≤ 71 / 50 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsh : 1 / kap D * h D G = G / 40 := by
    show 1 / kap D * (kap D * G / 40) = G / 40
    field_simp
  have hNr : 69 / h D G ^ 2 ≤ (⌈69 / h D G ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hNr0 : (0 : ℝ) < (⌈69 / h D G ^ 2⌉₊ : ℝ) := by
    have : 0 < ⌈69 / h D G ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
    exact_mod_cast this
  exact
    { n_pos := B.one_le_Dn
      h_pos := hh
      h_le := by show h D G ≤ 4 / 5; linarith
      δ1_pos := by show 0 < G ^ 2 / (D : ℝ) ^ 4; positivity
      δ1_lt := by
        show G ^ 2 / (D : ℝ) ^ 4 < 1
        have h1 : (1 : ℝ) < (D : ℝ) ^ 4 := one_lt_pow₀ (by linarith [B.D_ge]) (by norm_num)
        rw [div_lt_one (by positivity)]
        nlinarith
      Cw_nonneg := Cw_nonneg
      rho := fun f xo v hΔ => Main.linkRho_le_one_of kStar_valid (by rw [kStar_Chor]; positivity) B.one_le_Dn
        (by positivity : 0 < h D G / 2) (by linarith : h D G / 2 ≤ 1) hG.le (rho_coef_le B A) hΔ
      D1_pos := Scales.D1_pos B
      D1_le := Scales.D1_le_KR B
      KR_le := Scales.KR_le B A
      Nr_pos := Nat.ceil_pos.2 (by positivity)
      vr_ge := by
        show 1 + (5 / 2 * √(2 / (D : ℝ))) ^ 2 / 2 ≤ 107 / 100
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h2 : (2 : ℝ) / D ≤ 1 / 45 := by
          rw [div_le_div_iff₀ hD (by norm_num)]
          linarith [B.D_ge]
        nlinarith
      ref_dev := by
        show 2 * √(107 / 100 / (⌈69 / h D G ^ 2⌉₊ : ℝ)) ≤ h D G / 4
        have hsq : √(107 / 100 / (⌈69 / h D G ^ 2⌉₊ : ℝ)) ≤ h D G / 8 := by
          rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hNr0]
          rw [div_le_iff₀ (by positivity)] at hNr
          nlinarith
        linarith
      stage_reg := stage_regime B A
      stage_n := rfl
      stage_G := rfl
      stage_R := rfl
      stage_CL := rfl
      stage_D := Scales.KR_le B A
      width := le_rfl
      count_valid := count_valid B A
      Jub := by
        show 1 / kap D * h D G + G / 50 ≤ 9 / 200 * G
        rw [hsh]
        linarith
      Jxi0 := by
        show G + 1 / kap D * h D G + G / 50 ≤ 209 / 200 * G
        rw [hsh]
        linarith
      cxi0 := by show 1 + √2 ≤ (121 / 50 : ℝ); linarith
      pst := le_max_left _ _
      bSF := le_rfl
      bU := le_rfl
      eNorm := eNorm_le B A
      B0 := le_rfl
      B1 := le_rfl
      solve_valid := solve_valid B A
      solve_regime := hreg
      cut := psPointAtF.cut D G
      solve_d := rfl
      solve_R := rfl
      solve_h := rfl
      solve_CK := rfl
      K_eq := rfl
      aAb_le := le_rfl
      cs := le_rfl
      Csg := le_rfl
      bp := le_rfl
      blead := le_rfl
      vmax := le_rfl
      Bsv := le_rfl
      rhoF_pos := by
        show 0 < R D G * √(0.02 + 4 * (CJ * (K D G : ℝ) ^ 2))
        have : 0 < √(0.02 + 4 * (CJ * (K D G : ℝ) ^ 2)) := Real.sqrt_pos.2 (by unfold CJ; positivity)
        positivity
      rhoF_ge := le_rfl }

end Shares

end PSAtF

/-- What the field run uses of the parameters: N3's validity, the field stage's failure inside the count's, and the
field regime additions of the stage. -/
structure PSPoint.ValidF (P : PSPoint) : Prop where
  valid : P.Valid
  pstF : P.stage.pstF ≤ P.count.pst
  regF : P.stage.RegimeF

/-- **The field point is valid at every large dimension**, uniformly in `G` in the middle range, given the field
regime additions of the stage there. -/
theorem eventually12_validF (hregF : Eventually12 fun D G => (PSAtF.stage D G).RegimeF) :
    Eventually12 fun D G => (psPointAtF D G).ValidF := by
  obtain ⟨d0, hd0⟩ := solveRegime
  refine ((((PSAtF.eventually12_base.and PSAtF.eventually12_absorb).and eventually12_level_ge).and
    (eventually12_D_ge d0)).and hregF).mono fun D G h => ?_
  obtain ⟨⟨⟨⟨B, A⟩, hlev⟩, hD0⟩, hF⟩ := h
  refine ⟨PSAtF.Shares.valid B A (hd0 (PSAtF.solve D G) (psPointAtF.solveConsts D G)
    (PSAtF.Shares.solve_valid B A) hD0 (PSAtF.Scales.K_le_D B A) (PSAtF.Scales.R_le_sq B A) hlev
    (PSAtF.Scales.K_sq_le B A)), psPointAtF.pstF D G, hF⟩

end BcoDim.PMain
