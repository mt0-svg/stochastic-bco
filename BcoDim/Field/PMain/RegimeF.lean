/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.PMain.Params.Fail
public import BcoDim.Field.PMain.Params.StageReg
public import BcoDim.Field.Stage.Regime

/-!
# The regime addition of the field stage at the point, at every large dimension

`eventually12_regimeF`: the stage of the point, `PSAtF.stage D G`, meets the regime addition of the field stage
(`StageParams.RegimeF`: item 4 pathwise at most `b₄`) at every large `D`, uniformly in `G` in the middle range. It
goes through `StageParams.regimeF_of` (BcoDim/Field/Stage/Regime.lean), under `Base` and `Absorb`:

* the bias of the calibration is `c_b = 25/(D κ²) ≤ 25/D`, so `3 B₀ c_b² ≤ 1875/D ≤ 1/8`;
* the burn-in steps `b = M ⌈2 T_B⌉` with `T_B = R² C₀ κ²/G² ≥ D` have `2 M T_B ≤ b ≤ 3 M T_B`; with `M ≤ D³/4`,
  `R ≤ D²`, `C₀ ≤ D/4` and `κ² ≤ D`, `4 b D² ≤ (2D/G)¹¹`, so `log(4b/δ') ≤ 11 ℓ ≤ 11 D/100`, the deviation
  threshold is `t ≤ 1/10` and `τ = t + c_b ≤ 1/8`;
* `L = log(1/δ') = 2 log D ≤ 2M`, so `B₀ L/b ≤ 1` and `4 T_B L/b ≤ 4`: the terms in `L/b` are at most
  `3/64 + 6 τ² ≤ 9/64 ≤ 1/2` (`hlog_gen`).

Junk values: none; `log(4b/δ')` is read at `b ≥ 1` and `δ' = D^{-2}`, `D ≥ 10⁶`, and the divisions by `b`, `D`,
`G` are true ones under `Base`.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

namespace PSAtF

namespace RegimeFAux

/-- The terms in `L/b` of the field regime from `1 ≤ D ≤ T_B`, `L ≤ 2M`, `2 M T_B ≤ b` and `0 ≤ τ² ≤ 1/64`. -/
theorem hlog_gen {D L b M TB t : ℝ} (hD : 1 ≤ D) (hM : 0 < M) (hTB : D ≤ TB) (hL : L ≤ 2 * M)
    (hb : 2 * M * TB ≤ b) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 64) :
    D * L / b * (3 / 64 + (2 + 4 * TB) * t / D) ≤ 1 / 2 := by
  have hD0 : 0 < D := by linarith
  have hTB0 : 0 < TB := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have e : D * L / b * (3 / 64 + (2 + 4 * TB) * t / D) = (3 / 64 * (D * L) + L * (2 + 4 * TB) * t) / b := by
    field_simp
  rw [e, div_le_iff₀ hb0]
  have hMD : 2 * M * D ≤ 2 * M * TB := mul_le_mul_of_nonneg_left hTB (by linarith)
  have hDL : D * L ≤ D * (2 * M) := mul_le_mul_of_nonneg_left hL hD0.le
  have h1 : D * L ≤ b := by linarith
  have hM2 : 2 * M ≤ 2 * M * D := le_mul_of_one_le_right (by linarith) hD
  have hLT : L * (2 + 4 * TB) ≤ 2 * M * (2 + 4 * TB) := mul_le_mul_of_nonneg_right hL (by linarith)
  have h2 : L * (2 + 4 * TB) ≤ 6 * b := by linarith
  have h3 : L * (2 + 4 * TB) * t ≤ 6 * b * (1 / 64) :=
    mul_le_mul h2 ht ht0 (by linarith)
  linarith

variable {D : ℕ} {G : ℝ}

/-- `100 ℓ ≤ D`, from the absorption `100 A_R c_D ℓ⁸ ≤ D`. -/
theorem ell_le_D (B : Base D G) (A : Absorb D G) : 100 * ell D G ≤ D := by
  have h8 : ell D G ≤ ell D G ^ 8 := le_self_pow₀ (le_trans (by norm_num) B.ell_ge) (by norm_num)
  have hARcD : 1 ≤ AR * cD := by
    have : cR0 ≤ AR := by
      unfold AR
      have := Cw_nonneg
      nlinarith [cR0_pos]
    have h2 : (1 : ℝ) ≤ cR0 := by norm_num [cR0]
    have h3 : (1 : ℝ) ≤ cD := by norm_num [cD]
    nlinarith
  have := A.a3
  have hℓ := B.ell_pos
  nlinarith

/-- The relaxation time in batches at the point, `T_B = R² C₀ κ²/G²`. -/
theorem stage_TB (B : Base D G) : (stage D G).TB = R D G ^ 2 * C0 D G * kap D ^ 2 / G ^ 2 := by
  have hD := B.D_pos
  have hG := B.G_pos
  have hκ := B.kap_pos
  have hC0 := B.C0_pos
  show R D G ^ 2 / G / (G / (C0 D G * (stage D G).κ ^ 2 * D)) / D = _
  rw [stage_κ]
  field_simp

/-- `D ≤ T_B`, from `D ≤ R² C₀`, `κ ≥ 1` and `G ≤ 1`. -/
theorem D_le_TB (B : Base D G) : (D : ℝ) ≤ (stage D G).TB := by
  have hD := B.D_pos
  have hG := B.G_pos
  have hκ := B.kap_pos
  have hC0 := B.C0_pos
  have hR := Scales.R_pos B
  rw [stage_TB B, le_div_iff₀ (by positivity)]
  have hRC : (D : ℝ) ≤ R D G ^ 2 * C0 D G := by
    have h := Scales.R_sq_ge B
    rwa [div_le_iff₀ hC0] at h
  have h1 : 1 ≤ kap D ^ 2 := one_le_pow₀ B.kap_ge_one
  have hG2 : G ^ 2 ≤ 1 := by nlinarith [B.G_le_one]
  have a1 : (D : ℝ) * G ^ 2 ≤ D := by
    have := mul_le_mul_of_nonneg_left hG2 hD.le
    linarith
  have a2 : R D G ^ 2 * C0 D G ≤ R D G ^ 2 * C0 D G * kap D ^ 2 :=
    le_mul_of_one_le_right (by positivity) h1
  linarith

/-- The burn-in steps cover the relaxation: `2 M T_B ≤ b`. -/
theorem burn_ge_TB (B : Base D G) : 2 * (M D G : ℝ) * (stage D G).TB ≤ ((stage D G).burn : ℝ) := by
  have h := Shares.burn_ge B
  rw [stage_TB B]
  calc 2 * (M D G : ℝ) * (R D G ^ 2 * C0 D G * kap D ^ 2 / G ^ 2) =
        2 * (M D G : ℝ) * R D G ^ 2 * C0 D G * kap D ^ 2 / G ^ 2 := by ring
    _ ≤ _ := h

/-- The burn-in steps from above: `b ≤ M (2 T_B + 1)`. -/
theorem burn_le (B : Base D G) : ((stage D G).burn : ℝ) ≤ (M D G : ℝ) * (2 * (stage D G).TB + 1) := by
  have hTB := D_le_TB B
  have hD := B.D_pos
  show ((M D G * ⌈2 * (stage D G).T / D⌉₊ : ℕ) : ℝ) ≤ _
  push_cast
  have e : 2 * (stage D G).T / D = 2 * (stage D G).TB := by
    show 2 * (stage D G).T / D = 2 * ((stage D G).T / D)
    ring
  rw [e]
  have h0 : 0 ≤ 2 * (stage D G).TB := by linarith
  exact mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one h0).le (Nat.cast_nonneg _)

theorem burn_pos (B : Base D G) : (0 : ℝ) < (stage D G).burn := by
  have hM := Shares.M_ge150 B
  have hTB := D_le_TB B
  have hD := B.D_pos
  have h := burn_ge_TB B
  have : 0 < 2 * (M D G : ℝ) * (stage D G).TB := by
    have : 0 < (stage D G).TB := by linarith
    positivity
  linarith

/-- `M ≤ 10⁶ C₀ D`, from `M ≤ log(10⁶ C₀ D) + 1`. -/
theorem M_le_poly (B : Base D G) : (M D G : ℝ) ≤ 10 ^ 6 * C0 D G * D := by
  have h := Shares.M_le B
  have := Real.log_le_sub_one_of_pos (Shares.M_pos_arg B)
  linarith

/-- `4 b D² ≤ (2D/G)¹¹`. -/
theorem four_burn_le (B : Base D G) (A : Absorb D G) :
    4 * ((stage D G).burn : ℝ) * (D : ℝ) ^ 2 ≤ (2 * D / G) ^ 11 := by
  have hD := B.D_pos
  have hG := B.G_pos
  have hG1 := B.G_le_one
  have hC0 := B.C0_pos
  have hR := Scales.R_pos B
  have hTB := D_le_TB B
  have hTB0 : 0 ≤ (stage D G).TB := by linarith
  have hM0 : (0 : ℝ) ≤ M D G := Nat.cast_nonneg _
  have hℓ := ell_le_D B A
  have hC0D : C0 D G ≤ D / 4 := by unfold C0; linarith
  -- `M ≤ D³/4`
  have hM : (M D G : ℝ) ≤ (D : ℝ) ^ 3 / 4 := by
    have h1 := M_le_poly B
    have h2 : 10 ^ 6 * C0 D G ≤ D * (D / 4) := mul_le_mul B.D_ge hC0D hC0.le hD.le
    have h3 : 10 ^ 6 * C0 D G * D ≤ D * (D / 4) * D := mul_le_mul_of_nonneg_right h2 hD.le
    calc (M D G : ℝ) ≤ D * (D / 4) * D := h1.trans h3
      _ = (D : ℝ) ^ 3 / 4 := by ring
  -- `T_B G² ≤ D⁶/4`
  have hTBG : (stage D G).TB * G ^ 2 ≤ (D : ℝ) ^ 6 / 4 := by
    rw [stage_TB B, div_mul_cancel₀ _ (by positivity)]
    have hR2 : R D G ^ 2 ≤ ((D : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hR.le (Scales.R_le_sq B A) 2
    have hk2 : kap D ^ 2 ≤ D := by
      have e : kap D ^ 2 = (D : ℝ) ^ (1 / 3 : ℝ) := by
        unfold kap
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]
        norm_num
      rw [e]
      calc (D : ℝ) ^ (1 / 3 : ℝ) ≤ (D : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le B.one_le_D (by norm_num)
        _ = D := Real.rpow_one _
    calc R D G ^ 2 * C0 D G * kap D ^ 2 ≤ ((D : ℝ) ^ 2) ^ 2 * (D / 4) * D :=
          mul_le_mul (mul_le_mul hR2 hC0D hC0.le (by positivity)) hk2 (by positivity) (by positivity)
      _ = (D : ℝ) ^ 6 / 4 := by ring
  have hb3 : ((stage D G).burn : ℝ) ≤ 3 * (M D G : ℝ) * (stage D G).TB := by
    have h1 : 1 ≤ (stage D G).TB := le_trans B.one_le_D hTB
    have h2 := burn_le B
    have h3 : (M D G : ℝ) * (2 * (stage D G).TB + 1) ≤ (M D G : ℝ) * (3 * (stage D G).TB) :=
      mul_le_mul_of_nonneg_left (by linarith) hM0
    linarith
  have hG11 : G ^ 11 ≤ G ^ 2 := pow_le_pow_of_le_one hG.le hG1 (by norm_num)
  have hb0 : (0 : ℝ) ≤ (stage D G).burn := Nat.cast_nonneg _
  have key : 4 * ((stage D G).burn : ℝ) * (D : ℝ) ^ 2 * G ^ 11 ≤ (D : ℝ) ^ 11 := by
    calc 4 * ((stage D G).burn : ℝ) * (D : ℝ) ^ 2 * G ^ 11 ≤ 4 * ((stage D G).burn : ℝ) * (D : ℝ) ^ 2 * G ^ 2 :=
          mul_le_mul_of_nonneg_left hG11 (by positivity)
      _ ≤ 4 * (3 * (M D G : ℝ) * (stage D G).TB) * (D : ℝ) ^ 2 * G ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb3 (by norm_num))
            (by positivity)) (by positivity)
      _ = 12 * (M D G : ℝ) * (D : ℝ) ^ 2 * ((stage D G).TB * G ^ 2) := by ring
      _ ≤ 12 * ((D : ℝ) ^ 3 / 4) * (D : ℝ) ^ 2 * ((D : ℝ) ^ 6 / 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) (by positivity))
            hTBG (mul_nonneg hTB0 (by positivity)) (by positivity)
      _ = 3 / 4 * (D : ℝ) ^ 11 := by ring
      _ ≤ (D : ℝ) ^ 11 := by linarith [pow_pos hD 11]
  have hD11 : (D : ℝ) ^ 11 ≤ (2 * D) ^ 11 := pow_le_pow_left₀ hD.le (by linarith) 11
  rw [div_pow, le_div_iff₀ (by positivity)]
  linarith

/-- `log(4b/δ') ≤ 11 ℓ`. -/
theorem log_burn_le (B : Base D G) (A : Absorb D G) :
    log (4 * ((stage D G).burn : ℝ) / (stage D G).δ') ≤ 11 * ell D G := by
  have e : 4 * ((stage D G).burn : ℝ) / (stage D G).δ' = 4 * ((stage D G).burn : ℝ) * (D : ℝ) ^ 2 := by
    show 4 * ((stage D G).burn : ℝ) / ((D : ℝ) ^ 2)⁻¹ = _
    rw [div_inv_eq_mul]
  rw [e]
  have hb := burn_pos B
  have hD := B.D_pos
  have hpos : 0 < 4 * ((stage D G).burn : ℝ) * (D : ℝ) ^ 2 := by positivity
  calc log (4 * ((stage D G).burn : ℝ) * (D : ℝ) ^ 2) ≤ log ((2 * D / G) ^ 11) :=
        Real.log_le_log hpos (four_burn_le B A)
    _ = 11 * ell D G := by
        rw [Real.log_pow]
        unfold ell
        push_cast
        ring

/-- The deviation threshold of the calibration at the point, `t ≤ 1/10`. -/
theorem calDev_le (B : Base D G) (A : Absorb D G) : (stage D G).calDev ≤ 1 / 10 := by
  have h := log_burn_le B A
  have hℓ := ell_le_D B A
  have hD := B.D_pos
  show √(log (4 * ((stage D G).burn : ℝ) / (stage D G).δ') / (16 * (D : ℝ))) ≤ 1 / 10
  rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
  nlinarith

/-- The bias of the calibration at the point, `c_b = 25/(D κ²)`. -/
theorem calBias_eq (B : Base D G) : (stage D G).calBias = 25 / (D * kap D ^ 2) := by
  have hD := B.D_pos
  have hκ := B.kap_pos
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hDs : √(D : ℝ) ^ 2 = D := Real.sq_sqrt hD.le
  show (5 * √2 / √(D : ℝ) * (1 / kap D)) ^ 2 / 2 = _
  rw [mul_pow, div_pow, mul_pow, h2, hDs]
  field_simp
  ring

theorem calBias_nonneg (D : ℕ) (G : ℝ) : 0 ≤ (stage D G).calBias :=
  div_nonneg (sq_nonneg _) (by norm_num)

theorem calBias_le_div (B : Base D G) : (stage D G).calBias ≤ 25 / D := by
  have hD := B.D_pos
  have hκ2 : 1 ≤ kap D ^ 2 := one_le_pow₀ B.kap_ge_one
  rw [calBias_eq B]
  exact div_le_div_of_nonneg_left (by norm_num) hD (le_mul_of_one_le_right hD.le hκ2)

/-- The bias condition of the field regime at the point: `3 B₀ c_b² ≤ 1/8`. -/
theorem bias (B : Base D G) : 3 * ((stage D G).B0 : ℝ) * (stage D G).calBias ^ 2 ≤ 1 / 8 := by
  have hD := B.D_pos
  have h2 : (stage D G).calBias ^ 2 ≤ (25 / (D : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (calBias_nonneg D G) (calBias_le_div B) 2
  show 3 * (D : ℝ) * (stage D G).calBias ^ 2 ≤ 1 / 8
  calc 3 * (D : ℝ) * (stage D G).calBias ^ 2 ≤ 3 * D * (25 / D) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 1875 / D := by field_simp; ring
    _ ≤ 1 / 8 := by rw [div_le_div_iff₀ hD (by norm_num)]; linarith [B.D_ge]

/-- `τ² ≤ 1/64` at the point, from `t ≤ 1/10` and `c_b ≤ 1/40`. -/
theorem calTau_sq_le (B : Base D G) (A : Absorb D G) : (stage D G).calTau ^ 2 ≤ 1 / 64 := by
  have hD := B.D_pos
  have h1 := calDev_le B A
  have h2 : (stage D G).calBias ≤ 1 / 40 := by
    refine (calBias_le_div B).trans ?_
    rw [div_le_div_iff₀ hD (by norm_num)]
    linarith [B.D_ge]
  have h0 : 0 ≤ (stage D G).calDev := Real.sqrt_nonneg _
  have h3 := calBias_nonneg D G
  show ((stage D G).calDev + (stage D G).calBias) ^ 2 ≤ 1 / 64
  have h4 : (stage D G).calDev + (stage D G).calBias ≤ 1 / 8 := by linarith
  nlinarith

/-- `L = log(1/δ') = 2 log D` at the point. -/
theorem logInvδ_eq (D : ℕ) (G : ℝ) : (stage D G).logInvδ = 2 * log (D : ℝ) := by
  show log (1 / ((D : ℝ) ^ 2)⁻¹) = _
  rw [one_div, inv_inv, Real.log_pow]
  push_cast
  ring

/-- The condition in `L/b` of the field regime at the point. -/
theorem hlog (B : Base D G) (A : Absorb D G) :
    ((stage D G).B0 : ℝ) * (stage D G).logInvδ / (stage D G).burn *
      (3 / 64 + (2 + 4 * (stage D G).TB) * (stage D G).calTau ^ 2 / (stage D G).n) ≤ 1 / 2 := by
  have hM := Shares.M_ge150 B
  have hL : (stage D G).logInvδ ≤ 2 * (M D G : ℝ) := by
    rw [logInvδ_eq]
    linarith [Shares.logD_le_M B]
  exact hlog_gen (D := (D : ℝ)) B.one_le_D (by linarith) (D_le_TB B) hL (burn_ge_TB B) (sq_nonneg _)
    (calTau_sq_le B A)

/-- The field regime additions of the stage at the point, under `Base` and `Absorb`. -/
theorem regimeF_at (B : Base D G) (A : Absorb D G) : (stage D G).RegimeF :=
  (stage D G).regimeF_of (Shares.stage_regime B A) (bias B) (hlog B A)

end RegimeFAux

end PSAtF

/-- **The field regime additions of the stage of the point**, at every large `D`, uniformly in `G` in the middle
range. -/
theorem eventually12_regimeF : Eventually12 fun D G => (PSAtF.stage D G).RegimeF :=
  (PSAtF.eventually12_base.and PSAtF.eventually12_absorb).mono fun _ _ h => PSAtF.RegimeFAux.regimeF_at h.1 h.2

end BcoDim.PMain
