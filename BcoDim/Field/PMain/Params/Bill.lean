/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.PMain.Params.BillCount

/-!
# The bill of the run by route PS at every large dimension

`eventually12_billF`: `0 ≤ topBill12` and `G topBill12 ≤ C_S D^{17/6} ℓ^{30}`, `ℓ = log(2D/G)`, at every large `D`,
uniformly in `G` in the middle range. With `u = κ = D^{1/6}` (so `D = u⁶` and `D^{17/6} = u^{17}`), each of the six
terms of the bill times `G` is at most a constant times `ℓ^{30} u^{17}` (`Shares.bill_at`):

* the plays times `G²`: a stage's `≤ c ℓ^{18} u^{14}` (`GSP_le`), the final phase's `≤ c ℓ^{17} u^{14}` (`GFT_le`),
  the top level's run `N_{j₁} G² ≤ c ℓ^{25} u^{16}` from `V G² ≤ c ℓ^{22} u^{10}` (`NstG_le`, `VG_le`), the loop's
  `≤ c ℓ^{26} u^{19}` (`NLoopG_le`), the reference reads' `≤ 66·110401 ℓ` (`NRefG_le`);
* the failures times `u^{16}`: `p₁ u^{16} ≤ (C_w + 1) G²` from `(h/2)² n₁ ≥ D³` (`P1u_le`), `p_ref u^{16} ≤ G²`
  (`PRefu_le`); so the plays off the good events cost `G · 2 n p ≤ c ℓ^{26} u³` (`row_gen`);
* link 1's bill `G B_L ≤ (1 + 16 C_w)(10240 C_hor + 13) ℓ^{10} u^{17}` (`BL_gen`); the reference reads'
  `G B_ref ≤ 66·2761 ℓ`; the loop's `G B_loop ≤ c ℓ^{28} u^{17}` with `C_y ≤ 3·10⁵` (`billB_gen`, `levelB_le_of`);
  the final phase's `G B_fin ≤ 212001 c ℓ^{17} u^{14}`.

Junk values: none; `G > 0`, `u ≥ 1`, `n₁ ≥ 2`, `h > 0`, `C₀ ≥ 1`.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

open BcoDim.Anchor BcoDim.PRun BcoDim.Persp

namespace PSAtF

namespace Bill

/-- `A_R c_D`: `R ≤ A_R c_D ℓ⁸ u³`. -/
noncomputable def A1 : ℝ := AR * cD

/-- A stage's plays: `G² n_st ≤ c_SP ℓ^{18} u^{14}`. -/
noncomputable def cSP : ℝ := 64 * (25 * A1 ^ 2 + 2)

/-- The final phase's plays: `G² T_fin ≤ c_FT ℓ^{17} u^{14}`. -/
noncomputable def cFT : ℝ := 2500 * A1 ^ 2 + 1

/-- The solve's second moment: `V G² ≤ c_V ℓ^{22} u^{10}`. -/
noncomputable def cV : ℝ := 10 ^ 29 * 16 * 1600 * (101 * A1 ^ 2 + 1000)

/-- The top level's run: `N_{j₁} G² ≤ c_N ℓ^{25} u^{16}`. -/
noncomputable def cN : ℝ := 12 * 10 ^ 48 * cV + 1

/-- The loop's plays: `n_loop G² ≤ c_L ℓ^{26} u^{19}`. -/
noncomputable def cL : ℝ := 280 * (cSP + 6 * cN)

/-- The later phases' plays: `(n_ref + n_loop + n_fin) G² ≤ c_S ℓ^{26} u^{19}`. -/
noncomputable def cS : ℝ := 66 * 110401 + cL + 2 * cFT

/-- Link 1's bill. -/
noncomputable def c1 : ℝ := (1 + 16 * Cw) * (10240 * kStar.Chor + 13)

/-- The reference reads' bill. -/
noncomputable def c3 : ℝ := 66 * 2761

/-- The loop's bill. -/
noncomputable def c5 : ℝ := 280 * (660001 * cSP + 8 * 10 ^ 57 * cV)

/-- The final phase's bill. -/
noncomputable def c6 : ℝ := 212001 * cFT

/-- **The constant of the bill**: `G topBill12 ≤ C_S D^{17/6} ℓ^{30}`. -/
noncomputable def CS : ℝ := c1 + 2 * cS * (Cw + 1) + c3 + 2 * cS * 1 + c5 + c6

theorem cSP_nonneg : 0 ≤ cSP := by unfold cSP; positivity
theorem cFT_nonneg : 0 ≤ cFT := by unfold cFT; positivity
theorem cV_nonneg : 0 ≤ cV := by unfold cV; positivity
theorem cN_nonneg : 0 ≤ cN := by have := cV_nonneg; unfold cN; positivity
theorem cS_nonneg : 0 ≤ cS := by
  have := cSP_nonneg
  have := cN_nonneg
  have := cFT_nonneg
  unfold cS cL
  positivity

/-- Monomials in `ℓ ≥ 1` and `u ≥ 1` grow with their degrees. -/
theorem mono {ℓ u : ℝ} (hℓ : 1 ≤ ℓ) (hu : 1 ≤ u) {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    ℓ ^ a * u ^ b ≤ ℓ ^ a' * u ^ b' := by
  have hℓ0 : 0 < ℓ := by linarith only [hℓ]
  have hu0 : 0 < u := by linarith only [hu]
  exact mul_le_mul (pow_le_pow_right₀ hℓ ha) (pow_le_pow_right₀ hu hb) (by positivity) (by positivity)

/-- The plays off a good event: from `S G² ≤ C_s ℓ^{26} u^{19}` and `p u^{16} ≤ C_p G²`,
`G · 2 S p ≤ 2 C_s C_p ℓ^{30} u^{17}`. -/
theorem row_gen {S P G u ℓ Cs Cp : ℝ} (hS : 0 ≤ S) (hP : 0 ≤ P) (hG : 0 < G) (hG1 : G ≤ 1) (hu : 1 ≤ u)
    (hℓ : 1 ≤ ℓ) (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hSG : S * G ^ 2 ≤ Cs * (ℓ ^ 26 * u ^ 19))
    (hPu : P * u ^ 16 ≤ Cp * G ^ 2) : G * (2 * S * P) ≤ 2 * Cs * Cp * (ℓ ^ 30 * u ^ 17) := by
  have hu0 : 0 < u := by linarith only [hu]
  have hℓ0 : 0 < ℓ := by linarith only [hℓ]
  have h1 : (S * G ^ 2) * (P * u ^ 16) ≤ (Cs * (ℓ ^ 26 * u ^ 19)) * (Cp * G ^ 2) :=
    mul_le_mul hSG hPu (by positivity) (by positivity)
  have hpos : 0 < G ^ 2 * u ^ 16 := by positivity
  have e1 : (S * G ^ 2) * (P * u ^ 16) = (S * P) * (G ^ 2 * u ^ 16) := by ring
  have e2 : (Cs * (ℓ ^ 26 * u ^ 19)) * (Cp * G ^ 2) = (Cs * Cp * (ℓ ^ 26 * u ^ 3)) * (G ^ 2 * u ^ 16) := by ring
  rw [e1, e2] at h1
  have h2 : S * P ≤ Cs * Cp * (ℓ ^ 26 * u ^ 3) := le_of_mul_le_mul_right h1 hpos
  have h3 : ℓ ^ 26 * u ^ 3 ≤ ℓ ^ 30 * u ^ 17 := mono hℓ hu (by norm_num) (by norm_num)
  have h4 : 0 ≤ S * P := mul_nonneg hS hP
  have h5 : G * (S * P) ≤ S * P := by nlinarith
  have h6 : Cs * Cp * (ℓ ^ 26 * u ^ 3) ≤ Cs * Cp * (ℓ ^ 30 * u ^ 17) :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hCs hCp)
  have e3 : G * (2 * S * P) = 2 * (G * (S * P)) := by ring
  rw [e3]
  linarith only [h2, h5, h6]

/-- The solve's second moment: `V G² ≤ c_V ℓ^{22} u^{10}` from `V ≤ 10²⁹ (u⁶R² + K²R² + K³)(2ℓ)⁴/h²`, `h = uG/40`. -/
theorem VG_gen {V G u ℓ R K : ℝ} (hG : 0 < G) (hu : 1 ≤ u) (hℓ : 1 ≤ ℓ) (hR0 : 0 ≤ R)
    (hR : R ≤ AR * cD * ℓ ^ 8 * u ^ 3) (hK0 : 0 ≤ K) (hK : K ≤ 10 * ℓ * u ^ 3)
    (hV : V ≤ 10 ^ 29 * (u ^ 6 * R ^ 2 + K ^ 2 * R ^ 2 + K ^ 3) * (2 * ℓ) ^ 4 / (u * G / 40) ^ 2) :
    V * G ^ 2 ≤ cV * (ℓ ^ 22 * u ^ 10) := by
  have hu0 : 0 < u := by linarith only [hu]
  have hℓ0 : 0 < ℓ := by linarith only [hℓ]
  have hR2 : R ^ 2 ≤ A1 ^ 2 * ℓ ^ 16 * u ^ 6 := by
    calc R ^ 2 ≤ (AR * cD * ℓ ^ 8 * u ^ 3) ^ 2 := pow_le_pow_left₀ hR0 hR 2
      _ = A1 ^ 2 * ℓ ^ 16 * u ^ 6 := by unfold A1; ring
  have hK2 : K ^ 2 ≤ 100 * ℓ ^ 2 * u ^ 6 := by
    calc K ^ 2 ≤ (10 * ℓ * u ^ 3) ^ 2 := pow_le_pow_left₀ hK0 hK 2
      _ = 100 * ℓ ^ 2 * u ^ 6 := by ring
  have hK3 : K ^ 3 ≤ 1000 * ℓ ^ 3 * u ^ 9 := by
    calc K ^ 3 ≤ (10 * ℓ * u ^ 3) ^ 3 := pow_le_pow_left₀ hK0 hK 3
      _ = 1000 * ℓ ^ 3 * u ^ 9 := by ring
  obtain ⟨S, hSe⟩ : ∃ S, S = u ^ 6 * R ^ 2 + K ^ 2 * R ^ 2 + K ^ 3 := ⟨_, rfl⟩
  rw [← hSe] at hV
  have hS0 : 0 ≤ S := by rw [hSe]; positivity
  have hS : S ≤ (101 * A1 ^ 2 + 1000) * (ℓ ^ 18 * u ^ 12) := by
    have a1 : u ^ 6 * R ^ 2 ≤ u ^ 6 * (A1 ^ 2 * ℓ ^ 16 * u ^ 6) := mul_le_mul_of_nonneg_left hR2 (by positivity)
    have a2 : K ^ 2 * R ^ 2 ≤ (100 * ℓ ^ 2 * u ^ 6) * (A1 ^ 2 * ℓ ^ 16 * u ^ 6) :=
      mul_le_mul hK2 hR2 (by positivity) (by positivity)
    have a3 : ℓ ^ 16 * u ^ 12 ≤ ℓ ^ 18 * u ^ 12 := mono hℓ hu (by norm_num) le_rfl
    have a4 : ℓ ^ 3 * u ^ 9 ≤ ℓ ^ 18 * u ^ 12 := mono hℓ hu (by norm_num) (by norm_num)
    have a5 : A1 ^ 2 * (ℓ ^ 16 * u ^ 12) ≤ A1 ^ 2 * (ℓ ^ 18 * u ^ 12) := mul_le_mul_of_nonneg_left a3 (by positivity)
    rw [hSe]
    linarith only [a1, a2, hK3, a4, a5]
  have e : 10 ^ 29 * S * (2 * ℓ) ^ 4 / (u * G / 40) ^ 2 * G ^ 2 = 10 ^ 29 * 16 * 1600 * ℓ ^ 4 * S / u ^ 2 := by
    field_simp
    ring
  have h1 : V * G ^ 2 ≤ 10 ^ 29 * 16 * 1600 * ℓ ^ 4 * S / u ^ 2 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_right hV (by positivity)
  have h2 : 10 ^ 29 * 16 * 1600 * ℓ ^ 4 * S / u ^ 2 ≤
      10 ^ 29 * 16 * 1600 * ℓ ^ 4 * ((101 * A1 ^ 2 + 1000) * (ℓ ^ 18 * u ^ 12)) / u ^ 2 := by
    gcongr
  have e2 : 10 ^ 29 * 16 * 1600 * ℓ ^ 4 * ((101 * A1 ^ 2 + 1000) * (ℓ ^ 18 * u ^ 12)) / u ^ 2 =
      cV * (ℓ ^ 22 * u ^ 10) := by
    unfold cV
    field_simp
  linarith only [h1, h2, e2]

/-- The top level's run: `N_{j₁} G² ≤ c_N ℓ^{25} u^{16}` from `N_{j₁} ≤ 6·10⁴⁶ (2ℓ) V K² + 1`. -/
theorem Nst_gen {N V G u ℓ K : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) (hu : 1 ≤ u) (hℓ : 1 ≤ ℓ) (hV0 : 0 ≤ V)
    (hK0 : 0 ≤ K) (hK : K ≤ 10 * ℓ * u ^ 3) (hVG : V * G ^ 2 ≤ cV * (ℓ ^ 22 * u ^ 10))
    (hN : N ≤ 6 * 10 ^ 46 * (2 * ℓ) * V * K ^ 2 + 1) : N * G ^ 2 ≤ cN * (ℓ ^ 25 * u ^ 16) := by
  have hu0 : 0 < u := by linarith only [hu]
  have hℓ0 : 0 < ℓ := by linarith only [hℓ]
  have hcV := cV_nonneg
  have hK2 : K ^ 2 ≤ 100 * ℓ ^ 2 * u ^ 6 := by
    calc K ^ 2 ≤ (10 * ℓ * u ^ 3) ^ 2 := pow_le_pow_left₀ hK0 hK 2
      _ = 100 * ℓ ^ 2 * u ^ 6 := by ring
  have a : N * G ^ 2 ≤ (6 * 10 ^ 46 * (2 * ℓ) * V * K ^ 2 + 1) * G ^ 2 :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have b : K ^ 2 * (V * G ^ 2) ≤ (100 * ℓ ^ 2 * u ^ 6) * (cV * (ℓ ^ 22 * u ^ 10)) :=
    mul_le_mul hK2 hVG (by positivity) (by positivity)
  have c := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 12 * 10 ^ 46 * ℓ)
  have hG2 : G ^ 2 ≤ 1 := by nlinarith
  have m : 1 ≤ ℓ ^ 25 * u ^ 16 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hℓ) (one_le_pow₀ hu)
  have e : cN * (ℓ ^ 25 * u ^ 16) =
      12 * 10 ^ 46 * ℓ * ((100 * ℓ ^ 2 * u ^ 6) * (cV * (ℓ ^ 22 * u ^ 10))) + ℓ ^ 25 * u ^ 16 := by
    unfold cN
    ring
  rw [e]
  linarith only [a, c, hG2, m]

/-- The loop's plays: `N (n_st + 6 N_{j₁}) G² ≤ c_L ℓ^{26} u^{19}`. -/
theorem loop_gen {N SP Ns G u ℓ : ℝ} (hu : 1 ≤ u) (hℓ : 1 ≤ ℓ) (hN : N ≤ 280 * (ℓ * u ^ 3))
    (hSP0 : 0 ≤ SP) (hNs0 : 0 ≤ Ns) (hSP : G ^ 2 * SP ≤ cSP * (ℓ ^ 18 * u ^ 14))
    (hNs : Ns * G ^ 2 ≤ cN * (ℓ ^ 25 * u ^ 16)) : N * (SP + 6 * Ns) * G ^ 2 ≤ cL * (ℓ ^ 26 * u ^ 19) := by
  have hu0 : 0 < u := by linarith only [hu]
  have hℓ0 : 0 < ℓ := by linarith only [hℓ]
  have hcSP := cSP_nonneg
  have hcN := cN_nonneg
  have m : ℓ ^ 18 * u ^ 14 ≤ ℓ ^ 25 * u ^ 16 := mono hℓ hu (by norm_num) (by norm_num)
  have m2 := mul_le_mul_of_nonneg_left m hcSP
  have hI : (SP + 6 * Ns) * G ^ 2 ≤ (cSP + 6 * cN) * (ℓ ^ 25 * u ^ 16) := by
    linarith only [hSP, hNs, m2]
  have hI0 : 0 ≤ (SP + 6 * Ns) * G ^ 2 := by positivity
  have f := mul_le_mul hN hI hI0 (by positivity)
  have e : N * (SP + 6 * Ns) * G ^ 2 = N * ((SP + 6 * Ns) * G ^ 2) := by ring
  have e2 : 280 * (ℓ * u ^ 3) * ((cSP + 6 * cN) * (ℓ ^ 25 * u ^ 16)) = cL * (ℓ ^ 26 * u ^ 19) := by
    unfold cL
    ring
  rw [e, ← e2]
  exact f

/-- Link 1's bill: `G B_L ≤ (1 + 16 C_w)(10240 C_hor + 13) ℓ^{30} u^{17}`, from `(h/2)² n₁ ≥ 1`,
`n₁ ≤ C_hor u^{18} L⁸/(h/2)² + 1`, `log(2/δ₁) ≤ 4ℓ`, `L ≤ 2ℓ` and `h/2 = uG/80`. -/
theorem BL_gen {G u ℓ Cw Ch lg L n hh : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) (hu : 1 ≤ u) (hℓ : 1 ≤ ℓ) (hCw : 0 ≤ Cw)
    (hCh : 0 ≤ Ch) (hhh : hh = u * G / 80) (hhle : hh ≤ 1) (hlg0 : 0 ≤ lg) (hlg : lg ≤ 4 * ℓ) (hL0 : 0 ≤ L)
    (hL : L ≤ 2 * ℓ) (hn0 : 0 ≤ n) (hnX : 1 ≤ hh ^ 2 * n) (hn : n ≤ Ch * u ^ 18 * L ^ 8 / hh ^ 2 + 1) :
    G * ((1 + Cw * lg ^ 2 / (hh ^ 2 * n)) * (hh * n / 2 + 12)) ≤
      (1 + 16 * Cw) * (10240 * Ch + 13) * (ℓ ^ 30 * u ^ 17) := by
  have hu0 : 0 < u := by linarith only [hu]
  have hℓ0 : 0 < ℓ := by linarith only [hℓ]
  have hhp : 0 < hh := by rw [hhh]; positivity
  have hF1 : 1 + Cw * lg ^ 2 / (hh ^ 2 * n) ≤ (1 + 16 * Cw) * ℓ ^ 2 := by
    have a : Cw * lg ^ 2 / (hh ^ 2 * n) ≤ Cw * lg ^ 2 := div_le_self (by positivity) hnX
    have b : lg ^ 2 ≤ (4 * ℓ) ^ 2 := pow_le_pow_left₀ hlg0 hlg 2
    have c : Cw * lg ^ 2 ≤ Cw * (4 * ℓ) ^ 2 := mul_le_mul_of_nonneg_left b hCw
    have d : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ
    linarith only [a, c, d]
  have hF10 : 0 ≤ 1 + Cw * lg ^ 2 / (hh ^ 2 * n) := by positivity
  have hF2 : G * (hh * n / 2 + 12) ≤ (10240 * Ch + 13) * (ℓ ^ 8 * u ^ 17) := by
    have a : hh * n ≤ Ch * u ^ 18 * L ^ 8 / hh + hh := by
      have h1 := mul_le_mul_of_nonneg_left hn hhp.le
      have e : hh * (Ch * u ^ 18 * L ^ 8 / hh ^ 2 + 1) = Ch * u ^ 18 * L ^ 8 / hh + hh := by
        field_simp
      linarith only [h1, e]
    have e : G * (Ch * u ^ 18 * L ^ 8 / hh) = 80 * Ch * u ^ 17 * L ^ 8 := by
      rw [hhh]
      field_simp
    have hL8 : L ^ 8 ≤ 256 * ℓ ^ 8 := by
      calc L ^ 8 ≤ (2 * ℓ) ^ 8 := pow_le_pow_left₀ hL0 hL 8
        _ = 256 * ℓ ^ 8 := by ring
    have b : 80 * Ch * u ^ 17 * L ^ 8 ≤ 80 * Ch * u ^ 17 * (256 * ℓ ^ 8) :=
      mul_le_mul_of_nonneg_left hL8 (by positivity)
    have c : G * (hh * n) ≤ G * (Ch * u ^ 18 * L ^ 8 / hh + hh) := mul_le_mul_of_nonneg_left a hG.le
    have d : G * hh ≤ 1 := by nlinarith
    have m : 1 ≤ ℓ ^ 8 * u ^ 17 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hℓ) (one_le_pow₀ hu)
    have e2 : G * (Ch * u ^ 18 * L ^ 8 / hh + hh) = G * (Ch * u ^ 18 * L ^ 8 / hh) + G * hh := by ring
    have e3 : G * (hh * n / 2 + 12) = G * (hh * n) / 2 + 12 * G := by ring
    rw [e3]
    linarith only [c, e2, e, b, d, m, hG1]
  have f : G * ((1 + Cw * lg ^ 2 / (hh ^ 2 * n)) * (hh * n / 2 + 12)) =
      (1 + Cw * lg ^ 2 / (hh ^ 2 * n)) * (G * (hh * n / 2 + 12)) := by ring
  rw [f]
  have g := mul_le_mul hF1 hF2 (by positivity) (by positivity)
  have m : ℓ ^ 10 * u ^ 17 ≤ ℓ ^ 30 * u ^ 17 := mono hℓ hu (by norm_num) le_rfl
  have hc : 0 ≤ (1 + 16 * Cw) * (10240 * Ch + 13) := by positivity
  have g2 := mul_le_mul_of_nonneg_left m hc
  have e : (1 + 16 * Cw) * ℓ ^ 2 * ((10240 * Ch + 13) * (ℓ ^ 8 * u ^ 17)) =
      (1 + 16 * Cw) * (10240 * Ch + 13) * (ℓ ^ 10 * u ^ 17) := by ring
  linarith only [g, g2, e]

/-- The loop's bill: `G N (n_st (29/60) G/C₀ + n_st (11/5) G C_y + rate·plays) ≤ c₅ ℓ^{30} u^{17}`. -/
theorem billB_gen {N SP G C0 Cy r pl V K h u ℓ : ℝ} (hG : 0 < G) (hu : 1 ≤ u) (hℓ : 1 ≤ ℓ)
    (hN : N ≤ 280 * (ℓ * u ^ 3)) (hSP0 : 0 ≤ SP) (hSP : G ^ 2 * SP ≤ cSP * (ℓ ^ 18 * u ^ 14))
    (hC0 : 1 ≤ C0) (hCy0 : 0 ≤ Cy) (hCy : Cy ≤ 3 * 10 ^ 5) (hr0 : 0 ≤ r) (hpl0 : 0 ≤ pl)
    (hr : r ≤ 2 * 10 ^ 11 * (2 * ℓ) * h) (hpl : pl ≤ 10 ^ 46 * (2 * ℓ) ^ 3 * V * K) (hV0 : 0 ≤ V)
    (hVG : V * G ^ 2 ≤ cV * (ℓ ^ 22 * u ^ 10)) (hK : K ≤ 10 * ℓ * u ^ 3) (hh : h = u * G / 40) :
    G * (N * (SP * (29 / 60 * G / C0) + SP * (11 / 5 * G) * Cy + r * pl)) ≤ c5 * (ℓ ^ 30 * u ^ 17) := by
  have hu0 : 0 < u := by linarith only [hu]
  have hℓ0 : 0 < ℓ := by linarith only [hℓ]
  have hC00 : 0 < C0 := by linarith only [hC0]
  have hcSP := cSP_nonneg
  have hcV := cV_nonneg
  have hGSP : 0 ≤ G ^ 2 * SP := by positivity
  have a1 : G * (SP * (29 / 60 * G / C0)) ≤ G ^ 2 * SP := by
    have e : G * (SP * (29 / 60 * G / C0)) = G ^ 2 * SP * (29 / (60 * C0)) := by
      field_simp
    rw [e]
    have : 29 / (60 * C0) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hC0]
    calc G ^ 2 * SP * (29 / (60 * C0)) ≤ G ^ 2 * SP * 1 := mul_le_mul_of_nonneg_left this hGSP
      _ = G ^ 2 * SP := by ring
  have a2 : G * (SP * (11 / 5 * G) * Cy) ≤ 660000 * (G ^ 2 * SP) := by
    have e : G * (SP * (11 / 5 * G) * Cy) = 11 / 5 * Cy * (G ^ 2 * SP) := by ring
    rw [e]
    have : 11 / 5 * Cy ≤ 660000 := by linarith only [hCy]
    exact mul_le_mul_of_nonneg_right this hGSP
  have a3 : G * (r * pl) ≤ 8 * 10 ^ 57 * cV * (ℓ ^ 27 * u ^ 14) := by
    have hh0 : 0 ≤ h := by rw [hh]; positivity
    have b1 : r * pl ≤ (2 * 10 ^ 11 * (2 * ℓ) * h) * (10 ^ 46 * (2 * ℓ) ^ 3 * V * K) :=
      mul_le_mul hr hpl hpl0 (by positivity)
    have b5 : G * (r * pl) ≤ G * ((2 * 10 ^ 11 * (2 * ℓ) * h) * (10 ^ 46 * (2 * ℓ) ^ 3 * V * K)) :=
      mul_le_mul_of_nonneg_left b1 hG.le
    have e : G * ((2 * 10 ^ 11 * (2 * ℓ) * h) * (10 ^ 46 * (2 * ℓ) ^ 3 * V * K)) =
        8 * 10 ^ 56 * (ℓ ^ 4 * u) * (K * (V * G ^ 2)) := by
      rw [hh]
      ring
    have b2 : K * (V * G ^ 2) ≤ (10 * ℓ * u ^ 3) * (cV * (ℓ ^ 22 * u ^ 10)) :=
      mul_le_mul hK hVG (by positivity) (by positivity)
    have b4 := mul_le_mul_of_nonneg_left b2 (by positivity : (0 : ℝ) ≤ 8 * 10 ^ 56 * (ℓ ^ 4 * u))
    have e2 : 8 * 10 ^ 56 * (ℓ ^ 4 * u) * ((10 * ℓ * u ^ 3) * (cV * (ℓ ^ 22 * u ^ 10))) =
        8 * 10 ^ 57 * cV * (ℓ ^ 27 * u ^ 14) := by ring
    rw [e] at b5
    linarith only [b5, b4, e2]
  obtain ⟨I, hI⟩ : ∃ I, I = SP * (29 / 60 * G / C0) + SP * (11 / 5 * G) * Cy + r * pl := ⟨_, rfl⟩
  rw [← hI]
  have hinner : G * I ≤ (660001 * cSP + 8 * 10 ^ 57 * cV) * (ℓ ^ 27 * u ^ 14) := by
    have m : ℓ ^ 18 * u ^ 14 ≤ ℓ ^ 27 * u ^ 14 := mono hℓ hu (by norm_num) le_rfl
    have m2 := mul_le_mul_of_nonneg_left m hcSP
    have e : G * I = G * (SP * (29 / 60 * G / C0)) + G * (SP * (11 / 5 * G) * Cy) + G * (r * pl) := by
      rw [hI]
      ring
    rw [e]
    linarith only [a1, a2, a3, hSP, m2]
  have hinner0 : 0 ≤ G * I := by rw [hI]; positivity
  have f1 : N * (G * I) ≤ (280 * (ℓ * u ^ 3)) * ((660001 * cSP + 8 * 10 ^ 57 * cV) * (ℓ ^ 27 * u ^ 14)) :=
    mul_le_mul hN hinner hinner0 (by positivity)
  have m3 : ℓ ^ 28 * u ^ 17 ≤ ℓ ^ 30 * u ^ 17 := mono hℓ hu (by norm_num) le_rfl
  have f2 := mul_le_mul_of_nonneg_left m3 (by positivity : (0 : ℝ) ≤ 280 * (660001 * cSP + 8 * 10 ^ 57 * cV))
  have e : G * (N * I) = N * (G * I) := by ring
  have e2 : (280 * (ℓ * u ^ 3)) * ((660001 * cSP + 8 * 10 ^ 57 * cV) * (ℓ ^ 27 * u ^ 14)) =
      280 * (660001 * cSP + 8 * 10 ^ 57 * cV) * (ℓ ^ 28 * u ^ 17) := by ring
  have e3 : c5 * (ℓ ^ 30 * u ^ 17) = 280 * (660001 * cSP + 8 * 10 ^ 57 * cV) * (ℓ ^ 30 * u ^ 17) := by
    unfold c5
    ring
  rw [e, e3]
  linarith only [f1, f2, e2]

end Bill

variable {D : ℕ} {G : ℝ}

namespace Shares

variable (B : Base D G) (A : Absorb D G)
include B

/-- A stage's horizon: `T = R² C₀ κ² D/G²`. -/
theorem T_eq : (stage D G).T = R D G ^ 2 * C0 D G * kap D ^ 2 * D / G ^ 2 := by
  have hD := B.D_pos
  have hG := B.G_pos
  have hκ := B.kap_pos
  have hC0 := B.C0_pos
  show R D G ^ 2 / G / (G / (C0 D G * (stage D G).κ ^ 2 * D)) = _
  rw [stage_κ]
  field_simp

theorem T_nonneg : 0 ≤ (stage D G).T := by
  have hG := B.G_pos
  have hκ := B.kap_pos
  have hC0 := B.C0_pos
  have hD := B.D_pos
  rw [T_eq B]
  positivity

/-- `G² T ≤ 25 A₁² ℓ^{17} u^{14}`. -/
theorem GT_le : G ^ 2 * (stage D G).T ≤ 25 * Bill.A1 ^ 2 * (ell D G ^ 17 * kap D ^ 14) := by
  have hG := B.G_pos
  have hκ := B.kap_pos
  have hℓ := B.ell_pos
  have hR := Scales.R_pos B
  have hRp := R_le_poly' B
  have e : G ^ 2 * (stage D G).T = 25 * ell D G * kap D ^ 8 * R D G ^ 2 := by
    rw [T_eq B, D_eq_kap]
    unfold C0
    field_simp
  rw [e]
  have h2 : R D G ^ 2 ≤ (AR * cD * ell D G ^ 8 * kap D ^ 3) ^ 2 := pow_le_pow_left₀ hR.le hRp 2
  have h3 : 0 ≤ 25 * ell D G * kap D ^ 8 := by positivity
  calc 25 * ell D G * kap D ^ 8 * R D G ^ 2 ≤ 25 * ell D G * kap D ^ 8 * (AR * cD * ell D G ^ 8 * kap D ^ 3) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 h3
    _ = 25 * Bill.A1 ^ 2 * (ell D G ^ 17 * kap D ^ 14) := by unfold Bill.A1; ring

/-- A stage's plays: `G² n_st ≤ c_SP ℓ^{18} u^{14}`. -/
theorem GSP_le : G ^ 2 * (Count.stagePlaysN (stage D G).toOctParams : ℝ) ≤ Bill.cSP * (ell D G ^ 18 * kap D ^ 14) := by
  have hG := B.G_pos
  have hG1 := B.G_le_one
  have hu := B.kap_ge_one
  have hκ := B.kap_pos
  have hℓ := one_le_ell B
  have hT0 := T_nonneg B
  have hc := (Nat.ceil_lt_add_one hT0).le
  have hM0 : (0 : ℝ) ≤ M D G := Nat.cast_nonneg _
  have hM := M_le_ell B
  have hGT := GT_le B
  have e : (Count.stagePlaysN (stage D G).toOctParams : ℝ) =
      16 * (M D G : ℝ) * ((⌈(stage D G).T⌉₊ : ℝ) + D) := by
    show ((4 * (4 * M D G * (⌈(stage D G).T⌉₊ + D)) : ℕ) : ℝ) = _
    push_cast
    ring
  rw [e]
  have hG20 : 0 ≤ G ^ 2 := by positivity
  have hG2 : G ^ 2 ≤ 1 := by nlinarith
  have a : G ^ 2 * ((⌈(stage D G).T⌉₊ : ℝ) + D) ≤ (25 * Bill.A1 ^ 2 + 2) * (ell D G ^ 17 * kap D ^ 14) := by
    have a1 := mul_le_mul_of_nonneg_left hc hG20
    have a2 : G ^ 2 * (D : ℝ) ≤ kap D ^ 6 := by
      rw [D_eq_kap]
      have : 0 ≤ kap D ^ 6 := by positivity
      nlinarith
    have m1 : 1 ≤ ell D G ^ 17 * kap D ^ 14 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hℓ) (one_le_pow₀ hu)
    have m2 : kap D ^ 6 ≤ ell D G ^ 17 * kap D ^ 14 := by
      have h1 : kap D ^ 6 ≤ kap D ^ 14 := pow_le_pow_right₀ hu (by norm_num)
      have h2 : kap D ^ 14 ≤ ell D G ^ 17 * kap D ^ 14 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hℓ)
      linarith only [h1, h2]
    linarith only [a1, a2, m1, m2, hGT, hG2]
  have a0 : 0 ≤ G ^ 2 * ((⌈(stage D G).T⌉₊ : ℝ) + D) := by positivity
  have b := mul_le_mul hM a a0 (by have := one_le_ell B; linarith)
  have e2 : G ^ 2 * (16 * (M D G : ℝ) * ((⌈(stage D G).T⌉₊ : ℝ) + D)) =
      16 * ((M D G : ℝ) * (G ^ 2 * ((⌈(stage D G).T⌉₊ : ℝ) + D))) := by ring
  have e3 : Bill.cSP * (ell D G ^ 18 * kap D ^ 14) =
      16 * (4 * ell D G * ((25 * Bill.A1 ^ 2 + 2) * (ell D G ^ 17 * kap D ^ 14))) := by
    unfold Bill.cSP
    ring
  rw [e2, e3]
  linarith only [b]

/-- The final phase's plays: `G² T_fin ≤ c_FT ℓ^{17} u^{14}`. -/
theorem GFT_le : G ^ 2 * (Main.finalT (stage D G).toOctParams : ℝ) ≤ Bill.cFT * (ell D G ^ 17 * kap D ^ 14) := by
  have hG := B.G_pos
  have hG1 := B.G_le_one
  have hu := B.kap_ge_one
  have hℓ := one_le_ell B
  have hT0 := T_nonneg B
  have hGT := GT_le B
  have hc : (Main.finalT (stage D G).toOctParams : ℝ) ≤ 100 * (stage D G).T + 1 := by
    have e : 100 * (stage D G).C0 * (stage D G).κ ^ 2 * (stage D G).R ^ 2 * ((stage D G).n : ℝ) /
        (stage D G).G ^ 2 = 100 * (stage D G).T := by
      rw [T_eq B, stage_κ]
      show 100 * C0 D G * kap D ^ 2 * R D G ^ 2 * (D : ℝ) / G ^ 2 =
        100 * (R D G ^ 2 * C0 D G * kap D ^ 2 * D / G ^ 2)
      ring
    unfold Main.finalT
    rw [e]
    exact (Nat.ceil_lt_add_one (by linarith only [hT0])).le
  have hG20 : 0 ≤ G ^ 2 := by positivity
  have hG2 : G ^ 2 ≤ 1 := by nlinarith
  have a := mul_le_mul_of_nonneg_left hc hG20
  have m1 : 1 ≤ ell D G ^ 17 * kap D ^ 14 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hℓ) (one_le_pow₀ hu)
  have e3 : Bill.cFT * (ell D G ^ 17 * kap D ^ 14) =
      100 * (25 * Bill.A1 ^ 2 * (ell D G ^ 17 * kap D ^ 14)) + ell D G ^ 17 * kap D ^ 14 := by
    unfold Bill.cFT
    ring
  rw [e3]
  linarith only [a, hGT, hG2, m1]

/-- The reference reads' repetitions: `J_ref ≤ 33 ℓ`. -/
theorem Jr_le : ((psPointAtF D G).Jr : ℝ) ≤ 33 * ell D G := by
  have hD := B.D_pos
  have hG := B.G_pos
  have hG1 := B.G_le_one
  have hℓ := one_le_ell B
  show (⌈8 * log ((D : ℝ) ^ 4 / G ^ 2)⌉₊ : ℝ) ≤ _
  have hD4 : 1 ≤ (D : ℝ) ^ 4 := one_le_pow₀ B.one_le_D
  have hX1 : 1 ≤ (D : ℝ) ^ 4 / G ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hl0 : 0 ≤ log ((D : ℝ) ^ 4 / G ^ 2) := Real.log_nonneg hX1
  have hl : log ((D : ℝ) ^ 4 / G ^ 2) ≤ 4 * ell D G := by
    have h1 : (D : ℝ) ^ 4 / G ^ 2 ≤ (2 * D / G) ^ 4 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : G ^ 4 ≤ G ^ 2 := pow_le_pow_of_le_one hG.le hG1 (by norm_num)
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ 4)
      have : (0 : ℝ) ≤ (D : ℝ) ^ 4 * G ^ 2 := by positivity
      nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have : log (2 * D / G) = ell D G := rfl
    push_cast at h2
    linarith
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * log ((D : ℝ) ^ 4 / G ^ 2))
  linarith

/-- The reference reads' length times `G²`: `N_ref G² ≤ 110401`. -/
theorem NrG_le : ((psPointAtF D G).Nr : ℝ) * G ^ 2 ≤ 110401 := by
  have hG := B.G_pos
  have hG1 := B.G_le_one
  have hu := B.kap_ge_one
  have hκ := B.kap_pos
  have hh := B.h_pos
  show (⌈69 / h D G ^ 2⌉₊ : ℝ) * G ^ 2 ≤ _
  have hc := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 69 / h D G ^ 2)).le
  have e : 69 / h D G ^ 2 * G ^ 2 = 110400 / kap D ^ 2 := by
    show 69 / (kap D * G / 40) ^ 2 * G ^ 2 = _
    field_simp
    ring
  have h1 : 110400 / kap D ^ 2 ≤ 110400 := div_le_self (by norm_num) (one_le_pow₀ hu)
  have h2 := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ G ^ 2)
  have hG2 : G ^ 2 ≤ 1 := by nlinarith
  have e2 : (69 / h D G ^ 2 + 1) * G ^ 2 = 69 / h D G ^ 2 * G ^ 2 + G ^ 2 := by ring
  linarith

/-- The reference reads' bill per repetition: `N_ref h G ≤ 2761`. -/
theorem NrhG_le : ((psPointAtF D G).Nr : ℝ) * h D G * G ≤ 2761 := by
  have hG := B.G_pos
  have hG1 := B.G_le_one
  have hu := B.kap_ge_one
  have hκ := B.kap_pos
  have hh := B.h_pos
  have hh1 := B.h_le
  show (⌈69 / h D G ^ 2⌉₊ : ℝ) * h D G * G ≤ _
  have hc := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 69 / h D G ^ 2)).le
  have e : 69 / h D G ^ 2 * h D G * G = 2760 / kap D := by
    show 69 / (kap D * G / 40) ^ 2 * (kap D * G / 40) * G = _
    field_simp
    ring
  have h1 : 2760 / kap D ≤ 2760 := div_le_self (by norm_num) hu
  have h2 := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ h D G * G)
  have hhG : h D G * G ≤ 1 := by nlinarith
  have e2 : (69 / h D G ^ 2 + 1) * (h D G * G) = 69 / h D G ^ 2 * h D G * G + h D G * G := by ring
  have e3 : (⌈69 / h D G ^ 2⌉₊ : ℝ) * h D G * G = (⌈69 / h D G ^ 2⌉₊ : ℝ) * (h D G * G) := by ring
  linarith

/-- Link 1's horizon at the level: `(h/2)² n₁ ≥ D³`. -/
theorem n1h_ge : (D : ℝ) ^ 3 ≤ (h D G / 2) ^ 2 * n1 D G := by
  have hD := B.D_pos
  have hh := B.h_pos
  have hh1 := B.h_le
  have hL1 : 1 ≤ L1 D G := by
    unfold L1
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith [B.D_ge]
  have hL8 : 1 ≤ L1 D G ^ 8 := one_le_pow₀ hL1
  have hC : (1 : ℝ) ≤ kStar.Chor := by rw [kStar_Chor]; norm_num
  have hc : kStar.Chor * (D : ℝ) ^ 3 * L1 D G ^ 8 / (h D G / 2) ^ 2 ≤ n1 D G := by
    rw [n1_eq]
    exact Nat.le_ceil _
  rw [div_le_iff₀ (by positivity)] at hc
  have a1 : (D : ℝ) ^ 3 ≤ kStar.Chor * L1 D G ^ 8 * (D : ℝ) ^ 3 := by
    have h1 : 1 ≤ kStar.Chor * L1 D G ^ 8 := one_le_mul_of_one_le_of_one_le hC hL8
    have : 0 ≤ (D : ℝ) ^ 3 := by positivity
    nlinarith
  linarith

/-- Link 1's failure: `p₁ u^{16} ≤ (C_w + 1) G²`. -/
theorem P1u_le : (psPointAtF D G).topP1 * kap D ^ 16 ≤ (Cw + 1) * G ^ 2 := by
  have hD := B.D_pos
  have hG := B.G_pos
  have hu := B.kap_ge_one
  have hκ := B.kap_pos
  have hn := n1h_ge B
  have hCw := Cw_nonneg
  have hn0 : (0 : ℝ) < n1 D G := by have := n1_ge_D B; linarith
  show (Cw / (n1 D G : ℝ) + G ^ 2 / (D : ℝ) ^ 4) * kap D ^ 16 ≤ _
  have eh : (h D G / 2) ^ 2 = kap D ^ 2 * G ^ 2 / 6400 := by
    show (kap D * G / 40 / 2) ^ 2 = _
    ring
  rw [eh, D_eq_kap] at hn
  have hk : kap D ^ 16 ≤ G ^ 2 * n1 D G := by
    have h2 : kap D ^ 2 * kap D ^ 16 ≤ kap D ^ 2 * (G ^ 2 * n1 D G / 6400) := by
      calc kap D ^ 2 * kap D ^ 16 = (kap D ^ 6) ^ 3 := by ring
        _ ≤ kap D ^ 2 * G ^ 2 / 6400 * n1 D G := hn
        _ = kap D ^ 2 * (G ^ 2 * n1 D G / 6400) := by ring
    have h3 := le_of_mul_le_mul_left h2 (by positivity)
    have : 0 ≤ G ^ 2 * n1 D G := by positivity
    linarith
  have a : Cw / (n1 D G : ℝ) * kap D ^ 16 ≤ Cw * G ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
    have := mul_le_mul_of_nonneg_left hk hCw
    linarith
  have b : G ^ 2 / (D : ℝ) ^ 4 * kap D ^ 16 ≤ G ^ 2 := by
    rw [D_eq_kap, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : kap D ^ 16 ≤ (kap D ^ 6) ^ 4 := by rw [← pow_mul]; exact pow_le_pow_right₀ hu (by norm_num)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  rw [add_mul]
  linarith

/-- The reference value's failure: `p_ref u^{16} ≤ G²`. -/
theorem PRefu_le : (psPointAtF D G).topPRef * kap D ^ 16 ≤ G ^ 2 := by
  have hD := B.D_pos
  have hG := B.G_pos
  have hu := B.kap_ge_one
  have hκ := B.kap_pos
  show exp (-((⌈8 * log ((D : ℝ) ^ 4 / G ^ 2)⌉₊ : ℕ) : ℝ) / 8) * kap D ^ 16 ≤ _
  have hX : 0 < (D : ℝ) ^ 4 / G ^ 2 := by positivity
  have hJ := Nat.le_ceil (8 * log ((D : ℝ) ^ 4 / G ^ 2))
  have h1 : exp (-((⌈8 * log ((D : ℝ) ^ 4 / G ^ 2)⌉₊ : ℕ) : ℝ) / 8) ≤ exp (-log ((D : ℝ) ^ 4 / G ^ 2)) :=
    Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_neg, Real.exp_log hX, inv_div] at h1
  have h2 : G ^ 2 / (D : ℝ) ^ 4 * kap D ^ 16 ≤ G ^ 2 := by
    rw [D_eq_kap, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : kap D ^ 16 ≤ (kap D ^ 6) ^ 4 := by rw [← pow_mul]; exact pow_le_pow_right₀ hu (by norm_num)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  calc _ ≤ G ^ 2 / (D : ℝ) ^ 4 * kap D ^ 16 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ G ^ 2 := h2

/-- **Link 1's bill**: `G B_L ≤ c₁ ℓ^{30} u^{17}`. -/
theorem BL_le : G * (psPointAtF D G).topBL ≤ Bill.c1 * (ell D G ^ 30 * kap D ^ 17) := by
  have hD := B.D_pos
  have hG := B.G_pos
  have hG1 := B.G_le_one
  have hu := B.kap_ge_one
  have hκ := B.kap_pos
  have hℓ := one_le_ell B
  have hh := B.h_pos
  have hh1 := B.h_le
  have hn := n1h_ge B
  have hD3 : 1 ≤ (D : ℝ) ^ 3 := one_le_pow₀ B.one_le_D
  have hD4 : 1 ≤ (D : ℝ) ^ 4 := one_le_pow₀ B.one_le_D
  have hlg1 : 1 ≤ 2 / (G ^ 2 / (D : ℝ) ^ 4) := by
    rw [le_div_iff₀ (by positivity)]
    have : G ^ 2 / (D : ℝ) ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have hlg : log (2 / (G ^ 2 / (D : ℝ) ^ 4)) ≤ 4 * ell D G := by
    have h1 : 2 / (G ^ 2 / (D : ℝ) ^ 4) ≤ (2 * D / G) ^ 4 := by
      rw [div_div_eq_mul_div, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : G ^ 4 ≤ G ^ 2 := pow_le_pow_of_le_one hG.le hG1 (by norm_num)
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * (D : ℝ) ^ 4)
      have : (0 : ℝ) ≤ (D : ℝ) ^ 4 * G ^ 2 := by positivity
      nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have : log (2 * D / G) = ell D G := rfl
    push_cast at h2
    linarith
  have hnc : (n1 D G : ℝ) ≤ kStar.Chor * kap D ^ 18 * L1 D G ^ 8 / (h D G / 2) ^ 2 + 1 := by
    have hC : (0 : ℝ) ≤ kStar.Chor := by rw [kStar_Chor]; norm_num
    have hL0 := B.L1_nonneg
    have hD3k : (D : ℝ) ^ 3 = kap D ^ 18 := by rw [D_eq_kap]; ring
    have h1 : (n1 D G : ℝ) ≤ kStar.Chor * (D : ℝ) ^ 3 * L1 D G ^ 8 / (h D G / 2) ^ 2 + 1 := by
      rw [n1_eq]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    rwa [hD3k] at h1
  have hC : (0 : ℝ) ≤ kStar.Chor := by rw [kStar_Chor]; norm_num
  have g := Bill.BL_gen (G := G) (u := kap D) (ℓ := ell D G) (Cw := Cw) (Ch := kStar.Chor)
    (lg := log (2 / (G ^ 2 / (D : ℝ) ^ 4))) (L := L1 D G) (n := n1 D G) (hh := h D G / 2) hG hG1 hu hℓ
    Cw_nonneg hC (by show kap D * G / 40 / 2 = _; ring) (by linarith) (Real.log_nonneg hlg1) hlg B.L1_nonneg
    B.L1_le (Nat.cast_nonneg _) (by linarith) hnc
  exact g

/-- Link 1's bill is nonnegative. -/
theorem BL_nonneg : 0 ≤ (psPointAtF D G).topBL := by
  have hD := B.D_pos
  have hG := B.G_pos
  have hh := B.h_pos
  have hCw := Cw_nonneg
  have hn0 : (0 : ℝ) < n1 D G := by have := n1_ge_D B; linarith
  show 0 ≤ (1 + Cw * log (2 / (G ^ 2 / (D : ℝ) ^ 4)) ^ 2 / ((h D G / 2) ^ 2 * (n1 D G : ℝ))) *
    (h D G / 2 * (n1 D G : ℝ) / 2 + 12)
  positivity

/-- The reference reads' bill: `G B_ref ≤ c₃ ℓ`. -/
theorem BRef_le : G * (psPointAtF D G).topBRef ≤ Bill.c3 * (ell D G ^ 30 * kap D ^ 17) := by
  have hu := B.kap_ge_one
  have hℓ := one_le_ell B
  have hJ := Jr_le B
  have hN := NrhG_le B
  have hJ0 : (0 : ℝ) ≤ (psPointAtF D G).Jr := Nat.cast_nonneg _
  have hh := B.h_pos
  have hG := B.G_pos
  have hN0 : (0 : ℝ) ≤ ((psPointAtF D G).Nr : ℝ) * h D G * G := by positivity
  show G * (2 * (((psPointAtF D G).Jr : ℝ) * ((psPointAtF D G).Nr : ℝ) * h D G)) ≤ _
  have e : G * (2 * (((psPointAtF D G).Jr : ℝ) * ((psPointAtF D G).Nr : ℝ) * h D G)) =
      2 * ((psPointAtF D G).Jr : ℝ) * (((psPointAtF D G).Nr : ℝ) * h D G * G) := by ring
  rw [e]
  have a := mul_le_mul hJ hN hN0 (by have := B.ell_pos; positivity)
  have m : ell D G ^ 1 * kap D ^ 0 ≤ ell D G ^ 30 * kap D ^ 17 := Bill.mono hℓ hu (by norm_num) (by norm_num)
  simp only [pow_one, pow_zero, mul_one] at m
  unfold Bill.c3
  nlinarith

/-- The reference reads' plays: `n_ref G² ≤ 66·110401 ℓ`. -/
theorem NRefG_le : (psPointAtF D G).topNRef * G ^ 2 ≤ 66 * 110401 * ell D G := by
  have hJ := Jr_le B
  have hN := NrG_le B
  have hN0 : (0 : ℝ) ≤ ((psPointAtF D G).Nr : ℝ) * G ^ 2 := by positivity
  show 2 * (((psPointAtF D G).Jr : ℝ) * ((psPointAtF D G).Nr : ℝ)) * G ^ 2 ≤ _
  have e : 2 * (((psPointAtF D G).Jr : ℝ) * ((psPointAtF D G).Nr : ℝ)) * G ^ 2 =
      2 * ((psPointAtF D G).Jr : ℝ) * (((psPointAtF D G).Nr : ℝ) * G ^ 2) := by ring
  rw [e]
  have a := mul_le_mul hJ hN hN0 (by have := B.ell_pos; positivity)
  linarith

/-- The final phase's plays: `n_fin G² ≤ 2 c_FT ℓ^{17} u^{14}`. -/
theorem NFinG_le : (psPointAtF D G).topNFin * G ^ 2 ≤ 2 * Bill.cFT * (ell D G ^ 17 * kap D ^ 14) := by
  show 2 * (Main.finalT (stage D G).toOctParams : ℝ) * G ^ 2 ≤ _
  have := GFT_le B
  linarith

omit B in
theorem NRef_nonneg : 0 ≤ (psPointAtF D G).topNRef := by
  show 0 ≤ 2 * (((psPointAtF D G).Jr : ℝ) * ((psPointAtF D G).Nr : ℝ))
  positivity

omit B in
theorem NFin_nonneg : 0 ≤ (psPointAtF D G).topNFin := by
  show 0 ≤ 2 * (Main.finalT (stage D G).toOctParams : ℝ)
  positivity

omit B in
theorem NLoop_nonneg : 0 ≤ (psPointAtF D G).topNLoop := by
  show 0 ≤ ((count D G).N : ℝ) *
    ((Count.stagePlaysN (stage D G).toOctParams : ℝ) + 6 * ((solve D G).Nst (solve D G).j1 : ℝ))
  positivity

omit B in
theorem P1_nonneg : 0 ≤ (psPointAtF D G).topP1 := by
  have hCw := Cw_nonneg
  show 0 ≤ Cw / (n1 D G : ℝ) + G ^ 2 / (D : ℝ) ^ 4
  positivity

omit B in
theorem PRef_nonneg : 0 ≤ (psPointAtF D G).topPRef := (Real.exp_pos _).le

theorem BRef_nonneg : 0 ≤ (psPointAtF D G).topBRef := by
  have hh := B.h_pos
  show 0 ≤ 2 * (((psPointAtF D G).Jr : ℝ) * ((psPointAtF D G).Nr : ℝ) * h D G)
  positivity

include A

/-- `log K ≤ 20 (2ℓ)`. -/
theorem logK_le : log (K D G : ℝ) ≤ 20 * (2 * ell D G) := by
  have hD := B.D_pos
  have hl := B.logD_le_ell
  have hℓ := B.ell_ge
  have hK1 : (1 : ℝ) ≤ K D G := one_le_K B A
  have := Real.log_le_log (by linarith) (Scales.K_le_D B A)
  linarith

/-- The solve's second moment at the point: `V G² ≤ c_V ℓ^{22} u^{10}`. -/
theorem VG_le : (solve D G).V * G ^ 2 ≤ Bill.cV * (ell D G ^ 22 * kap D ^ 10) := by
  have hu := B.kap_ge_one
  have hℓ := one_le_ell B
  have hV := solve_V_le (solve D G) (psPointAtF.solveConsts D G) (by linarith) (solveFacts_at B A)
  have hV' : (solve D G).V ≤ 10 ^ 29 * (kap D ^ 6 * R D G ^ 2 + (K D G : ℝ) ^ 2 * R D G ^ 2 + (K D G : ℝ) ^ 3) *
      (2 * ell D G) ^ 4 / (kap D * G / 40) ^ 2 := by
    rw [← D_eq_kap]
    exact hV
  exact Bill.VG_gen B.G_pos hu hℓ (Scales.R_pos B).le (R_le_poly' B) (Nat.cast_nonneg _) (K_le_poly B A) hV'

/-- The top level's run at the point: `N_{j₁} G² ≤ c_N ℓ^{25} u^{16}`. -/
theorem NstG_le : ((solve D G).Nst (solve D G).j1 : ℝ) * G ^ 2 ≤ Bill.cN * (ell D G ^ 25 * kap D ^ 16) := by
  have hu := B.kap_ge_one
  have hℓ := one_le_ell B
  have hN := solve_Nst_le (solve D G) (psPointAtF.solveConsts D G) (solve_valid B A) (by linarith) (logK_le B A)
    (solveFacts_at B A)
  have hV1 := solve_V_ge_one (solve D G) (solve_valid B A) (solveFacts_at B A)
  exact Bill.Nst_gen B.G_pos B.G_le_one hu hℓ (by linarith) (Nat.cast_nonneg _) (K_le_poly B A) (VG_le B A) hN

/-- The count's length: `N ≤ 28 K`. -/
theorem N_le : ((count D G).N : ℝ) ≤ 28 * (K D G : ℝ) := by
  have hK := one_le_K B A
  show (⌈27 * (K D G : ℝ)⌉₊ : ℝ) ≤ _
  have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 27 * (K D G : ℝ))).le
  linarith

theorem N_le_poly : ((count D G).N : ℝ) ≤ 280 * (ell D G * kap D ^ 3) := by
  have := N_le B A
  have := K_le_poly B A
  linarith

/-- The loop's plays: `n_loop G² ≤ c_L ℓ^{26} u^{19}`. -/
theorem NLoopG_le : (psPointAtF D G).topNLoop * G ^ 2 ≤ Bill.cL * (ell D G ^ 26 * kap D ^ 19) := by
  show ((count D G).N : ℝ) *
    ((Count.stagePlaysN (stage D G).toOctParams : ℝ) + 6 * ((solve D G).Nst (solve D G).j1 : ℝ)) * G ^ 2 ≤ _
  exact Bill.loop_gen B.kap_ge_one (one_le_ell B) (N_le_poly B A) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (GSP_le B) (NstG_le B A)

/-- The later phases' plays: `(n_ref + n_loop + n_fin) G² ≤ c_S ℓ^{26} u^{19}`. -/
theorem SG_le : ((psPointAtF D G).topNRef + (psPointAtF D G).topNLoop + (psPointAtF D G).topNFin) * G ^ 2 ≤
    Bill.cS * (ell D G ^ 26 * kap D ^ 19) := by
  have hu := B.kap_ge_one
  have hℓ := one_le_ell B
  have a := NRefG_le B
  have b := NLoopG_le B A
  have c := NFinG_le B
  have m1 : ell D G ^ 1 * kap D ^ 0 ≤ ell D G ^ 26 * kap D ^ 19 := Bill.mono hℓ hu (by norm_num) (by norm_num)
  have m2 : ell D G ^ 17 * kap D ^ 14 ≤ ell D G ^ 26 * kap D ^ 19 := Bill.mono hℓ hu (by norm_num) (by norm_num)
  simp only [pow_one, pow_zero, mul_one] at m1
  have hcFT := Bill.cFT_nonneg
  have m3 := mul_le_mul_of_nonneg_left m2 (by positivity : (0 : ℝ) ≤ 2 * Bill.cFT)
  unfold Bill.cS
  linarith

theorem SG_le' : ((psPointAtF D G).topNLoop + (psPointAtF D G).topNFin) * G ^ 2 ≤
    Bill.cS * (ell D G ^ 26 * kap D ^ 19) := by
  have := SG_le B A
  have h0 : 0 ≤ (psPointAtF D G).topNRef * G ^ 2 := mul_nonneg (NRef_nonneg (D := D) (G := G)) (sq_nonneg _)
  linarith

/-- The plays off link 1's good event: `G · 2 (n_ref + n_loop + n_fin) p₁ ≤ 2 c_S (C_w + 1) ℓ^{30} u^{17}`. -/
theorem row2 : G * (2 * ((psPointAtF D G).topNRef + (psPointAtF D G).topNLoop + (psPointAtF D G).topNFin) *
    (psPointAtF D G).topP1) ≤ 2 * Bill.cS * (Cw + 1) * (ell D G ^ 30 * kap D ^ 17) := by
  have a := NRef_nonneg (D := D) (G := G)
  have b := NLoop_nonneg (D := D) (G := G)
  have c := NFin_nonneg (D := D) (G := G)
  exact Bill.row_gen (by linarith) (P1_nonneg (D := D) (G := G)) B.G_pos B.G_le_one B.kap_ge_one (one_le_ell B)
    Bill.cS_nonneg (by have := Cw_nonneg; linarith) (SG_le B A) (P1u_le B)

/-- The plays off the reference's good event: `G · 2 (n_loop + n_fin) p_ref ≤ 2 c_S ℓ^{30} u^{17}`. -/
theorem row4 : G * (2 * ((psPointAtF D G).topNLoop + (psPointAtF D G).topNFin) * (psPointAtF D G).topPRef) ≤
    2 * Bill.cS * 1 * (ell D G ^ 30 * kap D ^ 17) := by
  have b := NLoop_nonneg (D := D) (G := G)
  have c := NFin_nonneg (D := D) (G := G)
  exact Bill.row_gen (by linarith) (PRef_nonneg (D := D) (G := G)) B.G_pos B.G_le_one B.kap_ge_one (one_le_ell B)
    Bill.cS_nonneg zero_le_one (SG_le' B A) (by rw [one_mul]; exact PRefu_le B)

/-- The count's expected level at the point: `0 ≤ P̄/(c_A K²) ≤ 10⁵`, `0 ≤ C_y ≤ 3·10⁵`. -/
theorem levelB_at (F : FailAbs D) : 0 ≤ (count D G).levelB ∧ (count D G).levelB ≤ 10 ^ 5 ∧
    0 ≤ (count D G).Cy ∧ (count D G).Cy ≤ 3 * 10 ^ 5 :=
  levelB_le_of (count_valid B A) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (vmax_le (one_le_K B A)) (N_le B A)
    (N_pstmax_le B A F)

theorem rate_nonneg : 0 ≤ (solve D G).rate := by
  have hK := one_le_K B A
  have hh := B.h_pos
  show 0 ≤ h D G * (3 / 2 + 1 + 4 + 3 * ((solve D G).ell : ℝ) * ((solve D G).Z + (solve D G).Δ0))
  have : 0 ≤ (solve D G).Z := by
    show 0 ≤ 1 / (K D G : ℝ) + 3 * (solve D G).Δ0
    have : 0 ≤ (solve D G).Δ0 := Real.sqrt_nonneg _
    positivity
  have : 0 ≤ (solve D G).Δ0 := Real.sqrt_nonneg _
  positivity

theorem plays_nonneg : 0 ≤ (solve D G).playsBound := by
  have hK := one_le_K B A
  have hLg := Lg_nonneg (solve D G) rfl rfl (solve D G).j1
  have hV : 0 ≤ (solve D G).V := by
    unfold Persp.PSParams.V
    have : (0 : ℝ) < (solve D G).cρ := by show (0 : ℝ) < (8 / 10 ^ 6) ^ 2; norm_num
    have : (0 : ℝ) < (solve D G).cσ := by show (0 : ℝ) < 1; norm_num
    positivity
  unfold Persp.PSParams.playsBound
  have : (0 : ℝ) < (solve D G).c := by show (0 : ℝ) < 1 / 10 ^ 11; norm_num
  have : (0 : ℝ) < (solve D G).ω := by show (0 : ℝ) < (4 / 10 ^ 6) ^ 2; norm_num
  positivity

/-- **The loop's bill**: `G B_loop ≤ c₅ ℓ^{30} u^{17}`. -/
theorem billB_le (F : FailAbs D) : G * (psPointAtF D G).count.billB ≤ Bill.c5 * (ell D G ^ 30 * kap D ^ 17) := by
  obtain ⟨-, -, hCy0, hCy⟩ := levelB_at B A F
  have hs1 : 1 ≤ 2 * ell D G := by have := one_le_ell B; linarith
  have hr := solve_rate_le (solve D G) (psPointAtF.solveConsts D G) hs1 (solveFacts_at B A)
  have hpl := solve_plays_le (solve D G) (psPointAtF.solveConsts D G) (solve_valid B A) hs1 (logK_le B A)
    (solveFacts_at B A)
  have hV1 := solve_V_ge_one (solve D G) (solve_valid B A) (solveFacts_at B A)
  have hC0 : 1 ≤ C0 D G := by have := B.C0_ge; linarith
  show G * (((count D G).N : ℝ) * ((Count.stagePlaysN (stage D G).toOctParams : ℝ) * (29 / 60 * G / C0 D G) +
    (Count.stagePlaysN (stage D G).toOctParams : ℝ) * (11 / 5 * G) * (count D G).Cy +
    (solve D G).rate * (solve D G).playsBound)) ≤ _
  exact Bill.billB_gen B.G_pos B.kap_ge_one (one_le_ell B) (N_le_poly B A) (Nat.cast_nonneg _) (GSP_le B) hC0 hCy0
    hCy (rate_nonneg B A) (plays_nonneg B A) hr hpl (by linarith) (VG_le B A) (K_le_poly B A) rfl

theorem billB_nonneg (F : FailAbs D) : 0 ≤ (psPointAtF D G).count.billB := by
  obtain ⟨-, -, hCy0, -⟩ := levelB_at B A F
  have hG := B.G_pos
  have hC0 := B.C0_pos
  have hr := rate_nonneg B A
  have hp := plays_nonneg B A
  show 0 ≤ ((count D G).N : ℝ) * ((Count.stagePlaysN (stage D G).toOctParams : ℝ) * (29 / 60 * G / C0 D G) +
    (Count.stagePlaysN (stage D G).toOctParams : ℝ) * (11 / 5 * G) * (count D G).Cy +
    (solve D G).rate * (solve D G).playsBound)
  positivity

/-- **The final phase's bill**: `G B_fin ≤ c₆ ℓ^{30} u^{17}`. -/
theorem BFin_le (F : FailAbs D) : G * (psPointAtF D G).topBFin ≤ Bill.c6 * (ell D G ^ 30 * kap D ^ 17) := by
  obtain ⟨hl0, hl, -, -⟩ := levelB_at B A F
  have hFT := GFT_le B
  have hu := B.kap_ge_one
  have hℓ := one_le_ell B
  have hκ := B.kap_pos
  have hℓ0 := B.ell_pos
  have hcFT := Bill.cFT_nonneg
  show G * ((Main.finalT (stage D G).toOctParams : ℝ) * (2.12 * G * (count D G).levelB + 0.01335 * G)) ≤ _
  have e : G * ((Main.finalT (stage D G).toOctParams : ℝ) * (2.12 * G * (count D G).levelB + 0.01335 * G)) =
      (G ^ 2 * (Main.finalT (stage D G).toOctParams : ℝ)) * (2.12 * (count D G).levelB + 0.01335) := by ring
  rw [e]
  have h1 : 2.12 * (count D G).levelB + 0.01335 ≤ (212001 : ℝ) := by norm_num at hl ⊢; linarith
  have h0 : 0 ≤ 2.12 * (count D G).levelB + 0.01335 := by positivity
  have h2 := mul_le_mul hFT h1 h0 (by positivity)
  have m : ell D G ^ 17 * kap D ^ 14 ≤ ell D G ^ 30 * kap D ^ 17 := Bill.mono hℓ hu (by norm_num) (by norm_num)
  have m2 := mul_le_mul_of_nonneg_left m hcFT
  unfold Bill.c6
  linarith

theorem BFin_nonneg (F : FailAbs D) : 0 ≤ (psPointAtF D G).topBFin := by
  obtain ⟨hl0, -, -, -⟩ := levelB_at B A F
  have hG := B.G_pos
  show 0 ≤ (Main.finalT (stage D G).toOctParams : ℝ) * (2.12 * G * (count D G).levelB + 0.01335 * G)
  positivity

/-- **The bill at the point**: `0 ≤ topBill12` and `G topBill12 ≤ C_S D^{17/6} ℓ^{30}`. -/
theorem bill_at (F : FailAbs D) : 0 ≤ (psPointAtF D G).topBill12 ∧
    G * (psPointAtF D G).topBill12 ≤ Bill.CS * (D : ℝ) ^ (17 / 6 : ℝ) * log (2 * D / G) ^ 30 := by
  have hD17 : (D : ℝ) ^ (17 / 6 : ℝ) = kap D ^ 17 := by
    unfold kap
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hl : log (2 * D / G) = ell D G := rfl
  rw [hD17, hl]
  have r1 := BL_le B
  have r2 := row2 B A
  have r3 := BRef_le B
  have r4 := row4 B A
  have r5 := billB_le B A F
  have r6 := BFin_le B A F
  have n1 := BL_nonneg B
  have n2 := NRef_nonneg (D := D) (G := G)
  have n3 := NLoop_nonneg (D := D) (G := G)
  have n4 := NFin_nonneg (D := D) (G := G)
  have n5 := P1_nonneg (D := D) (G := G)
  have n6 := BRef_nonneg B
  have n7 := PRef_nonneg (D := D) (G := G)
  have n8 := billB_nonneg B A F
  have n9 := BFin_nonneg B A F
  have q1 : 0 ≤ 2 * ((psPointAtF D G).topNRef + (psPointAtF D G).topNLoop + (psPointAtF D G).topNFin) *
      (psPointAtF D G).topP1 := by positivity
  have q2 : 0 ≤ 2 * ((psPointAtF D G).topNLoop + (psPointAtF D G).topNFin) * (psPointAtF D G).topPRef := by
    positivity
  have hCS : Bill.CS = Bill.c1 + 2 * Bill.cS * (Cw + 1) + Bill.c3 + 2 * Bill.cS * 1 + Bill.c5 + Bill.c6 := rfl
  unfold PSPoint.topBill12
  refine ⟨by linarith, ?_⟩
  rw [hCS]
  linarith

end Shares

end PSAtF

/-- **The bill of the run by route PS at every large dimension**: `0 ≤ topBill12` and
`G topBill12 ≤ C_S D^{17/6} log(2D/G)^{30}`, uniformly in `G` in the middle range. -/
theorem eventually12_billF : Eventually12 fun D G => 0 ≤ (psPointAtF D G).topBill12 ∧
    G * (psPointAtF D G).topBill12 ≤ PSAtF.Bill.CS * (D : ℝ) ^ (17 / 6 : ℝ) * log (2 * D / G) ^ 30 :=
  ((PSAtF.eventually12_base.and PSAtF.eventually12_absorb).and PSAtF.eventually12_failAbs).mono
    fun _ _ h => PSAtF.Shares.bill_at h.1.1 h.1.2 h.2

end BcoDim.PMain
