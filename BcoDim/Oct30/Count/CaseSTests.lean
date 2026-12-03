/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSBounds

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the bills and the reads of the geometric tests in monomials

Case S, the price. The bill `geomCt` of one geometric test at the picked numbers
(`geomCt_gW_le`) is at most `A u⁸ Λ⁴/w` (`SRange.geomCt_le`) once its reads `m ≤ A_m Λ`, its band `w ≤ A_W W`, its
cap `max(b, W) ≤ A_b u⁴ Λ²`, its window `lo + c ≤ κ W` and its bad event `δ ≤ w` (the algebra: `gc_alg`); its reads
are at most `A u⁴ Λ²/w²` (`SRange.geomN_le`). The three tests of Case S at the numbers of `sQ` and `sTopS`: the test
of a sub-leader (`SRange.OCt_le`, `SRange.NO_le`), the check of a level (`SRange.LCt_le`, `SRange.NC_le`), the top
test (`SRange.TopCt_le`, `SRange.NTop_le`); the repetitions `R_j ≤ c_R Λ` (`SRange.Rj_le`) and `R ≤ 2 Λ`
(`SRange.Rtop_le`).
-/

open MeasureTheory Real
open scoped ENNReal

namespace BcoDim.Oct30.Count

open Anchor

variable {D : ℕ}

/-- The constant of the bill of one geometric test. -/
noncomputable def gcA (Am AW Ab κ : ℝ) : ℝ :=
  17 * Am * AW + 9 * Ab + 16 / 3 * Am * AW * κ + 4 * Ab * κ + 16 / 3 * Am * AW * AW * Ab + 4 * Ab ^ 2 * AW + Ab

lemma gcA_nonneg {Am AW Ab κ : ℝ} (hAm : 0 ≤ Am) (hAW : 0 ≤ AW) (hAb : 0 ≤ Ab) (hκ : 0 ≤ κ) :
    0 ≤ gcA Am AW Ab κ := by unfold gcA; positivity

/-- The algebra of the bill of one geometric test (`U = u⁸ Λ⁴`, `L = Λ`, `M = max(b, W)`, `lc = lo + c`). -/
lemma gc_alg {m W M lc δr w L U Am AW Ab κ : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ Am * L) (hW : 0 < W)
    (hwW : w ≤ AW * W) (hM0 : 0 ≤ M) (hM : M ≤ Ab * U) (hLM : L * M ≤ Ab * U) (hMM : M ^ 2 ≤ Ab ^ 2 * U)
    (hL : L ≤ U) (hlc0 : 0 ≤ lc) (hlc : lc ≤ κ * W) (hδ0 : 0 ≤ δr) (hδ : δr ≤ w) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hAm : 0 ≤ Am) (hAW : 0 ≤ AW) (hκ : 0 ≤ κ) :
    (17 * m / W + 9 * M + 16 / 3 * m * lc / W ^ 2 + 4 * M * lc / W +
      (16 * m / (3 * W ^ 2) + 4 * M / W + 1) * M * δr) * w ≤ gcA Am AW Ab κ * U := by
  have hW0 : W ≠ 0 := hW.ne'
  have hb : w / W ≤ AW := (div_le_iff₀ hW).2 hwW
  have hb0 : 0 ≤ w / W := div_nonneg hw0.le hW.le
  have hc : lc / W ≤ κ := (div_le_iff₀ hW).2 hlc
  have hc0 : 0 ≤ lc / W := div_nonneg hlc0 hW.le
  have hd : δr / W ≤ AW := (div_le_div_of_nonneg_right hδ hW.le).trans hb
  have hd0 : 0 ≤ δr / W := div_nonneg hδ0 hW.le
  have ha : m / W * w ≤ Am * AW * L := by
    rw [show m / W * w = m * (w / W) by ring]
    calc m * (w / W) ≤ (Am * L) * AW := mul_le_mul hm hb hb0 (hm0.trans hm)
      _ = Am * AW * L := by ring
  have ha0 : 0 ≤ m / W * w := mul_nonneg (div_nonneg hm0 hW.le) hw0.le
  have hAL : 0 ≤ Am * AW * L := ha0.trans ha
  have e : (17 * m / W + 9 * M + 16 / 3 * m * lc / W ^ 2 + 4 * M * lc / W +
      (16 * m / (3 * W ^ 2) + 4 * M / W + 1) * M * δr) * w =
      17 * (m / W * w) + 9 * (M * w) + 16 / 3 * ((m / W * w) * (lc / W)) + 4 * (M * (lc / W) * w) +
      16 / 3 * ((m / W * w) * M * (δr / W)) + 4 * (M ^ 2 * (δr / W) * w) + M * δr * w := by
    field_simp
    ring
  rw [e]
  have t2 : M * w ≤ M := mul_le_of_le_one_right hM0 hw1
  have t3 : (m / W * w) * (lc / W) ≤ Am * AW * L * κ := mul_le_mul ha hc hc0 hAL
  have t4 : M * (lc / W) * w ≤ M * κ := by
    calc M * (lc / W) * w ≤ M * κ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc hM0) hw1 hw0.le (mul_nonneg hM0 hκ)
      _ = M * κ := mul_one _
  have t5 : (m / W * w) * M * (δr / W) ≤ Am * AW * L * M * AW :=
    mul_le_mul (mul_le_mul_of_nonneg_right ha hM0) hd hd0 (mul_nonneg hAL hM0)
  have t6 : M ^ 2 * (δr / W) * w ≤ M ^ 2 * AW := by
    calc M ^ 2 * (δr / W) * w ≤ M ^ 2 * AW * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd (sq_nonneg M)) hw1 hw0.le (mul_nonneg (sq_nonneg M) hAW)
      _ = M ^ 2 * AW := mul_one _
  have t7 : M * δr * w ≤ M := by
    have h1 : δr * w ≤ 1 * 1 := mul_le_mul (hδ.trans hw1) hw1 hw0.le zero_le_one
    calc M * δr * w = M * (δr * w) := by ring
      _ ≤ M * (1 * 1) := mul_le_mul_of_nonneg_left h1 hM0
      _ = M := by ring
  have u1 : Am * AW * L ≤ Am * AW * U := mul_le_mul_of_nonneg_left hL (mul_nonneg hAm hAW)
  have u2 : Am * AW * κ * L ≤ Am * AW * κ * U := mul_le_mul_of_nonneg_left hL (mul_nonneg (mul_nonneg hAm hAW) hκ)
  have u3 : κ * M ≤ κ * (Ab * U) := mul_le_mul_of_nonneg_left hM hκ
  have u4 : Am * AW * AW * (L * M) ≤ Am * AW * AW * (Ab * U) := mul_le_mul_of_nonneg_left hLM (mul_nonneg (mul_nonneg hAm hAW) hAW)
  have u5 : AW * M ^ 2 ≤ AW * (Ab ^ 2 * U) := mul_le_mul_of_nonneg_left hMM hAW
  unfold gcA
  linarith

/-- The reads of a geometric test at the picked numbers: `N ≤ 16 m/(3 W²) + L + 1`. -/
lemma geomVP_gW_N_le {lo hi W b m : ℝ} (hW : 0 < W) (hm : 0 ≤ m) :
    ((geomVP lo hi (gW W b) m (gL W b)).N : ℝ) ≤ 16 * m / (3 * W ^ 2) + gL W b + 1 := by
  refine (geomVP_N_le hm).trans (le_of_eq ?_)
  have hW0 : W ≠ 0 := hW.ne'
  have h2 : (2 : ℝ) ^ gL W b ≠ 0 := by positivity
  unfold gW
  rw [pow_succ (2 : ℝ) (gL W b)]
  field_simp
  ring

/-- `2 (L + 1) e^{-m/2} ≤ δ` at `m = mReps R L δ`. -/
lemma two_L_exp_mReps {R L : ℕ} (hR : 1 ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    2 * ((L : ℝ≥0∞) + 1) * ENNReal.ofReal (exp (-mReps R L δ / 2)) ≤ ENNReal.ofReal δ := by
  rw [exp_mReps hR hδ]
  have e : (2 : ℝ≥0∞) * ((L : ℝ≥0∞) + 1) = ENNReal.ofReal (2 * (L + 1)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hR0 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [e, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show 2 * ((L : ℝ) + 1) * (δ / (12 * R * (L + 1))) = δ / (6 * R) by field_simp; ring]
  exact div_le_self hδ.le (by linarith)

/-! ### The constants -/

/-- `R_j ≤ c_R Λ`. -/
noncomputable def cbR (k : LGConst) : ℝ := log (200 * (400000 * (kNine * kS k) ^ 2) ^ 2) + 13

/-- `L_t ≤ c_{Lt} Y⁷` for the test of a sub-leader. -/
noncomputable def cbLt (k : LGConst) : ℝ := 4 * (9 * (kNine * kS k)) * 8547

/-- `m ≤ c_{mo} Λ` for the test of a sub-leader. -/
noncomputable def cbMo (k : LGConst) : ℝ :=
  2 * (log (12 * cbR k * (cbLt k + 1) * (100 * (400000 * (kNine * kS k) ^ 2) ^ 2)) + 22)

/-- `L_c ≤ c_{Lc} Y⁷` for the check of a level. -/
noncomputable def cbLc (k : LGConst) : ℝ := 4 * (23 * (kNine * kS k)) * 10400

/-- `m_c ≤ c_{mc} Λ` for the check of a level. -/
noncomputable def cbMc (k : LGConst) : ℝ := 2 * (log (2 * (cbLc k + 1) * 14400) + 8)

/-- The cap of the top test, `max(b, w) ≤ c_{bt} u⁴ Λ²`. -/
noncomputable def cbBt (k : LGConst) : ℝ := 2 + 8 * kS1 k

/-- `m ≤ c_{mt} Λ` for the top test. -/
noncomputable def cbMt (k : LGConst) : ℝ := 2 * (log (24 * (4 * cbBt k + 1)) + 11)

lemma kS1_nonneg (k : LGConst) : 0 ≤ kS1 k := by unfold kS1; positivity

lemma one_le_cbR {k : LGConst} (hk : k.Valid) : 1 ≤ cbR k := by
  have hb := one_le_kb hk
  have h1 : (1 : ℝ) ≤ (400000 * (kNine * kS k) ^ 2) ^ 2 := one_le_pow₀ (by nlinarith)
  have : 0 ≤ log (200 * (400000 * (kNine * kS k) ^ 2) ^ 2) := Real.log_nonneg (by linarith)
  unfold cbR
  linarith

lemma cbLt_nonneg {k : LGConst} (hk : k.Valid) : 0 ≤ cbLt k := by
  have hb := one_le_kb hk
  unfold cbLt
  positivity

lemma cbLc_nonneg {k : LGConst} (hk : k.Valid) : 0 ≤ cbLc k := by
  have hb := one_le_kb hk
  unfold cbLc
  positivity

lemma cbMo_nonneg {k : LGConst} (hk : k.Valid) : 0 ≤ cbMo k := by
  have hb := one_le_kb hk
  have hR := one_le_cbR hk
  have hL := cbLt_nonneg hk
  have h1 : (1 : ℝ) ≤ (400000 * (kNine * kS k) ^ 2) ^ 2 := one_le_pow₀ (by nlinarith)
  have h2 : (1 : ℝ) ≤ 12 * cbR k * (cbLt k + 1) * (100 * (400000 * (kNine * kS k) ^ 2) ^ 2) := by
    have h3 : (1 : ℝ) ≤ 12 * cbR k * (cbLt k + 1) := by nlinarith
    nlinarith
  have := Real.log_nonneg h2
  unfold cbMo
  linarith

lemma cbMc_nonneg {k : LGConst} (hk : k.Valid) : 0 ≤ cbMc k := by
  have hL := cbLc_nonneg hk
  have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (cbLc k + 1) * 14400 by nlinarith)
  unfold cbMc
  linarith

lemma cbBt_nonneg (k : LGConst) : 0 ≤ cbBt k := by
  have := kS1_nonneg k
  unfold cbBt
  linarith

lemma cbMt_nonneg (k : LGConst) : 0 ≤ cbMt k := by
  have := cbBt_nonneg k
  have := Real.log_nonneg (show (1 : ℝ) ≤ 24 * (4 * cbBt k + 1) by nlinarith)
  unfold cbMt
  linarith

section Tests

variable {k : LGConst} {C : ℝ} {a : ℕ} {G δL : ℝ} (R : SRange k C a D G δL)
include R

lemma SRange.U_ge : log (sY D G δL) ≤ sU8 D ^ 8 * log (sY D G δL) ^ 4 ∧
    sU8 D ^ 4 * log (sY D G δL) ^ 2 ≤ sU8 D ^ 8 * log (sY D G δL) ^ 4 ∧
    log (sY D G δL) * (sU8 D ^ 4 * log (sY D G δL) ^ 2) ≤ sU8 D ^ 8 * log (sY D G δL) ^ 4 := by
  have hu := R.one_le_u
  have hΛ := R.one_le_Λ
  have h48 : sU8 D ^ 4 ≤ sU8 D ^ 8 := pow_le_pow_right₀ hu (by norm_num)
  have h18 : 1 ≤ sU8 D ^ 8 := one_le_pow₀ hu
  have h14 : log (sY D G δL) ≤ log (sY D G δL) ^ 4 := by
    calc log (sY D G δL) = log (sY D G δL) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hΛ (by norm_num)
  have h24 : log (sY D G δL) ^ 2 ≤ log (sY D G δL) ^ 4 := pow_le_pow_right₀ hΛ (by norm_num)
  have h34 : log (sY D G δL) ^ 3 ≤ log (sY D G δL) ^ 4 := pow_le_pow_right₀ hΛ (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · calc log (sY D G δL) = 1 * log (sY D G δL) := (one_mul _).symm
      _ ≤ sU8 D ^ 8 * log (sY D G δL) ^ 4 := mul_le_mul h18 h14 (by linarith) (by positivity)
  · exact mul_le_mul h48 h24 (by positivity) (by positivity)
  · calc log (sY D G δL) * (sU8 D ^ 4 * log (sY D G δL) ^ 2) = sU8 D ^ 4 * log (sY D G δL) ^ 3 := by ring
      _ ≤ _ := mul_le_mul h48 h34 (pow_nonneg (by linarith) 3) (by positivity)

lemma SRange.inv_Y_le_w : 1 / sY D G δL ≤ topKappa2 D * G := by
  have h := R.inv_w_le_Y
  have hw := R.w_pos
  have hY := R.Y_pos
  rw [div_le_iff₀ hw] at h
  rw [div_le_iff₀ hY]
  linarith

/-- **The bill of one geometric test** at the picked numbers: `A u⁸ Λ⁴/w`. -/
lemma SRange.geomCt_le {W b lo c m Am AW Ab κ δr : ℝ} {δ : ℝ≥0∞} (hW : 0 < W) (hb : 0 ≤ b) (hm0 : 0 ≤ m)
    (hm : m ≤ Am * log (sY D G δL)) (hwW : topKappa2 D * G ≤ AW * W)
    (hM : max b W ≤ Ab * (sU8 D ^ 4 * log (sY D G δL) ^ 2)) (hlc0 : 0 ≤ lo + c) (hlc : lo + c ≤ κ * W)
    (hδ : δ ≤ ENNReal.ofReal δr) (hδ0 : 0 ≤ δr) (hδr : δr ≤ topKappa2 D * G) (hAm : 0 ≤ Am) (hAW : 0 ≤ AW)
    (hAb : 0 ≤ Ab) (hκ : 0 ≤ κ) :
    geomCt lo (gW W b) m (gL W b) c b δ ≤ ENNReal.ofReal (sMon D G δL (gcA Am AW Ab κ) 8 4 1) := by
  obtain ⟨hU1, hU2, hU3⟩ := R.U_ge
  have hM0 : 0 ≤ max b W := le_max_of_le_left hb
  have hΛ := R.one_le_Λ
  have e1 : 0 ≤ 17 * m / W := div_nonneg (by linarith) hW.le
  have e2 : 0 ≤ 16 / 3 * m * (lo + c) / W ^ 2 := div_nonneg (mul_nonneg (by linarith) hlc0) (by positivity)
  have e3 : 0 ≤ 4 * max b W * (lo + c) / W := div_nonneg (mul_nonneg (by linarith) hlc0) hW.le
  have e4 : 0 ≤ 16 * m / (3 * W ^ 2) := div_nonneg (by linarith) (by positivity)
  have e5 : 0 ≤ 4 * max b W / W := div_nonneg (by linarith) hW.le
  have hX1 : 0 ≤ 17 * m / W + 9 * max b W + 16 / 3 * m * (lo + c) / W ^ 2 + 4 * max b W * (lo + c) / W := by
    linarith
  have hX2 : 0 ≤ 16 * m / (3 * W ^ 2) + 4 * max b W / W + 1 := by linarith
  have hLM : log (sY D G δL) * max b W ≤ Ab * (sU8 D ^ 8 * log (sY D G δL) ^ 4) := by
    calc log (sY D G δL) * max b W ≤ log (sY D G δL) * (Ab * (sU8 D ^ 4 * log (sY D G δL) ^ 2)) :=
          mul_le_mul_of_nonneg_left hM (by linarith)
      _ = Ab * (log (sY D G δL) * (sU8 D ^ 4 * log (sY D G δL) ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hU3 hAb
  have hMM : max b W ^ 2 ≤ Ab ^ 2 * (sU8 D ^ 8 * log (sY D G δL) ^ 4) := by
    calc max b W ^ 2 ≤ (Ab * (sU8 D ^ 4 * log (sY D G δL) ^ 2)) ^ 2 := pow_le_pow_left₀ hM0 hM 2
      _ = _ := by ring
  refine (geomCt_gW_le hW hb hm0 hlc0 δ).trans ?_
  calc _ ≤ ENNReal.ofReal (17 * m / W + 9 * max b W + 16 / 3 * m * (lo + c) / W ^ 2 +
          4 * max b W * (lo + c) / W) +
        ENNReal.ofReal (16 * m / (3 * W ^ 2) + 4 * max b W / W + 1) * ENNReal.ofReal (max b W) *
          ENNReal.ofReal δr := by gcongr
    _ = ENNReal.ofReal (17 * m / W + 9 * max b W + 16 / 3 * m * (lo + c) / W ^ 2 + 4 * max b W * (lo + c) / W +
        (16 * m / (3 * W ^ 2) + 4 * max b W / W + 1) * max b W * δr) := by
      rw [← ENNReal.ofReal_mul hX2, ← ENNReal.ofReal_mul (mul_nonneg hX2 hM0),
        ← ENNReal.ofReal_add hX1 (mul_nonneg (mul_nonneg hX2 hM0) hδ0)]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal (R.le_sMon ?_)
      rw [pow_one]
      refine (gc_alg hm0 hm hW hwW hM0 (hM.trans (mul_le_mul_of_nonneg_left hU2 hAb)) hLM hMM hU1 hlc0 hlc
        hδ0 hδr R.w_pos R.κG1 hAm hAW hκ).trans (le_of_eq ?_)
      ring

/-- **The reads of one geometric test** at the picked numbers: `A u⁴ Λ²/w²`. -/
lemma SRange.geomN_le {lo hi W b m Am AW Ab : ℝ} (hW : 0 < W) (hm0 : 0 ≤ m) (hm : m ≤ Am * log (sY D G δL))
    (hwW : topKappa2 D * G ≤ AW * W) (hM : max b W ≤ Ab * (sU8 D ^ 4 * log (sY D G δL) ^ 2))
    (hAm : 0 ≤ Am) (hAW : 0 ≤ AW) (hAb : 0 ≤ Ab) :
    ((geomVP lo hi (gW W b) m (gL W b)).N : ℝ) ≤ sMon D G δL (16 / 3 * Am * AW ^ 2 + 4 * Ab * AW + 1) 4 2 2 := by
  refine (geomVP_gW_N_le hW hm0).trans (R.le_sMon ?_)
  have hL := gL_le (b := b) hW
  have hw := R.w_pos
  have hw1 := R.κG1
  have hu := R.one_le_u
  have hΛ := R.one_le_Λ
  have hM0 : 0 ≤ max b W := le_max_of_le_right hW.le
  have hb : topKappa2 D * G / W ≤ AW := (div_le_iff₀ hW).2 hwW
  have hb0 : 0 ≤ topKappa2 D * G / W := div_nonneg hw.le hW.le
  have hU0 : 1 ≤ sU8 D ^ 4 * log (sY D G δL) ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (one_le_pow₀ hΛ)
  have hU1 : log (sY D G δL) ≤ sU8 D ^ 4 * log (sY D G δL) ^ 2 := by
    calc log (sY D G δL) = 1 * log (sY D G δL) ^ 1 := by ring
      _ ≤ _ := mul_le_mul (one_le_pow₀ hu) (pow_le_pow_right₀ hΛ (by norm_num)) (pow_nonneg (by linarith) 1) (by positivity)
  have e1 : 16 * m / (3 * W ^ 2) * (topKappa2 D * G) ^ 2 = 16 / 3 * (m * (topKappa2 D * G / W) ^ 2) := by
    field_simp
  have t1 : m * (topKappa2 D * G / W) ^ 2 ≤ Am * log (sY D G δL) * AW ^ 2 :=
    mul_le_mul hm (pow_le_pow_left₀ hb0 hb 2) (by positivity) (hm0.trans hm)
  have t1' : Am * log (sY D G δL) * AW ^ 2 ≤ Am * AW ^ 2 * (sU8 D ^ 4 * log (sY D G δL) ^ 2) := by
    calc Am * log (sY D G δL) * AW ^ 2 = Am * AW ^ 2 * log (sY D G δL) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hU1 (mul_nonneg hAm (sq_nonneg AW))
  have t2 : (gL W b : ℝ) * (topKappa2 D * G) ^ 2 ≤ 4 * max b W * (topKappa2 D * G / W) * (topKappa2 D * G) := by
    calc (gL W b : ℝ) * (topKappa2 D * G) ^ 2 ≤ 4 * max b W / W * (topKappa2 D * G) ^ 2 :=
          mul_le_mul_of_nonneg_right hL (sq_nonneg _)
      _ = _ := by ring
  have hAbU : 0 ≤ 4 * (Ab * (sU8 D ^ 4 * log (sY D G δL) ^ 2)) := mul_nonneg (by norm_num) (mul_nonneg hAb (by positivity))
  have t2' : 4 * max b W * (topKappa2 D * G / W) * (topKappa2 D * G) ≤
      4 * (Ab * (sU8 D ^ 4 * log (sY D G δL) ^ 2)) * AW * 1 :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num)) hb hb0 hAbU) hw1 hw.le
      (mul_nonneg hAbU hAW)
  have t3 : (topKappa2 D * G) ^ 2 ≤ 1 := pow_le_one₀ hw.le hw1
  have e2 : (16 * m / (3 * W ^ 2) + (gL W b : ℝ) + 1) * (topKappa2 D * G) ^ 2 =
      16 * m / (3 * W ^ 2) * (topKappa2 D * G) ^ 2 + (gL W b : ℝ) * (topKappa2 D * G) ^ 2 +
        (topKappa2 D * G) ^ 2 := by ring
  rw [e2, e1]
  have e3 : (16 / 3 * Am * AW ^ 2 + 4 * Ab * AW + 1) * sU8 D ^ 4 * log (sY D G δL) ^ 2 =
      16 / 3 * (Am * AW ^ 2 * (sU8 D ^ 4 * log (sY D G δL) ^ 2)) +
        4 * (Ab * (sU8 D ^ 4 * log (sY D G δL) ^ 2)) * AW * 1 + sU8 D ^ 4 * log (sY D G δL) ^ 2 := by ring
  rw [e3]
  linarith

/-- `1/W ≤ A_W Y` and `max(b, W) ≤ A_b Y⁶` give `L ≤ 4 A_b A_W Y⁷`. -/
lemma SRange.gL_le_Y {W b AW Ab : ℝ} (hW : 0 < W) (hwW : topKappa2 D * G ≤ AW * W)
    (hM : max b W ≤ Ab * (sU8 D ^ 4 * log (sY D G δL) ^ 2)) (hAW : 0 ≤ AW) (hAb : 0 ≤ Ab) :
    (gL W b : ℝ) ≤ 4 * Ab * AW * sY D G δL ^ 7 := by
  have hw := R.w_pos
  have hY := R.Y_pos
  have hu := R.one_le_u
  have hΛ := R.one_le_Λ
  have hiW : 1 / W ≤ AW * sY D G δL := by
    have h1 : 1 / W ≤ AW / (topKappa2 D * G) := by
      rw [div_le_div_iff₀ hW hw]
      linarith
    calc 1 / W ≤ AW / (topKappa2 D * G) := h1
      _ = AW * (1 / (topKappa2 D * G)) := by ring
      _ ≤ AW * sY D G δL := mul_le_mul_of_nonneg_left R.inv_w_le_Y hAW
  have hUY : sU8 D ^ 4 * log (sY D G δL) ^ 2 ≤ sY D G δL ^ 4 * sY D G δL ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ (by linarith) R.u_le_Y 4) (pow_le_pow_left₀ (by linarith) R.Λ_le_Y 2)
      (by positivity) (by positivity)
  have hMY : max b W ≤ Ab * (sY D G δL ^ 4 * sY D G δL ^ 2) := hM.trans (mul_le_mul_of_nonneg_left hUY hAb)
  have hM0 : 0 ≤ max b W := le_max_of_le_right hW.le
  calc (gL W b : ℝ) ≤ 4 * max b W / W := gL_le hW
    _ = 4 * max b W * (1 / W) := by ring
    _ ≤ 4 * (Ab * (sY D G δL ^ 4 * sY D G δL ^ 2)) * (AW * sY D G δL) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMY (by norm_num)) hiW (one_div_nonneg.2 hW.le)
          (mul_nonneg (by norm_num) (mul_nonneg hAb (by positivity)))
    _ = 4 * Ab * AW * sY D G δL ^ 7 := by ring

lemma SRange.two_δ_le_Y : 2 / δL ≤ sY D G δL := by
  have h := R.inv_δ_le_Y
  have hδ := R.δ0
  have hG := R.G0
  have hG1 := R.G1
  have hD := R.D_one
  unfold sY
  rw [div_le_div_iff₀ hδ (mul_pos hδ hG)]
  nlinarith

/-- `R = R(δ_L) ≤ 2 Λ` at the top. -/
lemma SRange.Rtop_le : (rReps δL : ℝ) ≤ 2 * log (sY D G δL) := by
  have h := rReps_le R.δ0 R.δ1.le
  have h2 : log (2 / δL) ≤ log (sY D G δL) := Real.log_le_log (div_pos two_pos R.δ0) R.two_δ_le_Y
  have := R.one_le_Λ
  linarith

/-- `R ≤ 2 Y` at the top. -/
lemma SRange.Rtop_le_Y : (rReps δL : ℝ) ≤ 2 * sY D G δL := R.Rtop_le.trans (by linarith [R.Λ_le_Y])

variable (hk : k.Valid) {j : ℕ} (hj : j ≤ 11)

include hk hj in
/-- `N_tot ≤ 400000 K_b² Y⁶`. -/
lemma SRange.Ntot_le_Y : ((sP k C a D G j).Ntot : ℝ) ≤ 400000 * (kNine * kS k) ^ 2 * sY D G δL ^ 6 := by
  have h1 := R.Ntot_le (k := k) (C := C) (a := a) j
  have h2 := R.r_le_Y hk hj (C := C) (a := a)
  have h0 : 0 ≤ sDj k D G j / sR1 k C a D G := by have := R.hundred_le_r (k := k) (C := C) (a := a) j; linarith
  have h3 := pow_le_pow_left₀ h0 h2 2
  calc ((sP k C a D G j).Ntot : ℝ) ≤ 400000 * (sDj k D G j / sR1 k C a D G) ^ 2 := h1
    _ ≤ 400000 * (kNine * kS k * sY D G δL ^ 3) ^ 2 := by linarith
    _ = _ := by ring

include hk hj in
/-- `1/δ_i = 100 N_tot² ≤ 100 (400000 K_b²)² Y¹²`. -/
lemma SRange.inv_Di_le : 1 / sDi k C a D G j ≤ 100 * (400000 * (kNine * kS k) ^ 2) ^ 2 * sY D G δL ^ 12 := by
  have hN := R.Ntot_le_Y hk hj (C := C) (a := a)
  have hN1 : (1 : ℝ) ≤ (sP k C a D G j).Ntot := by exact_mod_cast R.one_le_Ntot (k := k) (C := C) (a := a) j
  have hN2 := pow_le_pow_left₀ (by linarith) hN 2
  unfold sDi
  rw [one_div_one_div]
  calc 100 * ((sP k C a D G j).Ntot : ℝ) ^ 2 ≤ 100 * (400000 * (kNine * kS k) ^ 2 * sY D G δL ^ 6) ^ 2 := by
        linarith
    _ = _ := by ring

include hk hj in
/-- **`R_j ≤ c_R Λ`.** -/
lemma SRange.Rj_le : (rReps (sDi k C a D G j) : ℝ) ≤ cbR k * log (sY D G δL) := by
  have h := rReps_le (R.Di_pos j) (R.Di_le j)
  have hb := one_le_kb hk
  have hA : (1 : ℝ) ≤ 200 * (400000 * (kNine * kS k) ^ 2) ^ 2 := by
    have : (1 : ℝ) ≤ (400000 * (kNine * kS k) ^ 2) ^ 2 := one_le_pow₀ (by nlinarith)
    linarith
  have hD := R.Di_pos (k := k) (C := C) (a := a) j
  have hX : 2 / sDi k C a D G j ≤ 200 * (400000 * (kNine * kS k) ^ 2) ^ 2 * sY D G δL ^ 12 := by
    have := R.inv_Di_le hk hj (C := C) (a := a)
    rw [show 2 / sDi k C a D G j = 2 * (1 / sDi k C a D G j) by ring]
    linarith
  have hl := R.log_le 12 (div_pos two_pos hD) hA hX
  push_cast at hl
  have hΛ := R.one_le_Λ
  unfold cbR
  nlinarith

include hj in
/-- The band of the test of a sub-leader: `w ≤ 8547 W`. -/
lemma SRange.OW_w : topKappa2 D * G ≤ 8547 * sOW D G j := by
  have hG := R.Gpp_pos j
  have hk3 := R.one_le_kappa3
  have hc := sC_bounds
  have hw := R.w_le_Gpp hj (k := k) (C := C) (a := a)
  have h1 : sGj D G j / sC ≤ topKappa3 D * (sGj D G j / sC) := le_mul_of_one_le_left hG.le hk3
  have h2 : topKappa3 D * (sGj D G j / sC) / 11 ≤ topKappa3 D * (sGj D G j / sC) / sC :=
    div_le_div_of_nonneg_left (mul_nonneg (by linarith) hG.le) (by linarith) hc.2
  unfold sOW
  linarith

include hk hj in
/-- The cap of the test of a sub-leader: `max(b, W) ≤ 9 K_b u⁴ Λ²`. -/
lemma SRange.OBmax_le :
    max (sOBmax D G (sDj k D G j)) (sOW D G j) ≤ 9 * (kNine * kS k) * (sU8 D ^ 4 * log (sY D G δL) ^ 2) := by
  have hDj := sDj_le_poly R.D2 R.G0 R.G1 R.κG1 hk hj
  have hu := R.one_le_u
  have hΛ := R.one_le_Λ
  have hb := one_le_kb hk
  have hl0 : 0 ≤ sEll D G := (sEll_pos R.D1 R.G0 R.G1).le
  have hl := R.ell_le
  have hc := sC_bounds
  have hs := sqrt_two_bounds
  have hw := R.w_pos
  have hw1 := R.w_le
  have hU : 1 ≤ sU8 D ^ 4 * log (sY D G δL) ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (one_le_pow₀ hΛ)
  have hu4 : 0 < sU8 D ^ 4 := pow_pos (by linarith) 4
  have hDj' : sDj k D G j ≤ kNine * kS k * sU8 D ^ 8 * log (sY D G δL) ^ 2 := by
    rw [R.D_eq] at hDj
    calc sDj k D G j ≤ kNine * kS k * sU8 D ^ 8 * sEll D G ^ 2 := hDj
      _ ≤ _ := by gcongr
  have hq : sDj k D G j / sU8 D ^ 4 ≤ kNine * kS k * (sU8 D ^ 4 * log (sY D G δL) ^ 2) := by
    rw [div_le_iff₀ hu4]
    calc sDj k D G j ≤ kNine * kS k * sU8 D ^ 8 * log (sY D G δL) ^ 2 := hDj'
      _ = _ := by ring
  have hq0 : 0 ≤ sDj k D G j / sU8 D ^ 4 := div_nonneg (R.Dj_pos j).le hu4.le
  have e : 5 / 2 * √2 / √(D : ℝ) * (2 * sDj k D G j) = 5 * √2 * (sDj k D G j / sU8 D ^ 4) := by
    rw [R.sqrtD]
    field_simp
  have h1 : 5 * √2 * (sDj k D G j / sU8 D ^ 4) ≤ 7.1 * (kNine * kS k * (sU8 D ^ 4 * log (sY D G δL) ^ 2)) :=
    mul_le_mul (by linarith) hq hq0 (by norm_num)
  have h2 : 16.4 * topKappa2 D * G / sC ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h3 : sOW D G j ≤ 1 := by
    have := R.HN.k3 j hj
    unfold sOW
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hKU : 1 ≤ kNine * kS k * (sU8 D ^ 4 * log (sY D G δL) ^ 2) := one_le_mul_of_one_le_of_one_le hb hU
  refine max_le ?_ ?_
  · unfold sOBmax
    rw [e]
    nlinarith
  · nlinarith

include hj in
/-- The window of the test of a sub-leader: `0 ≤ lo + c ≤ 2 W`. -/
lemma SRange.O_lc {θ : TopParam D} {fs : ℝ} (hc0 : 0 ≤ θ.2.1 - fs) (hc1 : θ.2.1 - fs ≤ 6.5 * topH1 D G) :
    0 ≤ sOW D G j + sOGap D G θ fs / sC ∧ sOW D G j + sOGap D G θ fs / sC ≤ 2 * sOW D G j := by
  have hb := R.HN.lam_band j hj
  have hc := sC_bounds
  have hW := R.OW_pos j
  have hG0 : 0 < sGj D G 0 := by unfold sGj; have := R.w_pos; exact div_pos (by linarith) (by positivity)
  have hg0 : 0 ≤ sOGap D G θ fs := by unfold sOGap; linarith
  have hg : sOGap D G θ fs ≤ topKappa3 D * (sGj D G j / sC) := by
    have : 0 ≤ topKappa3 D * (sGj D G j / sC) := by have := R.Gpp_pos j; have := R.one_le_kappa3; positivity
    unfold sOGap
    linarith
  have h1 : sOGap D G θ fs / sC ≤ sOW D G j := div_le_div_of_nonneg_right hg (by linarith)
  have h2 : 0 ≤ sOGap D G θ fs / sC := div_nonneg hg0 (by linarith)
  constructor <;> linarith

include hk hj in
/-- The reads of the test of a sub-leader: `m ≤ c_{mo} Λ`. -/
lemma SRange.mO_le :
    mReps (rReps (sDi k C a D G j)) (gL (sOW D G j) (sOBmax D G (sDj k D G j))) (sDi k C a D G j / sY D G δL ^ 2) ≤
      cbMo k * log (sY D G δL) := by
  have hb := one_le_kb hk
  have hY := R.Y_pos
  have hY1 := R.one_le_Y
  have hΛ := R.one_le_Λ
  have hD := R.Di_pos (k := k) (C := C) (a := a) j
  have hR := R.Rj_le hk hj (C := C) (a := a)
  have hRY : (rReps (sDi k C a D G j) : ℝ) ≤ cbR k * sY D G δL :=
    hR.trans (mul_le_mul_of_nonneg_left R.Λ_le_Y (by linarith [one_le_cbR hk]))
  have hR1 : (1 : ℝ) ≤ rReps (sDi k C a D G j) := by exact_mod_cast one_le_rReps _
  have hL := R.gL_le_Y (R.OW_pos j) (R.OW_w hj) (R.OBmax_le hk hj) (by norm_num)
    (by linarith : (0 : ℝ) ≤ 9 * (kNine * kS k))
  have hY7 : 1 ≤ sY D G δL ^ 7 := one_le_pow₀ hY1
  have hL1 : (gL (sOW D G j) (sOBmax D G (sDj k D G j)) : ℝ) + 1 ≤ (cbLt k + 1) * sY D G δL ^ 7 := by
    unfold cbLt
    nlinarith
  have hiD := R.inv_Di_le hk hj (C := C) (a := a)
  have hA1 : 1 ≤ 12 * cbR k * (cbLt k + 1) * (100 * (400000 * (kNine * kS k) ^ 2) ^ 2) := by
    have h1 : (1 : ℝ) ≤ (400000 * (kNine * kS k) ^ 2) ^ 2 := one_le_pow₀ (by nlinarith)
    have h3 : (1 : ℝ) ≤ 12 * cbR k * (cbLt k + 1) := by
      have := one_le_cbR hk; have := cbLt_nonneg hk; nlinarith
    nlinarith
  have hL0 : (0 : ℝ) ≤ gL (sOW D G j) (sOBmax D G (sDj k D G j)) := Nat.cast_nonneg _
  have hD0 : sDi k C a D G j ≠ 0 := hD.ne'
  have hY0 : sY D G δL ≠ 0 := hY.ne'
  have e : 12 * (rReps (sDi k C a D G j) : ℝ) * ((gL (sOW D G j) (sOBmax D G (sDj k D G j)) : ℝ) + 1) /
      (sDi k C a D G j / sY D G δL ^ 2) =
      12 * (rReps (sDi k C a D G j) : ℝ) * ((gL (sOW D G j) (sOBmax D G (sDj k D G j)) : ℝ) + 1) *
        (1 / sDi k C a D G j) * sY D G δL ^ 2 := by
    field_simp
  have hiD0 : 0 ≤ 1 / sDi k C a D G j := (one_div_pos.2 hD).le
  have hcR : 0 ≤ cbR k * sY D G δL := mul_nonneg (by linarith [one_le_cbR hk]) hY.le
  have t1 : 12 * (rReps (sDi k C a D G j) : ℝ) ≤ 12 * (cbR k * sY D G δL) := by linarith
  have t2 : 12 * (rReps (sDi k C a D G j) : ℝ) * ((gL (sOW D G j) (sOBmax D G (sDj k D G j)) : ℝ) + 1) ≤
      12 * (cbR k * sY D G δL) * ((cbLt k + 1) * sY D G δL ^ 7) :=
    mul_le_mul t1 hL1 (by linarith) (by linarith)
  have t3 := mul_le_mul t2 hiD hiD0 (le_trans (by positivity) t2)
  have t4 := mul_le_mul_of_nonneg_right t3 (sq_nonneg (sY D G δL))
  have hX : 12 * (rReps (sDi k C a D G j) : ℝ) * ((gL (sOW D G j) (sOBmax D G (sDj k D G j)) : ℝ) + 1) /
      (sDi k C a D G j / sY D G δL ^ 2) ≤
      12 * cbR k * (cbLt k + 1) * (100 * (400000 * (kNine * kS k) ^ 2) ^ 2) * sY D G δL ^ 22 := by
    rw [e]
    refine t4.trans (le_of_eq ?_)
    ring
  have hXpos : 0 < 12 * (rReps (sDi k C a D G j) : ℝ) * ((gL (sOW D G j) (sOBmax D G (sDj k D G j)) : ℝ) + 1) /
      (sDi k C a D G j / sY D G δL ^ 2) :=
    div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (div_pos hD (pow_pos hY 2))
  have hl := R.log_le 22 hXpos hA1 hX
  push_cast at hl
  unfold mReps cbMo
  linarith

include hk hj in
/-- **The bill of the test of a sub-leader** (`sOCt` at the numbers of `sQ`). -/
lemma SRange.OCt_le {θ : TopParam D} {fs : ℝ} (hc0 : 0 ≤ θ.2.1 - fs) (hc1 : θ.2.1 - fs ≤ 6.5 * topH1 D G) :
    sOCt D (sGj D G j / sC) (gW (sOW D G j) (sOBmax D G (sDj k D G j)))
        (mReps (rReps (sDi k C a D G j)) (gL (sOW D G j) (sOBmax D G (sDj k D G j)))
          (sDi k C a D G j / sY D G δL ^ 2))
        (gL (sOW D G j) (sOBmax D G (sDj k D G j))) (sOGap D G θ fs / sC) (sOBmax D G (sDj k D G j)) ≤
      ENNReal.ofReal (sMon D G δL (gcA (cbMo k) 8547 (9 * (kNine * kS k)) 2) 8 4 1) := by
  have hb := one_le_kb hk
  have hD := R.Di_pos (k := k) (C := C) (a := a) j
  have hY := R.Y_pos
  have hY1 := R.one_le_Y
  have hR1 : 1 ≤ rReps (sDi k C a D G j) := one_le_rReps _
  have hδ' : 0 < sDi k C a D G j / sY D G δL ^ 2 := div_pos hD (pow_pos hY 2)
  have hδ'1 : sDi k C a D G j / sY D G δL ^ 2 ≤ 1 := (R.div_Y_sq _ hD).2.trans (R.Di_le j)
  have hδr : sDi k C a D G j / sY D G δL ^ 2 ≤ topKappa2 D * G := by
    have h1 : sDi k C a D G j / sY D G δL ^ 2 ≤ 1 / sY D G δL := by
      rw [div_le_div_iff₀ (pow_pos hY 2) hY]
      have := R.Di_le (k := k) (C := C) (a := a) j
      nlinarith
    exact h1.trans R.inv_Y_le_w
  obtain ⟨hl0, hl1⟩ := R.O_lc hj hc0 hc1
  exact R.geomCt_le (R.OW_pos j) (R.OBmax_nonneg j) (mReps_pos hR1 hδ' hδ'1).le (R.mO_le hk hj) (R.OW_w hj)
    (R.OBmax_le hk hj) hl0 hl1 (two_L_exp_mReps hR1 hδ') hδ'.le hδr (cbMo_nonneg hk) (by norm_num) (by linarith)
    (by norm_num)

include hk hj in
/-- **The reads of the test of a sub-leader.** -/
lemma SRange.NO_le :
    ((sOVP D (sGj D G j / sC) (gW (sOW D G j) (sOBmax D G (sDj k D G j)))
        (mReps (rReps (sDi k C a D G j)) (gL (sOW D G j) (sOBmax D G (sDj k D G j)))
          (sDi k C a D G j / sY D G δL ^ 2))
        (gL (sOW D G j) (sOBmax D G (sDj k D G j)))).N : ℝ) ≤
      sMon D G δL (16 / 3 * cbMo k * 8547 ^ 2 + 4 * (9 * (kNine * kS k)) * 8547 + 1) 4 2 2 := by
  have hb := one_le_kb hk
  have hD := R.Di_pos (k := k) (C := C) (a := a) j
  have hR1 : 1 ≤ rReps (sDi k C a D G j) := one_le_rReps _
  have hδ' : 0 < sDi k C a D G j / sY D G δL ^ 2 := div_pos hD (pow_pos R.Y_pos 2)
  have hδ'1 : sDi k C a D G j / sY D G δL ^ 2 ≤ 1 := (R.div_Y_sq _ hD).2.trans (R.Di_le j)
  exact R.geomN_le (R.OW_pos j) (mReps_pos hR1 hδ' hδ'1).le (R.mO_le hk hj) (R.OW_w hj) (R.OBmax_le hk hj)
    (cbMo_nonneg hk) (by norm_num) (by linarith)

include hj in
/-- The band of the check of level `j`: `w ≤ 10400 W_c`. -/
lemma SRange.Wc_w : topKappa2 D * G ≤ 10400 * sWc D G j := by
  have hc := sC_bounds
  have hw := R.w_pos
  have h2 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ 12 := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2' : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  have hsc : sC * 2 ^ (j + 1) ≤ 45056 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left hsc hw.le
  unfold sWc sGj
  rw [show 10400 * (0.15 * (29 * topKappa2 D * G / 2 ^ (j + 1) / sC)) =
    45240 * (topKappa2 D * G) / (sC * 2 ^ (j + 1)) by field_simp; ring, le_div_iff₀ (by nlinarith)]
  linarith

include hk hj in
/-- `D_j/u⁴ ≤ K_b u⁴ Λ²`. -/
lemma SRange.Dj_u4 : sDj k D G j / sU8 D ^ 4 ≤ kNine * kS k * (sU8 D ^ 4 * log (sY D G δL) ^ 2) := by
  have hDj := sDj_le_poly R.D2 R.G0 R.G1 R.κG1 hk hj
  have hu := R.one_le_u
  have hb := one_le_kb hk
  have hl0 : 0 ≤ sEll D G := (sEll_pos R.D1 R.G0 R.G1).le
  have hl := R.ell_le
  have hu4 : 0 < sU8 D ^ 4 := pow_pos (by linarith) 4
  rw [R.D_eq] at hDj
  rw [div_le_iff₀ hu4]
  calc sDj k D G j ≤ kNine * kS k * sU8 D ^ 8 * sEll D G ^ 2 := hDj
    _ ≤ kNine * kS k * sU8 D ^ 8 * log (sY D G δL) ^ 2 := by gcongr
    _ = _ := by ring

include hk hj in
/-- The cap of the check of level `j`: `max(b_c, W_c) ≤ 23 K_b u⁴ Λ²`. -/
lemma SRange.Bc_le : max (sBc k C a D G j) (sWc D G j) ≤ 23 * (kNine * kS k) * (sU8 D ^ 4 * log (sY D G δL) ^ 2) := by
  have hq := R.Dj_u4 hk hj (C := C) (a := a)
  have hu := R.one_le_u
  have hΛ := R.one_le_Λ
  have hb := one_le_kb hk
  have hc := sC_bounds
  have hs := sqrt_two_bounds
  have hw := R.w_pos
  have hw1 := R.w_le
  have hU : 1 ≤ sU8 D ^ 4 * log (sY D G δL) ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (one_le_pow₀ hΛ)
  have hKU : 1 ≤ kNine * kS k * (sU8 D ^ 4 * log (sY D G δL) ^ 2) := one_le_mul_of_one_le_of_one_le hb hU
  have hu4 : 0 < sU8 D ^ 4 := pow_pos (by linarith) 4
  have hρ : sRhoJ k C a D G j ≤ 6 * sDj k D G j := by
    have h1 := R.D0_le_Dj (k := k) j
    have h2 := R.R1_le_Dj (k := k) (C := C) (a := a) j
    have h3 : √(200 * (2 / 5 : ℝ)) ≤ 9 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h4 : 0 ≤ sR1 k C a D G := R.R1_pos.le
    have h5 := mul_le_mul_of_nonneg_right h3 h4
    have := R.Dj_pos (k := k) j
    unfold sRhoJ
    linarith
  have hρq : sRhoJ k C a D G j / sU8 D ^ 4 ≤ 6 * (sDj k D G j / sU8 D ^ 4) := by
    have := div_le_div_of_nonneg_right hρ hu4.le
    rwa [mul_div_assoc] at this
  have hρ0 : 0 ≤ sRhoJ k C a D G j / sU8 D ^ 4 := div_nonneg (R.RhoJ_pos j).le hu4.le
  have e : 5 / 2 * √2 / √(D : ℝ) * sRhoJ k C a D G j = 5 / 2 * √2 * (sRhoJ k C a D G j / sU8 D ^ 4) := by
    rw [R.sqrtD]
    ring
  have h1 : 5 / 2 * √2 * (sRhoJ k C a D G j / sU8 D ^ 4) ≤
      5 / 2 * 1.4143 * (6 * (kNine * kS k * (sU8 D ^ 4 * log (sY D G δL) ^ 2))) :=
    mul_le_mul (by linarith) (hρq.trans (by linarith)) hρ0 (by norm_num)
  have h2 : 16.4 * topKappa2 D * G / sC ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h3 : sWc D G j ≤ 1 := by
    have := R.Gpp_le (j + 1)
    unfold sWc
    linarith
  refine max_le ?_ ?_
  · unfold sBc
    rw [e]
    linarith
  · linarith

include hj in
/-- The window of the check of level `j`: `0 ≤ lo + c ≤ 32 W_c`. -/
lemma SRange.C_lc {θ : TopParam D} {fs : ℝ} (hc0 : 0 ≤ θ.2.1 - fs) (hc1 : θ.2.1 - fs ≤ 6.5 * topH1 D G) :
    0 ≤ 0.85 * (sGj D G (j + 1) / sC) + (θ.2.1 - fs) / sC ∧
      0.85 * (sGj D G (j + 1) / sC) + (θ.2.1 - fs) / sC ≤ 32 * sWc D G j := by
  have hc := sC_bounds
  have hG := R.Gpp_pos (j + 1)
  have hw := R.Wc_w hj
  have hans := R.HN.answer
  have hG12 : 0 < sGj D G 12 := by unfold sGj; have := R.w_pos; exact div_pos (by linarith) (by positivity)
  have h1 : (θ.2.1 - fs) / sC ≤ (θ.2.1 - fs) / 10 := div_le_div_of_nonneg_left hc0 (by norm_num) hc.1
  have h2 : 0 ≤ (θ.2.1 - fs) / sC := div_nonneg hc0 (by linarith)
  have e : sWc D G j = 0.15 * (sGj D G (j + 1) / sC) := rfl
  constructor <;> linarith

include hk hj in
/-- The reads of the check of level `j`: `m_c ≤ c_{mc} Λ`. -/
lemma SRange.mc_le : mDc (gL (sWc D G j) (sBc k C a D G j)) (sEc D G δL) ≤ cbMc k * log (sY D G δL) := by
  have hb := one_le_kb hk
  have hY := R.Y_pos
  have hY1 := R.one_le_Y
  have hL := R.gL_le_Y (R.Wc_pos j) (R.Wc_w hj) (R.Bc_le hk hj) (by norm_num)
    (by linarith : (0 : ℝ) ≤ 23 * (kNine * kS k))
  have hY7 : 1 ≤ sY D G δL ^ 7 := one_le_pow₀ hY1
  have hL1 : (gL (sWc D G j) (sBc k C a D G j) : ℝ) + 1 ≤ (cbLc k + 1) * sY D G δL ^ 7 := by
    unfold cbLc
    nlinarith
  have hL0 : (0 : ℝ) ≤ gL (sWc D G j) (sBc k C a D G j) := Nat.cast_nonneg _
  have e : 2 * ((gL (sWc D G j) (sBc k C a D G j) : ℝ) + 1) / sEc D G δL =
      2 * 14400 * ((gL (sWc D G j) (sBc k C a D G j) : ℝ) + 1) * sY D G δL := by
    unfold sEc
    rw [div_div_eq_mul_div, div_one]
    ring
  have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL1 (by norm_num : (0 : ℝ) ≤ 2 * 14400)) hY.le
  have hX : 2 * ((gL (sWc D G j) (sBc k C a D G j) : ℝ) + 1) / sEc D G δL ≤
      2 * (cbLc k + 1) * 14400 * sY D G δL ^ 8 := by
    rw [e]
    refine t.trans (le_of_eq ?_)
    ring
  have hA1 : 1 ≤ 2 * (cbLc k + 1) * 14400 := by have := cbLc_nonneg hk; nlinarith
  have hXpos : 0 < 2 * ((gL (sWc D G j) (sBc k C a D G j) : ℝ) + 1) / sEc D G δL := div_pos (by positivity) R.Ec_pos
  have hl := R.log_le 8 hXpos hA1 hX
  push_cast at hl
  unfold mDc cbMc
  linarith

include hk hj in
/-- **The bill of the check of level `j`** at the numbers of `sQ`. -/
lemma SRange.LCt_le (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ} (hReg : RegThreeHalvesN Cr sr) {θ : TopParam D}
    {fs : ℝ} (hc0 : 0 ≤ θ.2.1 - fs) (hc1 : θ.2.1 - fs ≤ 6.5 * topH1 D G) :
    sLCt D G (sQ hSt hReg k C a D G δL j) j θ fs ≤
      ENNReal.ofReal (sMon D G δL (gcA (cbMc k) 10400 (23 * (kNine * kS k)) 32) 8 4 1) := by
  have hb := one_le_kb hk
  have hEc := R.Ec_pos
  have hEc1 := R.Ec_le
  have hY := R.Y_pos
  have hδr : sEc D G δL ≤ topKappa2 D * G := by
    have : sEc D G δL ≤ 1 / sY D G δL := by
      unfold sEc
      rw [div_le_div_iff₀ (by positivity) hY]
      linarith
    exact this.trans R.inv_Y_le_w
  have hδ : sDc (sQ hSt hReg k C a D G δL j) ≤ ENNReal.ofReal (sEc D G δL) :=
    le_of_eq (dc_eq (gL (sWc D G j) (sBc k C a D G j)) hEc)
  obtain ⟨hl0, hl1⟩ := R.C_lc hj hc0 hc1
  exact R.geomCt_le (R.Wc_pos j) (R.Bc_nonneg j) (mDc_pos _ hEc (hEc1.trans (by norm_num))).le (R.mc_le hk hj)
    (R.Wc_w hj) (R.Bc_le hk hj) hl0 hl1 hδ hEc.le hδr (cbMc_nonneg hk) (by norm_num) (by linarith) (by norm_num)

include hk hj in
/-- **The reads of the check of level `j`.** -/
lemma SRange.NC_le (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ} (hReg : RegThreeHalvesN Cr sr) :
    ((sVP D G (sQ hSt hReg k C a D G δL j) j).N : ℝ) ≤
      sMon D G δL (16 / 3 * cbMc k * 10400 ^ 2 + 4 * (23 * (kNine * kS k)) * 10400 + 1) 4 2 2 := by
  have hb := one_le_kb hk
  have hEc := R.Ec_pos
  have hEc1 := R.Ec_le
  exact R.geomN_le (R.Wc_pos j) (mDc_pos _ hEc (hEc1.trans (by norm_num))).le (R.mc_le hk hj) (R.Wc_w hj)
    (R.Bc_le hk hj) (cbMc_nonneg hk) (by norm_num) (by linarith)

omit hj

lemma SRange.TopB_nonneg (hk : k.Valid) : 0 ≤ sTopB k D G := by
  have h1 := topH1_nonneg (D := D) R.G0
  have h2 := topD1_pos hk R.D1 G
  unfold sTopB
  positivity

include hk in
/-- The cap of the top test: `max(b, w) ≤ c_{bt} u⁴ Λ²`. -/
lemma SRange.TopB_le : max (sTopB k D G) (topKappa2 D * G) ≤ cbBt k * (sU8 D ^ 4 * log (sY D G δL) ^ 2) := by
  have hD1 := topD1_le_poly hk R.D2 R.G0 R.G1 R.HN.h1
  have hS := kS1_nonneg k
  have hu := R.one_le_u
  have hΛ := R.one_le_Λ
  have hl0 : 0 ≤ sEll D G := (sEll_pos R.D1 R.G0 R.G1).le
  have hl := R.ell_le
  have hs := sqrt_two_bounds
  have hw1 := R.w_le
  have hh1 := R.HN.h1
  have hU : 1 ≤ sU8 D ^ 4 * log (sY D G δL) ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (one_le_pow₀ hΛ)
  have hu4 : 0 < sU8 D ^ 4 := pow_pos (by linarith) 4
  have hT0 := topD1_pos hk R.D1 G
  rw [R.D_eq] at hD1
  have hq : topD1 k D G / sU8 D ^ 4 ≤ kS1 k * (sU8 D ^ 4 * log (sY D G δL) ^ 2) := by
    rw [div_le_iff₀ hu4]
    calc topD1 k D G ≤ kS1 k * sU8 D ^ 8 * sEll D G ^ 2 := hD1
      _ ≤ kS1 k * sU8 D ^ 8 * log (sY D G δL) ^ 2 := by gcongr
      _ = _ := by ring
  have e : 5 / 2 * (√(2 / D) * (2 * topD1 k D G)) = 5 * √2 * (topD1 k D G / sU8 D ^ 4) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) (D : ℝ), R.sqrtD]
    ring
  have h1 : 5 * √2 * (topD1 k D G / sU8 D ^ 4) ≤ 7.1 * (kS1 k * (sU8 D ^ 4 * log (sY D G δL) ^ 2)) :=
    mul_le_mul (by linarith) hq (div_nonneg hT0.le hu4.le) (by norm_num)
  have hSU : 0 ≤ kS1 k * (sU8 D ^ 4 * log (sY D G δL) ^ 2) := mul_nonneg hS (by positivity)
  unfold cbBt
  refine max_le ?_ ?_
  · unfold sTopB
    rw [e]
    nlinarith
  · nlinarith

/-- The window of the top test: `0 ≤ lo + c ≤ 2 w`. -/
lemma SRange.Top_lc {θ : TopParam D} {fs : ℝ} (hc0 : 0 ≤ θ.2.1 - fs) (hc1 : θ.2.1 - fs ≤ 6.5 * topH1 D G) :
    0 ≤ topKappa2 D * G + (θ.2.1 - fs) ∧ topKappa2 D * G + (θ.2.1 - fs) ≤ 2 * (topKappa2 D * G) := by
  have hans := R.HN.answer
  have hw := R.w_pos
  have hG12 : 0 < sGj D G 12 := by unfold sGj; exact div_pos (by linarith) (by positivity)
  constructor <;> linarith

include hk in
/-- The reads of the top test: `m ≤ c_{mt} Λ`. -/
lemma SRange.mt_le :
    mReps (rReps δL) (gL (topKappa2 D * G) (sTopB k D G)) (δL / sY D G δL ^ 2) ≤ cbMt k * log (sY D G δL) := by
  have hY := R.Y_pos
  have hY1 := R.one_le_Y
  have hδ := R.δ0
  have hB := cbBt_nonneg k
  have hL := R.gL_le_Y R.w_pos (by linarith : topKappa2 D * G ≤ 1 * (topKappa2 D * G)) (R.TopB_le hk) (by norm_num) hB
  have hY7 : 1 ≤ sY D G δL ^ 7 := one_le_pow₀ hY1
  have hL1 : (gL (topKappa2 D * G) (sTopB k D G) : ℝ) + 1 ≤ (4 * cbBt k + 1) * sY D G δL ^ 7 := by nlinarith
  have hL0 : (0 : ℝ) ≤ gL (topKappa2 D * G) (sTopB k D G) := Nat.cast_nonneg _
  have hR := R.Rtop_le_Y
  have hR1 : (1 : ℝ) ≤ rReps δL := by exact_mod_cast one_le_rReps δL
  have hiδ := R.inv_δ_le_Y
  have hδ0 : δL ≠ 0 := hδ.ne'
  have hY0 : sY D G δL ≠ 0 := hY.ne'
  have e : 12 * (rReps δL : ℝ) * ((gL (topKappa2 D * G) (sTopB k D G) : ℝ) + 1) / (δL / sY D G δL ^ 2) =
      12 * (rReps δL : ℝ) * ((gL (topKappa2 D * G) (sTopB k D G) : ℝ) + 1) * (1 / δL) * sY D G δL ^ 2 := by
    field_simp
  have t1 : 12 * (rReps δL : ℝ) ≤ 12 * (2 * sY D G δL) := by linarith
  have t2 : 12 * (rReps δL : ℝ) * ((gL (topKappa2 D * G) (sTopB k D G) : ℝ) + 1) ≤
      12 * (2 * sY D G δL) * ((4 * cbBt k + 1) * sY D G δL ^ 7) :=
    mul_le_mul t1 hL1 (by linarith) (by linarith)
  have t3 := mul_le_mul t2 hiδ (one_div_pos.2 hδ).le (le_trans (by positivity) t2)
  have t4 := mul_le_mul_of_nonneg_right t3 (sq_nonneg (sY D G δL))
  have hX : 12 * (rReps δL : ℝ) * ((gL (topKappa2 D * G) (sTopB k D G) : ℝ) + 1) / (δL / sY D G δL ^ 2) ≤
      24 * (4 * cbBt k + 1) * sY D G δL ^ 11 := by
    rw [e]
    refine t4.trans (le_of_eq ?_)
    ring
  have hA1 : 1 ≤ 24 * (4 * cbBt k + 1) := by nlinarith
  have hXpos : 0 < 12 * (rReps δL : ℝ) * ((gL (topKappa2 D * G) (sTopB k D G) : ℝ) + 1) / (δL / sY D G δL ^ 2) :=
    div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (div_pos hδ (pow_pos hY 2))
  have hl := R.log_le 11 hXpos hA1 hX
  push_cast at hl
  unfold mReps cbMt
  linarith

lemma SRange.top_δr : δL / sY D G δL ^ 2 ≤ topKappa2 D * G := by
  have hY := R.Y_pos
  have hY1 := R.one_le_Y
  have hδ1 := R.δ1
  have h1 : δL / sY D G δL ^ 2 ≤ 1 / sY D G δL := by
    rw [div_le_div_iff₀ (pow_pos hY 2) hY]
    nlinarith
  exact h1.trans R.inv_Y_le_w

include hk in
/-- **The bill of the top test** at the numbers of `sTopS`. -/
lemma SRange.TopCt_le (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ} (hReg : RegThreeHalvesN Cr sr) {θ : TopParam D}
    {fs : ℝ} (hc0 : 0 ≤ θ.2.1 - fs) (hc1 : θ.2.1 - fs ≤ 6.5 * topH1 D G) :
    sTopCt k G (sTopS hSt hReg k C a D G δL) θ fs ≤
      ENNReal.ofReal (sMon D G δL (gcA (cbMt k) 1 (cbBt k) 2) 8 4 1) := by
  have hR1 : 1 ≤ rReps δL := one_le_rReps _
  have hδ' : 0 < δL / sY D G δL ^ 2 := div_pos R.δ0 (pow_pos R.Y_pos 2)
  have hδ'1 : δL / sY D G δL ^ 2 ≤ 1 := (R.div_Y_sq δL R.δ0).2.trans R.δ1.le
  obtain ⟨hl0, hl1⟩ := R.Top_lc hc0 hc1
  exact R.geomCt_le R.w_pos (R.TopB_nonneg hk) (mReps_pos hR1 hδ' hδ'1).le (R.mt_le hk)
    (by linarith : topKappa2 D * G ≤ 1 * (topKappa2 D * G)) (R.TopB_le hk) hl0 hl1 (two_L_exp_mReps hR1 hδ')
    hδ'.le R.top_δr (cbMt_nonneg k) (by norm_num) (cbBt_nonneg k) (by norm_num)

include hk in
/-- **The reads of the top test.** -/
lemma SRange.NTop_le (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ} (hReg : RegThreeHalvesN Cr sr) :
    ((sTopVP D G (sTopS hSt hReg k C a D G δL)).N : ℝ) ≤
      sMon D G δL (16 / 3 * cbMt k * 1 ^ 2 + 4 * cbBt k * 1 + 1) 4 2 2 := by
  have hR1 : 1 ≤ rReps δL := one_le_rReps _
  have hδ' : 0 < δL / sY D G δL ^ 2 := div_pos R.δ0 (pow_pos R.Y_pos 2)
  have hδ'1 : δL / sY D G δL ^ 2 ≤ 1 := (R.div_Y_sq δL R.δ0).2.trans R.δ1.le
  exact R.geomN_le R.w_pos (mReps_pos hR1 hδ' hδ'1).le (R.mt_le hk)
    (by linarith : topKappa2 D * G ≤ 1 * (topKappa2 D * G)) (R.TopB_le hk) (cbMt_nonneg k) (by norm_num)
    (cbBt_nonneg k)

end Tests

end BcoDim.Oct30.Count
