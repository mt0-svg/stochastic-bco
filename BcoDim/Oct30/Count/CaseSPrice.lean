/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSTests

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the price of an inner octave in monomials

Case S, the price. The black box of level `j`: `Λ_b ≤ c_L Λ` (`SRange.Λb_le`), `u³ w ≤ c ε_j`
(`SRange.w_eps`), the bill `ε_j T_j ≤ A u²¹ Λ^{2s}/w` (`SRange.epsT_le`) and the horizon `T_j ≤ A u¹⁸ Λ^{2s}/w²`
(`SRange.Tj_le`); the bill of one call of the oracle (`SRange.OCo_le`); the bill of an octave whether or not a
comparator exists, `octCostB ≤ 33 K N_st G'' + 5.8 G'' T_fin + N_tot co` (`SRange.octCostB_le`, the mixing `mix_le`
of the two failure terms).
-/

open MeasureTheory Real
open scoped ENNReal

namespace BcoDim.Oct30.Count

open Anchor

variable {D : ℕ}

/-- `Λ_b ≤ c_L Λ`. -/
noncomputable def cbL (Cr : ℝ) (sr : ℕ) : ℝ := 16 * ((sr : ℝ) + 1) ^ 2 * (log (sYc Cr) + 2)

/-- `ε_j T_j ≤ c_{εT} u²¹ Λ^{2s}/w`. -/
noncomputable def cbET (Cr : ℝ) (sr : ℕ) : ℝ := max Cr 0 ^ 2 * 7024080 * cbL Cr sr ^ (2 * sr) + 1

/-- `T_j ≤ c_T u¹⁸ Λ^{2s}/w²`. -/
noncomputable def cbTj (Cr : ℝ) (sr : ℕ) : ℝ := max Cr 0 ^ 2 * 7024080 ^ 2 * cbL Cr sr ^ (2 * sr) + 2

/-- The bill of one call of the oracle of a level, `co ≤ c_{co} u²¹ Λ^{2s+5}/w`. -/
noncomputable def cbCo (k : LGConst) (Cr : ℝ) (sr : ℕ) : ℝ :=
  cbR k * (11800 * cbET Cr sr + gcA (cbMo k) 8547 (9 * (kNine * kS k)) 2)

lemma one_le_sYc (Cr : ℝ) : 1 ≤ sYc Cr := by
  have h1 := le_max_right Cr 0
  have h2 : 0 ≤ 80 * 113 * sC * 2 ^ 11 / 29 := by have := sC_bounds.1; linarith
  unfold sYc
  linarith

lemma cbL_nonneg (Cr : ℝ) (sr : ℕ) : 0 ≤ cbL Cr sr := by
  have := Real.log_nonneg (one_le_sYc Cr)
  have h : 0 ≤ log (sYc Cr) + 2 := by linarith
  unfold cbL
  exact mul_nonneg (by positivity) h

lemma cbET_nonneg (Cr : ℝ) (sr : ℕ) : 0 ≤ cbET Cr sr := by
  have h := pow_nonneg (cbL_nonneg Cr sr) (2 * sr)
  unfold cbET
  exact add_nonneg (mul_nonneg (by positivity) h) zero_le_one

lemma cbTj_nonneg (Cr : ℝ) (sr : ℕ) : 0 ≤ cbTj Cr sr := by
  have h := pow_nonneg (cbL_nonneg Cr sr) (2 * sr)
  unfold cbTj
  exact add_nonneg (mul_nonneg (by positivity) h) (by norm_num)

lemma cbCo_nonneg {k : LGConst} (hk : k.Valid) (Cr : ℝ) (sr : ℕ) : 0 ≤ cbCo k Cr sr := by
  have := one_le_cbR hk
  have := cbET_nonneg Cr sr
  have := gcA_nonneg (cbMo_nonneg hk) (by norm_num : (0 : ℝ) ≤ 8547)
    (by have := one_le_kb hk; linarith : (0 : ℝ) ≤ 9 * (kNine * kS k)) (by norm_num : (0 : ℝ) ≤ 2)
  unfold cbCo
  have : 0 ≤ 11800 * cbET Cr sr + gcA (cbMo k) 8547 (9 * (kNine * kS k)) 2 := by linarith
  exact mul_nonneg (by linarith) this

lemma sMon_smul (G δL c A : ℝ) (p q r : ℕ) : c * sMon D G δL A p q r = sMon D G δL (c * A) p q r := by
  unfold sMon
  ring

/-- The mixing of the two failure terms of an octave: `(c + d r²)(y/32 + 1/(100 N))`, `y r² = 1`,
`N ≥ 391000 r²`. -/
lemma mix_le {c d r2 N y : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 10000 ≤ r2) (hN : 391000 * r2 ≤ N)
    (hy : y * r2 = 1) :
    (c + d * r2) * (y / 32 + 1 / (100 * N)) ≤ c / 320000 + d / 32 + (c + d) / 39100000 := by
  have hr0 : 0 < r2 := by linarith
  have hN0 : 0 < N := by nlinarith
  have hy0 : y = 1 / r2 := by
    rw [eq_div_iff hr0.ne']
    exact hy
  have h1 : (c + d * r2) * (y / 32) = c * y / 32 + d / 32 := by
    have e : (c + d * r2) * (y / 32) = c * y / 32 + d * (y * r2) / 32 := by ring
    rw [e, hy]
    ring
  have hy1 : y ≤ 1 / 10000 := by
    rw [hy0]
    exact one_div_le_one_div_of_le (by norm_num) hr
  have h2 : c * y / 32 ≤ c / 320000 := by
    have := mul_le_mul_of_nonneg_left hy1 hc
    linarith
  have h3 : (c + d * r2) * (1 / (100 * N)) ≤ (c + d) / 39100000 := by
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    have k1 : 39100000 ≤ 100 * N := by nlinarith
    have k2 : 39100000 * r2 ≤ 100 * N := by linarith
    have k3 := mul_le_mul_of_nonneg_left k1 hc
    have k4 := mul_le_mul_of_nonneg_left k2 hd
    nlinarith
  have e : (c + d * r2) * (y / 32 + 1 / (100 * N)) = (c + d * r2) * (y / 32) + (c + d * r2) * (1 / (100 * N)) := by
    ring
  rw [e]
  linarith

section Price

variable {k : LGConst} {C : ℝ} {a : ℕ} {G δL : ℝ} (R : SRange k C a D G δL)
include R

lemma SRange.Λb_le (Cr : ℝ) (sr : ℕ) : hLam sr (sYc Cr * sY D G δL) ≤ cbL Cr sr * log (sY D G δL) := by
  have h1 := one_le_sYc Cr
  have hY := R.Y_pos
  have hΛ := R.one_le_Λ
  have hl0 : 0 ≤ log (sYc Cr) := Real.log_nonneg h1
  unfold hLam cbL
  rw [Real.log_mul (ne_of_gt (by linarith)) hY.ne']
  have h2 : log (sYc Cr) + log (sY D G δL) + 1 ≤ (log (sYc Cr) + 2) * log (sY D G δL) := by nlinarith
  have h3 : (0 : ℝ) ≤ 16 * ((sr : ℝ) + 1) ^ 2 := by positivity
  calc 16 * ((sr : ℝ) + 1) ^ 2 * (log (sYc Cr) + log (sY D G δL) + 1)
      ≤ 16 * ((sr : ℝ) + 1) ^ 2 * ((log (sYc Cr) + 2) * log (sY D G δL)) := mul_le_mul_of_nonneg_left h2 h3
    _ = _ := by ring

lemma SRange.Λb_nonneg (Cr : ℝ) (sr : ℕ) : 0 ≤ hLam sr (sYc Cr * sY D G δL) := by
  have h1 := one_le_sYc Cr
  have hY1 := R.one_le_Y
  have : 0 ≤ log (sYc Cr * sY D G δL) := Real.log_nonneg (by nlinarith)
  unfold hLam
  exact mul_nonneg (by positivity) (by linarith)

lemma SRange.Λ_nonneg : 0 ≤ log (sY D G δL) := by linarith [R.one_le_Λ]

variable {j : ℕ} (hj : j ≤ 11)

include hj in
/-- `u³ w ≤ 7024080 ε_j`. -/
lemma SRange.w_eps : sU8 D ^ 3 * (topKappa2 D * G) ≤ 7024080 * sEps D G j := by
  have hw := R.w_le_Gpp hj (k := k) (C := C) (a := a)
  have hb := bbC_f2cE_bounds
  have hu := R.one_le_u
  have hG := R.Gpp_pos j
  have hu3 : 0 ≤ sU8 D ^ 3 := pow_nonneg (by linarith) 3
  have h1 : sU8 D ^ 3 * (sGj D G j / sC) / 9040 ≤ sU8 D ^ 3 * (sGj D G j / sC) / (80 * bbC f2cE) :=
    div_le_div_of_nonneg_left (mul_nonneg hu3 hG.le) (by linarith) (by linarith)
  have h2 : sU8 D ^ 3 * (topKappa2 D * G) ≤ sU8 D ^ 3 * (777 * (sGj D G j / sC)) := mul_le_mul_of_nonneg_left hw hu3
  unfold sEps
  rw [R.kappa3_eq]
  linarith

include hj in
/-- **The bill of the black box of level `j`**: `ε_j T_j ≤ c_{εT} u²¹ Λ^{2s}/w`. -/
lemma SRange.epsT_le (Cr : ℝ) (sr : ℕ) :
    sEps D G j * (sTj Cr sr D G δL j : ℝ) ≤ sMon D G δL (cbET Cr sr) 21 (2 * sr) 1 := by
  have hε := R.Eps_pos j
  have h := mul_hT_le (D := D) (C := max Cr 0) (Λ := hLam sr (sYc Cr * sY D G δL)) (s := sr) hε
  unfold sTj
  refine h.trans (R.le_sMon ?_)
  rw [R.rpow32, pow_one]
  have hwe := R.w_eps hj (k := k) (C := C) (a := a)
  have hΛb := R.Λb_le Cr sr
  have hΛb0 := R.Λb_nonneg Cr sr
  have hu := R.one_le_u
  have hΛ := R.one_le_Λ
  have hw := R.w_pos
  have hw1 := R.κG1
  have hu3 : 0 < sU8 D ^ 3 := pow_pos (by linarith) 3
  have hq : sU8 D ^ 3 * (topKappa2 D * G) / sEps D G j ≤ 7024080 := (div_le_iff₀ hε).2 hwe
  have hq0 : 0 ≤ sU8 D ^ 3 * (topKappa2 D * G) / sEps D G j := div_nonneg (mul_nonneg hu3.le hw.le) hε.le
  have hε0 : sEps D G j ≠ 0 := hε.ne'
  have hp : hLam sr (sYc Cr * sY D G δL) ^ (2 * sr) ≤ cbL Cr sr ^ (2 * sr) * log (sY D G δL) ^ (2 * sr) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hΛb0 hΛb _
  have hP : 0 ≤ max Cr 0 ^ 2 * sU8 D ^ 21 := mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) 21)
  have e1 : (max Cr 0 * sU8 D ^ 12 * hLam sr (sYc Cr * sY D G δL) ^ sr) ^ 2 / sEps D G j * (topKappa2 D * G) =
      max Cr 0 ^ 2 * sU8 D ^ 21 * hLam sr (sYc Cr * sY D G δL) ^ (2 * sr) *
        (sU8 D ^ 3 * (topKappa2 D * G) / sEps D G j) := by
    field_simp
    ring
  have t1 : max Cr 0 ^ 2 * sU8 D ^ 21 * hLam sr (sYc Cr * sY D G δL) ^ (2 * sr) *
        (sU8 D ^ 3 * (topKappa2 D * G) / sEps D G j) ≤
      max Cr 0 ^ 2 * sU8 D ^ 21 * (cbL Cr sr ^ (2 * sr) * log (sY D G δL) ^ (2 * sr)) * 7024080 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp hP) hq hq0 (mul_nonneg hP (mul_nonneg (pow_nonneg (cbL_nonneg Cr sr) _) (pow_nonneg R.Λ_nonneg _)))
  have hε1 : sEps D G j ≤ 1 / 2 := by
    have := R.HN.k3 j hj
    have := bbC_f2cE_bounds
    unfold sEps
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have t2 : 2 * sEps D G j * (topKappa2 D * G) ≤ 1 := by nlinarith
  have hU : 1 ≤ sU8 D ^ 21 * log (sY D G δL) ^ (2 * sr) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (one_le_pow₀ hΛ)
  have e2 : ((max Cr 0 * sU8 D ^ 12 * hLam sr (sYc Cr * sY D G δL) ^ sr) ^ 2 / sEps D G j + 2 * sEps D G j) *
      (topKappa2 D * G) = (max Cr 0 * sU8 D ^ 12 * hLam sr (sYc Cr * sY D G δL) ^ sr) ^ 2 / sEps D G j *
        (topKappa2 D * G) + 2 * sEps D G j * (topKappa2 D * G) := by ring
  rw [e2, e1]
  unfold cbET
  have e3 : max Cr 0 ^ 2 * sU8 D ^ 21 * (cbL Cr sr ^ (2 * sr) * log (sY D G δL) ^ (2 * sr)) * 7024080 =
      max Cr 0 ^ 2 * 7024080 * cbL Cr sr ^ (2 * sr) * (sU8 D ^ 21 * log (sY D G δL) ^ (2 * sr)) := by ring
  have e4 : (max Cr 0 ^ 2 * 7024080 * cbL Cr sr ^ (2 * sr) + 1) * sU8 D ^ 21 * log (sY D G δL) ^ (2 * sr) =
      max Cr 0 ^ 2 * 7024080 * cbL Cr sr ^ (2 * sr) * (sU8 D ^ 21 * log (sY D G δL) ^ (2 * sr)) +
        sU8 D ^ 21 * log (sY D G δL) ^ (2 * sr) := by ring
  rw [e4]
  linarith

include hj in
/-- **The horizon of the black box of level `j`**: `T_j ≤ c_T u¹⁸ Λ^{2s}/w²`. -/
lemma SRange.Tj_le (Cr : ℝ) (sr : ℕ) : (sTj Cr sr D G δL j : ℝ) ≤ sMon D G δL (cbTj Cr sr) 18 (2 * sr) 2 := by
  have hε := R.Eps_pos j
  have h := hT_le (D := D) (C := max Cr 0) (ε := sEps D G j) (Λ := hLam sr (sYc Cr * sY D G δL)) (s := sr)
  unfold sTj
  refine h.trans (R.le_sMon ?_)
  rw [R.rpow32]
  have hwe := R.w_eps hj (k := k) (C := C) (a := a)
  have hΛb := R.Λb_le Cr sr
  have hΛb0 := R.Λb_nonneg Cr sr
  have hu := R.one_le_u
  have hΛ := R.one_le_Λ
  have hw := R.w_pos
  have hw1 := R.κG1
  have hu3 : 0 < sU8 D ^ 3 := pow_pos (by linarith) 3
  have hq : sU8 D ^ 3 * (topKappa2 D * G) / sEps D G j ≤ 7024080 := (div_le_iff₀ hε).2 hwe
  have hq0 : 0 ≤ sU8 D ^ 3 * (topKappa2 D * G) / sEps D G j := div_nonneg (mul_nonneg hu3.le hw.le) hε.le
  have hε0 : sEps D G j ≠ 0 := hε.ne'
  have hq2 : (sU8 D ^ 3 * (topKappa2 D * G) / sEps D G j) ^ 2 ≤ 7024080 ^ 2 := pow_le_pow_left₀ hq0 hq 2
  have hp : hLam sr (sYc Cr * sY D G δL) ^ (2 * sr) ≤ cbL Cr sr ^ (2 * sr) * log (sY D G δL) ^ (2 * sr) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hΛb0 hΛb _
  have hP : 0 ≤ max Cr 0 ^ 2 * sU8 D ^ 18 := mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) 18)
  have e1 : (max Cr 0 * sU8 D ^ 12 * hLam sr (sYc Cr * sY D G δL) ^ sr / sEps D G j) ^ 2 * (topKappa2 D * G) ^ 2 =
      max Cr 0 ^ 2 * sU8 D ^ 18 * hLam sr (sYc Cr * sY D G δL) ^ (2 * sr) *
        (sU8 D ^ 3 * (topKappa2 D * G) / sEps D G j) ^ 2 := by
    field_simp
    ring
  have t1 : max Cr 0 ^ 2 * sU8 D ^ 18 * hLam sr (sYc Cr * sY D G δL) ^ (2 * sr) *
        (sU8 D ^ 3 * (topKappa2 D * G) / sEps D G j) ^ 2 ≤
      max Cr 0 ^ 2 * sU8 D ^ 18 * (cbL Cr sr ^ (2 * sr) * log (sY D G δL) ^ (2 * sr)) * 7024080 ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp hP) hq2 (by positivity)
      (mul_nonneg hP (mul_nonneg (pow_nonneg (cbL_nonneg Cr sr) _) (pow_nonneg R.Λ_nonneg _)))
  have t2 : 2 * (topKappa2 D * G) ^ 2 ≤ 2 := by nlinarith
  have hU : 1 ≤ sU8 D ^ 18 * log (sY D G δL) ^ (2 * sr) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (one_le_pow₀ hΛ)
  have e2 : ((max Cr 0 * sU8 D ^ 12 * hLam sr (sYc Cr * sY D G δL) ^ sr / sEps D G j) ^ 2 + 2) *
      (topKappa2 D * G) ^ 2 = (max Cr 0 * sU8 D ^ 12 * hLam sr (sYc Cr * sY D G δL) ^ sr / sEps D G j) ^ 2 *
        (topKappa2 D * G) ^ 2 + 2 * (topKappa2 D * G) ^ 2 := by ring
  rw [e2, e1]
  unfold cbTj
  have e4 : (max Cr 0 ^ 2 * 7024080 ^ 2 * cbL Cr sr ^ (2 * sr) + 2) * sU8 D ^ 18 * log (sY D G δL) ^ (2 * sr) =
      max Cr 0 ^ 2 * sU8 D ^ 18 * (cbL Cr sr ^ (2 * sr) * log (sY D G δL) ^ (2 * sr)) * 7024080 ^ 2 +
        2 * (sU8 D ^ 18 * log (sY D G δL) ^ (2 * sr)) := by ring
  rw [e4]
  linarith

variable (hk : k.Valid)

include hk hj in
/-- **The bill of one call of the oracle of level `j`** at the numbers of `sQ`. -/
lemma SRange.OCo_le (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ} (hReg : RegThreeHalvesN Cr sr) {θ : TopParam D}
    {fs : ℝ} (hc0 : 0 ≤ θ.2.1 - fs) (hc1 : θ.2.1 - fs ≤ 6.5 * topH1 D G) :
    sOCo k G (sQ hSt hReg k C a D G δL j).toSOctPar j θ fs (topKappa3 D * (sGj D G j / sC) / (80 * bbC f2cE)) ≤
      ENNReal.ofReal (sMon D G δL (cbCo k Cr sr) 21 (2 * sr + 4 + 1) 1) := by
  have hε := R.Eps_pos j
  have hET := R.epsT_le hj Cr sr (k := k) (C := C) (a := a)
  have hT0 : (0 : ℝ) ≤ sTj Cr sr D G δL j := Nat.cast_nonneg _
  have hεT0 : 0 ≤ sEps D G j * (sTj Cr sr D G δL j : ℝ) := mul_nonneg hε.le hT0
  have hc := sC_bounds
  have hb := bbC_f2cE_bounds
  have hb0 : bbC f2cE ≠ 0 := (by linarith : (0 : ℝ) < bbC f2cE).ne'
  have hc0' : sC ≠ 0 := (by linarith : (0 : ℝ) < sC).ne'
  have hkb := one_le_kb hk
  have hOCt := R.OCt_le hk hj hc0 hc1
  have hgc0 := gcA_nonneg (cbMo_nonneg hk) (by norm_num : (0 : ℝ) ≤ 8547)
    (by linarith : (0 : ℝ) ≤ 9 * (kNine * kS k)) (by norm_num : (0 : ℝ) ≤ 2)
  have hband := R.HN.lam_band j hj
  have hG0 : 0 < sGj D G 0 := by unfold sGj; have := R.w_pos; exact div_pos (by linarith) (by positivity)
  have hk3G : 0 ≤ topKappa3 D * (sGj D G j / sC) := mul_nonneg (by linarith [R.one_le_kappa3]) (R.Gpp_pos j).le
  have hgap0 : 0 ≤ sOGap D G θ fs := by unfold sOGap; linarith
  have hgap : sOGap D G θ fs ≤ topKappa3 D * (sGj D G j / sC) := by unfold sOGap; linarith
  have hεe : topKappa3 D * (sGj D G j / sC) = 80 * bbC f2cE * sEps D G j := by
    unfold sEps
    field_simp
  have hx1 : bbC f2cE / sC * (sEps D G j * (sTj Cr sr D G δL j : ℝ)) ≤
      12 * (sEps D G j * (sTj Cr sr D G δL j : ℝ)) := by
    have : bbC f2cE / sC ≤ 12 := by rw [div_le_iff₀ (by linarith)]; linarith
    exact mul_le_mul_of_nonneg_right this hεT0
  have hx2 : (sTj Cr sr D G δL j : ℝ) * ((12 * topKappa3 D * (sGj D G j / sC) + sOGap D G θ fs) / sC) ≤
      11788 * (sEps D G j * (sTj Cr sr D G δL j : ℝ)) := by
    have h1 : (12 * topKappa3 D * (sGj D G j / sC) + sOGap D G θ fs) / sC ≤ 11788 * sEps D G j := by
      rw [div_le_iff₀ (by linarith)]
      have h2 : 12 * topKappa3 D * (sGj D G j / sC) + sOGap D G θ fs ≤ 13 * (80 * bbC f2cE * sEps D G j) := by
        rw [← hεe]; linarith
      have h3 := mul_le_mul_of_nonneg_right hb.2 hε.le
      have h4 := mul_le_mul_of_nonneg_right hc.1 hε.le
      nlinarith
    calc (sTj Cr sr D G δL j : ℝ) * ((12 * topKappa3 D * (sGj D G j / sC) + sOGap D G θ fs) / sC)
        ≤ (sTj Cr sr D G δL j : ℝ) * (11788 * sEps D G j) := mul_le_mul_of_nonneg_left h1 hT0
      _ = _ := by ring
  have hx20 : 0 ≤ (12 * topKappa3 D * (sGj D G j / sC) + sOGap D G θ fs) / sC :=
    div_nonneg (by linarith) (by linarith)
  have hR := R.Rj_le hk hj (C := C) (a := a)
  have hR0 : (0 : ℝ) ≤ cbR k * log (sY D G δL) := mul_nonneg (by linarith [one_le_cbR hk]) R.Λ_nonneg
  have hS2 : 0 ≤ sMon D G δL (gcA (cbMo k) 8547 (9 * (kNine * kS k)) 2) 8 4 1 := R.sMon_nonneg hgc0 _ _ _
  have hm1 : sMon D G δL (cbET Cr sr) 21 (2 * sr) 1 ≤ sMon D G δL (cbET Cr sr) 21 (2 * sr + 4) 1 :=
    R.sMon_mono (cbET_nonneg Cr sr) le_rfl le_rfl (by omega) le_rfl
  have hm2 : sMon D G δL (gcA (cbMo k) 8547 (9 * (kNine * kS k)) 2) 8 4 1 ≤
      sMon D G δL (gcA (cbMo k) 8547 (9 * (kNine * kS k)) 2) 21 (2 * sr + 4) 1 :=
    R.sMon_mono hgc0 le_rfl (by norm_num) (by omega) le_rfl
  have hsum : 12 * (sEps D G j * (sTj Cr sr D G δL j : ℝ)) + 11788 * (sEps D G j * (sTj Cr sr D G δL j : ℝ)) +
      sMon D G δL (gcA (cbMo k) 8547 (9 * (kNine * kS k)) 2) 8 4 1 ≤
      sMon D G δL (11800 * cbET Cr sr + gcA (cbMo k) 8547 (9 * (kNine * kS k)) 2) 21 (2 * sr + 4) 1 := by
    rw [← sMon_add, ← sMon_smul]
    linarith
  have hX0 : 0 ≤ bbC f2cE / sC * (sEps D G j * (sTj Cr sr D G δL j : ℝ)) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) hεT0
  have hX20 : 0 ≤ (sTj Cr sr D G δL j : ℝ) * ((12 * topKappa3 D * (sGj D G j / sC) + sOGap D G θ fs) / sC) :=
    mul_nonneg hT0 hx20
  show (rReps (sDi k C a D G j) : ℝ≥0∞) *
      (ENNReal.ofReal (bbC f2cE / sC * (sEps D G j * (sTj Cr sr D G δL j : ℝ))) +
        (sTj Cr sr D G δL j : ℝ≥0∞) *
          ENNReal.ofReal ((12 * topKappa3 D * (sGj D G j / sC) + sOGap D G θ fs) / sC) +
        sOCt D (sGj D G j / sC) (gW (sOW D G j) (sOBmax D G (sDj k D G j)))
          (mReps (rReps (sDi k C a D G j)) (gL (sOW D G j) (sOBmax D G (sDj k D G j)))
            (sDi k C a D G j / sY D G δL ^ 2))
          (gL (sOW D G j) (sOBmax D G (sDj k D G j))) (sOGap D G θ fs / sC) (sOBmax D G (sDj k D G j))) ≤ _
  rw [natCast_mul_ofReal (sTj Cr sr D G δL j)]
  calc _ ≤ (rReps (sDi k C a D G j) : ℝ≥0∞) *
        (ENNReal.ofReal (bbC f2cE / sC * (sEps D G j * (sTj Cr sr D G δL j : ℝ))) +
          ENNReal.ofReal ((sTj Cr sr D G δL j : ℝ) * ((12 * topKappa3 D * (sGj D G j / sC) + sOGap D G θ fs) / sC)) +
          ENNReal.ofReal (sMon D G δL (gcA (cbMo k) 8547 (9 * (kNine * kS k)) 2) 8 4 1)) := by
        gcongr
    _ = ENNReal.ofReal ((rReps (sDi k C a D G j) : ℝ) * (bbC f2cE / sC * (sEps D G j * (sTj Cr sr D G δL j : ℝ)) +
          (sTj Cr sr D G δL j : ℝ) * ((12 * topKappa3 D * (sGj D G j / sC) + sOGap D G θ fs) / sC) +
          sMon D G δL (gcA (cbMo k) 8547 (9 * (kNine * kS k)) 2) 8 4 1)) := by
        rw [← ENNReal.ofReal_add hX0 hX20, ← ENNReal.ofReal_add (add_nonneg hX0 hX20) hS2, natCast_mul_ofReal]
    _ ≤ ENNReal.ofReal (cbR k * log (sY D G δL) *
          sMon D G δL (11800 * cbET Cr sr + gcA (cbMo k) 8547 (9 * (kNine * kS k)) 2) 21 (2 * sr + 4) 1) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul hR ?_ (by linarith) hR0)
        linarith
    _ = ENNReal.ofReal (sMon D G δL (cbCo k Cr sr) 21 (2 * sr + 4 + 1) 1) := by
        congr 1
        unfold sMon cbCo
        ring

/-- **The bill of an octave of level `j`** whether or not a comparator exists, for the bill `co` of a call of its
oracle: `33 K N_st G'' + 5.8 G'' T_fin + N_tot co`. -/
lemma SRange.octCostB_le (j : ℕ) (co : ℝ≥0∞) :
    octCostB (sP k C a D G j) (sPst k C a D G j) (sDi k C a D G j) co ≤
      ENNReal.ofReal (33 * ((sP k C a D G j).K * (stagePlaysN (sP k C a D G j) * (sP k C a D G j).G)) +
        5.8 * ((sP k C a D G j).G * finT (sP k C a D G j))) + (sP k C a D G j).Ntot * co := by
  set P := sP k C a D G j with hP
  have hK : (0 : ℝ) < P.K := by exact_mod_cast R.K_pos j
  have hN1 : (1 : ℝ) ≤ P.Ntot := by exact_mod_cast R.one_le_Ntot (k := k) (C := C) (a := a) j
  have hG : 0 < P.G := R.Gpp_pos j
  have hR1 := R.R1_pos (k := k) (C := C) (a := a)
  have hDj := R.Dj_pos (k := k) j
  have hr := R.hundred_le_r (k := k) (C := C) (a := a) j
  have hPD : P.D = sDj k D G j := rfl
  have hPR : P.R = sR1 k C a D G := rfl
  have hD0 : P.D ≠ 0 := by rw [hPD]; exact hDj.ne'
  have hR0 : P.R ≠ 0 := by rw [hPR]; exact hR1.ne'
  have hK0 : (P.K : ℝ) ≠ 0 := hK.ne'
  have hN0 : (P.Ntot : ℝ) ≠ 0 := by positivity
  have hr2 : 10000 ≤ (P.D / P.R) ^ 2 := by
    rw [hPD, hPR]
    nlinarith
  have hNr : 391000 * (P.D / P.R) ^ 2 ≤ P.Ntot := by
    show 391000 * (P.D / P.R) ^ 2 ≤ ((P.K + ⌈391000 * (sDj k D G j / sR1 k C a D G) ^ 2⌉₊ : ℕ) : ℝ)
    push_cast
    have := Nat.le_ceil (391000 * (sDj k D G j / sR1 k C a D G) ^ 2)
    rw [hPD, hPR]
    linarith
  have hy : (P.R / P.D) ^ 2 * (P.D / P.R) ^ 2 = 1 := by
    rw [← mul_pow, div_mul_div_comm, mul_comm P.R P.D, div_self (mul_ne_zero hD0 hR0), one_pow]
  have hq : (P.K : ℝ) * sPst k C a D G j + P.Ntot * sDi k C a D G j = (P.R / P.D) ^ 2 / 32 + 1 / (100 * P.Ntot) := by
    unfold sPst sDi
    rw [← hP]
    field_simp
  have hpst : 0 ≤ sPst k C a D G j := by unfold sPst; positivity
  have hdi := (R.Di_pos (k := k) (C := C) (a := a) j).le
  have hqE : (P.K : ℝ≥0∞) * ENNReal.ofReal (sPst k C a D G j) + P.Ntot * ENNReal.ofReal (sDi k C a D G j) =
      ENNReal.ofReal ((P.K : ℝ) * sPst k C a D G j + P.Ntot * sDi k C a D G j) := by
    rw [natCast_mul_ofReal, natCast_mul_ofReal,
      ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hpst) (mul_nonneg (Nat.cast_nonneg _) hdi)]
  have hmin : min 1 ((P.K : ℝ≥0∞) * ENNReal.ofReal (sPst k C a D G j) + P.Ntot * ENNReal.ofReal (sDi k C a D G j)) ≤
      ENNReal.ofReal ((P.K : ℝ) * sPst k C a D G j + P.Ntot * sDi k C a D G j) := (min_le_right _ _).trans hqE.le
  have h27 : (1.22 + 843 * (P.D / P.R) ^ 2) * ((P.K : ℝ) * sPst k C a D G j + P.Ntot * sDi k C a D G j) ≤ 27 := by
    rw [hq]
    refine (mix_le (by norm_num) (by norm_num) hr2 hNr hy).trans ?_
    norm_num
  have h3 : (2.42 + 82 * (P.D / P.R) ^ 2) * ((P.K : ℝ) * sPst k C a D G j + P.Ntot * sDi k C a D G j) ≤ 3 := by
    rw [hq]
    refine (mix_le (by norm_num) (by norm_num) hr2 hNr hy).trans ?_
    norm_num
  set qr := (P.K : ℝ) * sPst k C a D G j + P.Ntot * sDi k C a D G j with hqr
  have hSP : (0 : ℝ) ≤ stagePlaysN P := Nat.cast_nonneg _
  have hF : (0 : ℝ) ≤ finT P := Nat.cast_nonneg _
  have hKSG : 0 ≤ (P.K : ℝ) * (stagePlaysN P * P.G) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hSP hG.le)
  have hGF : 0 ≤ P.G * finT P := mul_nonneg hG.le hF
  have hα : 0 ≤ 1.22 + 843 * (P.D / P.R) ^ 2 := by positivity
  have hβ : 0 ≤ 2.42 + 82 * (P.D / P.R) ^ 2 := by positivity
  have T1 : (P.K : ℝ≥0∞) * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (6 * P.G)) =
      ENNReal.ofReal (6 * ((P.K : ℝ) * (stagePlaysN P * P.G))) := by
    rw [natCast_mul_ofReal, natCast_mul_ofReal]
    congr 1
    ring
  have T2 : (P.K : ℝ≥0∞) * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (P.G * (1.22 + 843 * (P.D / P.R) ^ 2))) *
      min 1 ((P.K : ℝ≥0∞) * ENNReal.ofReal (sPst k C a D G j) + P.Ntot * ENNReal.ofReal (sDi k C a D G j)) ≤
      ENNReal.ofReal (27 * ((P.K : ℝ) * (stagePlaysN P * P.G))) := by
    rw [natCast_mul_ofReal, natCast_mul_ofReal]
    calc _ ≤ ENNReal.ofReal ((P.K : ℝ) * (stagePlaysN P * (P.G * (1.22 + 843 * (P.D / P.R) ^ 2)))) *
          ENNReal.ofReal qr := by gcongr
      _ = ENNReal.ofReal ((P.K : ℝ) * (stagePlaysN P * (P.G * (1.22 + 843 * (P.D / P.R) ^ 2))) * qr) :=
          (ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hSP (mul_nonneg hG.le hα)))).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e : (P.K : ℝ) * (stagePlaysN P * (P.G * (1.22 + 843 * (P.D / P.R) ^ 2))) * qr =
              ((P.K : ℝ) * (stagePlaysN P * P.G)) * ((1.22 + 843 * (P.D / P.R) ^ 2) * qr) := by ring
          rw [e, mul_comm 27]
          exact mul_le_mul_of_nonneg_left h27 hKSG
  have T3 : ENNReal.ofReal (P.G * finT P * (2.42 + 82 * (P.D / P.R) ^ 2)) *
      min 1 ((P.K : ℝ≥0∞) * ENNReal.ofReal (sPst k C a D G j) + P.Ntot * ENNReal.ofReal (sDi k C a D G j)) ≤
      ENNReal.ofReal (3 * (P.G * finT P)) := by
    calc _ ≤ ENNReal.ofReal (P.G * finT P * (2.42 + 82 * (P.D / P.R) ^ 2)) * ENNReal.ofReal qr := by gcongr
      _ = ENNReal.ofReal (P.G * finT P * (2.42 + 82 * (P.D / P.R) ^ 2) * qr) :=
          (ENNReal.ofReal_mul (mul_nonneg hGF hβ)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_assoc, mul_comm 3]
          exact mul_le_mul_of_nonneg_left h3 hGF
  have T4 : ENNReal.ofReal (2.8 * P.G * finT P) = ENNReal.ofReal (2.8 * (P.G * finT P)) := by
    congr 1
    ring
  have hA := mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hKSG
  have hB := mul_nonneg (by norm_num : (0 : ℝ) ≤ 27) hKSG
  have hC := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2.8) hGF
  have hD := mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hGF
  unfold octCostB
  rw [T1, T4]
  calc _ ≤ ENNReal.ofReal (6 * ((P.K : ℝ) * (stagePlaysN P * P.G))) +
        ENNReal.ofReal (27 * ((P.K : ℝ) * (stagePlaysN P * P.G))) + P.Ntot * co +
        ENNReal.ofReal (2.8 * (P.G * finT P)) + ENNReal.ofReal (3 * (P.G * finT P)) := by
        gcongr
    _ = ENNReal.ofReal (6 * ((P.K : ℝ) * (stagePlaysN P * P.G)) + 27 * ((P.K : ℝ) * (stagePlaysN P * P.G)) +
          2.8 * (P.G * finT P) + 3 * (P.G * finT P)) + P.Ntot * co := by
        rw [ENNReal.ofReal_add (add_nonneg (add_nonneg hA hB) hC) hD, ENNReal.ofReal_add (add_nonneg hA hB) hC,
          ENNReal.ofReal_add hA hB]
        ring
    _ = _ := by
        congr 2
        ring

end Price

end BcoDim.Oct30.Count
