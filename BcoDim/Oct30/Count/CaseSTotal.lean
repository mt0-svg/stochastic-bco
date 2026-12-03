/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSPrice

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the price and the plays of the machine of Case S

Case S, the price. With `q₀ = 2a + 2s + 9`:

* a level: its bill from a good start `≤ c u²³ Λ^{q₀}/w` (`SRange.levCost_le`), its plays `≤ c u²³ Λ^{q₀}/w²`
  (`SRange.levPlays_le`), the stage of the level billed through the trivial stage frame (`SRange.trivFrame`,
  `SRange.St_le`);
* the machine `sTopM` at the numbers of `sTopS`: the right side of `sTop_ecostN` is at most `c u²³ Λ^{q₀+1}/w`
  (`SRange.price_le`) and the plays at most `c u²³ Λ^{q₀+1}/w²` (`SRange.plays_le`).
-/

open MeasureTheory Real ProbabilityTheory
open scoped ENNReal

namespace BcoDim.Oct30.Count

open Anchor

variable {D : ℕ}

/-- The plays of a stage, `N_st ≤ c_{SP} u²² Λ^{2a+6}/w²`. -/
noncomputable def cbSP (k : LGConst) (C : ℝ) (a : ℕ) : ℝ := 16 * cbM k * (cbT k C a + 3)

/-- The final stage, `T_fin ≤ c_F u²² Λ^{2a+5}/w²`. -/
noncomputable def cbFT (k : LGConst) (C : ℝ) (a : ℕ) : ℝ := 100 * cbT k C a + 1

/-- The reads of the test of a sub-leader. -/
noncomputable def cbNO (k : LGConst) : ℝ := 16 / 3 * cbMo k * 8547 ^ 2 + 4 * (9 * (kNine * kS k)) * 8547 + 1

/-- The reads of the check of a level. -/
noncomputable def cbNC (k : LGConst) : ℝ := 16 / 3 * cbMc k * 10400 ^ 2 + 4 * (23 * (kNine * kS k)) * 10400 + 1

/-- The reads of the top test. -/
noncomputable def cbNT (k : LGConst) : ℝ := 16 / 3 * cbMt k * 1 ^ 2 + 4 * cbBt k * 1 + 1

/-- The bill of a level, `≤ c_{lev} u²³ Λ^{q₀}/w`. -/
noncomputable def cbLev (k : LGConst) (C : ℝ) (a : ℕ) (Cr : ℝ) (sr : ℕ) : ℝ :=
  50 * (33 * (3 * (12 * (kNine * kS k) * cbSP k C a)) + 5.8 * (3 * cbFT k C a) +
    400000 * (kNine * kS k) ^ 2 * cbCo k Cr sr + gcA (cbMc k) 10400 (23 * (kNine * kS k)) 32)

/-- The plays of a level, `≤ c_{PL} u²³ Λ^{q₀}/w²`. -/
noncomputable def cbPL (k : LGConst) (C : ℝ) (a : ℕ) (Cr : ℝ) (sr : ℕ) : ℝ :=
  50 * (12 * (kNine * kS k) * (cbSP k C a + 800000 * (kNine * kS k) ^ 2 * (cbR k * (cbTj Cr sr + cbNO k))) +
    2 * cbFT k C a + cbNC k)

/-- The price of Case S, `≤ c_o u²³ Λ^{q₀+1}/w`. -/
noncomputable def cbPrice (k : LGConst) (C : ℝ) (a : ℕ) (Cr : ℝ) (sr : ℕ) : ℝ :=
  2 * (12 * (11 * cbLev k C a Cr sr) + 11 * cbPL k C a Cr sr + gcA (cbMt k) 1 (cbBt k) 2)

/-- The plays of Case S, `≤ c_b u²³ Λ^{q₀+1}/w²`. -/
noncomputable def cbPlays (k : LGConst) (C : ℝ) (a : ℕ) (Cr : ℝ) (sr : ℕ) : ℝ :=
  2 * (12 * cbPL k C a Cr sr + cbNT k)

section Consts

variable {k : LGConst} (hk : k.Valid) (C : ℝ) (a : ℕ) (Cr : ℝ) (sr : ℕ)
include hk

lemma cbSP_nonneg : 0 ≤ cbSP k C a := by
  have h1 := cbM_nonneg hk; have h2 := cbT_nonneg k C a
  unfold cbSP
  exact mul_nonneg (mul_nonneg (by norm_num) h1) (by linarith)

omit hk in
lemma cbFT_nonneg : 0 ≤ cbFT k C a := by
  have := cbT_nonneg k C a
  unfold cbFT; linarith

lemma cbNO_nonneg : 0 ≤ cbNO k := by
  have := cbMo_nonneg hk; have := one_le_kb hk
  unfold cbNO
  have : 0 ≤ 16 / 3 * cbMo k * 8547 ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (cbMo_nonneg hk)) (by norm_num)
  have : 0 ≤ 4 * (9 * (kNine * kS k)) * 8547 := by nlinarith
  linarith

lemma cbNC_nonneg : 0 ≤ cbNC k := by
  have := cbMc_nonneg hk; have := one_le_kb hk
  unfold cbNC
  have : 0 ≤ 16 / 3 * cbMc k * 10400 ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (cbMc_nonneg hk)) (by norm_num)
  have : 0 ≤ 4 * (23 * (kNine * kS k)) * 10400 := by nlinarith
  linarith

lemma gcC_nonneg : 0 ≤ gcA (cbMc k) 10400 (23 * (kNine * kS k)) 32 :=
  gcA_nonneg (cbMc_nonneg hk) (by norm_num) (by have := one_le_kb hk; linarith) (by norm_num)

omit hk in
lemma gcT_nonneg : 0 ≤ gcA (cbMt k) 1 (cbBt k) 2 :=
  gcA_nonneg (cbMt_nonneg k) (by norm_num) (cbBt_nonneg k) (by norm_num)

omit hk in
lemma cbNT_nonneg : 0 ≤ cbNT k := by
  have := cbMt_nonneg k; have := cbBt_nonneg k
  unfold cbNT
  have : 0 ≤ 16 / 3 * cbMt k * 1 ^ 2 := by nlinarith
  have : 0 ≤ 4 * cbBt k * 1 := by nlinarith
  linarith

lemma cbLev_nonneg : 0 ≤ cbLev k C a Cr sr := by
  have h1 := cbSP_nonneg hk C a; have h2 := cbFT_nonneg (k := k) C a; have h3 := cbCo_nonneg hk Cr sr
  have h4 := gcC_nonneg hk; have hb := one_le_kb hk
  unfold cbLev
  have : 0 ≤ 12 * (kNine * kS k) * cbSP k C a := mul_nonneg (by linarith) h1
  have : 0 ≤ 400000 * (kNine * kS k) ^ 2 * cbCo k Cr sr := mul_nonneg (by positivity) h3
  linarith

lemma cbPL_nonneg : 0 ≤ cbPL k C a Cr sr := by
  have h1 := cbSP_nonneg hk C a; have h2 := cbFT_nonneg (k := k) C a; have h3 := cbNO_nonneg hk
  have h4 := cbNC_nonneg hk; have hb := one_le_kb hk; have h5 := cbTj_nonneg Cr sr; have h6 := one_le_cbR hk
  unfold cbPL
  have : 0 ≤ cbR k * (cbTj Cr sr + cbNO k) := mul_nonneg (by linarith) (by linarith)
  have : 0 ≤ 800000 * (kNine * kS k) ^ 2 * (cbR k * (cbTj Cr sr + cbNO k)) := mul_nonneg (by positivity) this
  have : 0 ≤ 12 * (kNine * kS k) * (cbSP k C a + 800000 * (kNine * kS k) ^ 2 * (cbR k * (cbTj Cr sr + cbNO k))) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

lemma cbPlays_nonneg : 0 ≤ cbPlays k C a Cr sr := by
  have := cbPL_nonneg hk C a Cr sr; have := cbNT_nonneg (k := k)
  unfold cbPlays
  linarith

end Consts

lemma gw_zero : gaussianWidth ({0} : Set (Euc D)) (stdGaussian (Euc D)) = 0 := by
  have hs : ∀ ξ : Euc D, supportFn ({0} : Set (Euc D)) ξ = 0 := by
    intro ξ
    unfold supportFn
    rw [ciSup_unique]
    simp
  unfold gaussianWidth
  simp [hs]

section Total

variable {k : LGConst} {C : ℝ} {a : ℕ} {G δL : ℝ} (R : SRange k C a D G δL)
include R

/-- A product of two monomials. -/
lemma SRange.mul_le_sMon {x y A A' : ℝ} {p q r p' q' r' : ℕ} (hy0 : 0 ≤ y) (hA : 0 ≤ A)
    (hx : x ≤ sMon D G δL A p q r) (hy : y ≤ sMon D G δL A' p' q' r') :
    x * y ≤ sMon D G δL (A * A') (p + p') (q + q') (r + r') := by
  rw [← sMon_mul]
  exact mul_le_mul hx hy hy0 (R.sMon_nonneg hA p q r)

/-- `G''_j` times a monomial: `G''_j ≤ 3 w`. -/
lemma SRange.Gpp_mul_sMon {A : ℝ} (j p q r : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ sMon D G δL A p q (r + 1)) : sGj D G j / sC * x ≤ sMon D G δL (3 * A) p q r := by
  have hG := R.Gpp_le j
  have hG0 := (R.Gpp_pos j).le
  calc sGj D G j / sC * x ≤ 3 * (topKappa2 D * G) * sMon D G δL A p q (r + 1) :=
        mul_le_mul hG hx hx0 (by linarith [R.w_pos])
    _ = 3 * sMon D G δL A p q r := by rw [mul_assoc, R.w_mul_sMon]
    _ = _ := sMon_smul G δL 3 A p q r

variable (hk : k.Valid)

include hk in
/-- `K ≤ 12 K_b u Λ²`. -/
lemma SRange.K_sMon (j : ℕ) (hj : j ≤ 11) : ((sP k C a D G j).K : ℝ) ≤ sMon D G δL (12 * (kNine * kS k)) 1 2 0 := by
  have h1 := R.K_le (k := k) (C := C) (a := a) j
  have h2 := R.r_le hk hj (C := C) (a := a)
  rw [← sMon_smul]
  linarith

include hk in
/-- `N_tot ≤ 400000 K_b² u² Λ⁴`. -/
lemma SRange.Ntot_sMon (j : ℕ) (hj : j ≤ 11) :
    ((sP k C a D G j).Ntot : ℝ) ≤ sMon D G δL (400000 * (kNine * kS k) ^ 2) 2 4 0 := by
  have h1 := R.Ntot_le (k := k) (C := C) (a := a) j
  have h2 := R.r_le hk hj (C := C) (a := a)
  have h0 : 0 ≤ sDj k D G j / sR1 k C a D G := by have := R.hundred_le_r (k := k) (C := C) (a := a) j; linarith
  have h3 := pow_le_pow_left₀ h0 h2 2
  calc ((sP k C a D G j).Ntot : ℝ) ≤ 400000 * (sDj k D G j / sR1 k C a D G) ^ 2 := h1
    _ ≤ 400000 * sMon D G δL (kNine * kS k) 1 2 0 ^ 2 := by linarith
    _ = _ := by unfold sMon; ring

/-- **The trivial stage frame** `φ = 0`, `ψ⋆ = 0`, `K_out = {0}` of level `j`: the plays of a stage are billed
through it. -/
lemma SRange.trivFrame (j : ℕ) (hj : j ≤ 11) :
    StageFrame (sP k C a D G j) (fun _ : Euc D => (0 : ℝ)) 0 ({0} : Set (Euc D)) := by
  have hDj := R.Dj_pos (k := k) j
  refine ⟨?_, convexOn_const 0 convex_univ, ?_, fun _ => le_rfl, Set.mem_singleton 0, ?_,
    Bornology.isBounded_singleton, ?_⟩
  · show Module.finrank ℝ (Euc D) = D
    exact finrank_euclideanSpace_fin
  · intro x y
    show |(0 : ℝ) - 0| ≤ 5 / 2 * √2 / √(D : ℝ) * ‖x - y‖
    rw [sub_self, abs_zero]
    positivity
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [Metric.mem_closedBall, dist_self]
    show (0 : ℝ) ≤ 3 * sDj k D G j
    linarith
  · show sCpad * (gaussianWidth ({0} : Set (Euc D)) (stdGaussian (Euc D)) + sDj k D G j * √(2 * log 128)) /
      √(sC0 (√2) (sR1 k C a D G) (sGj D G j / sC) D * D) ≤ sR1 k C a D G
    rw [gw_zero, zero_add]
    have hR := le_max_right ((D : ℝ) ^ (7 / 8 : ℝ))
      (sCpad * (3 * sDj k D G 11 / topDS k D G * (sWbar C a D G + topDS k D G) +
        sDj k D G 11 * √(2 * log 128)) / √(25 * D))
    have h11 := sDj_mono k D G hj R.D0_pos.le
    have hW := sWbar_nonneg R.D1 R.G0 R.G1 R.κG1 C a
    have hDS := topDS_nonneg k D G
    have hs : 0 ≤ √(2 * log 128) := Real.sqrt_nonneg _
    have hC0 := sC0_ge (√2) (sR1 k C a D G) (sGj D G j / sC) D
    have hD0 : (0 : ℝ) < D := lt_of_lt_of_le one_pos R.D_one
    have hpad : (0 : ℝ) < sCpad := by unfold sCpad; norm_num
    have h3 : 0 ≤ 3 * sDj k D G 11 / topDS k D G * (sWbar C a D G + topDS k D G) := by
      have := R.Dj_pos (k := k) 11
      exact mul_nonneg (div_nonneg (by linarith) hDS) (by linarith)
    have hnum : sCpad * (sDj k D G j * √(2 * log 128)) ≤
        sCpad * (3 * sDj k D G 11 / topDS k D G * (sWbar C a D G + topDS k D G) + sDj k D G 11 * √(2 * log 128)) := by
      have := mul_le_mul_of_nonneg_right h11 hs
      exact mul_le_mul_of_nonneg_left (by linarith) hpad.le
    have hden : √(25 * (D : ℝ)) ≤ √(sC0 (√2) (sR1 k C a D G) (sGj D G j / sC) D * D) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hC0 hD0.le)
    have hden0 : 0 < √(25 * (D : ℝ)) := Real.sqrt_pos.2 (by linarith)
    refine le_trans ?_ hR
    calc sCpad * (sDj k D G j * √(2 * log 128)) / √(sC0 (√2) (sR1 k C a D G) (sGj D G j / sC) D * D)
        ≤ sCpad * (sDj k D G j * √(2 * log 128)) / √(25 * (D : ℝ)) :=
          div_le_div_of_nonneg_left (mul_nonneg hpad.le (mul_nonneg hDj.le hs)) hden0 hden
      _ ≤ _ := div_le_div_of_nonneg_right hnum hden0.le

include hk in
/-- The plays of the stage of level `j`, through the trivial frame. -/
lemma SRange.St_le (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ} (hReg : RegThreeHalvesN Cr sr) (j : ℕ) (hj : j ≤ 11) :
    ((sQ hSt hReg k C a D G δL j).St.bound : ℝ) ≤ sMon D G δL (cbSP k C a) 22 (2 * a + 6) 2 := by
  have h := ((R.sQ_ok hSt hReg hj).stage _ _ _ (R.trivFrame j hj)).plays
  have h' : ((sQ hSt hReg k C a D G δL j).St.bound : ℝ) ≤ stagePlaysN (sP k C a D G j) := by exact_mod_cast h
  exact h'.trans (R.stagePlaysN_le hk hj)

include hk in
/-- **The bill of level `j` from a good start**: `≤ c_{lev} u²³ Λ^{q₀}/w`. -/
lemma SRange.levCost_le (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ} (hReg : RegThreeHalvesN Cr sr) (j : ℕ) (hj : j ≤ 11)
    {θ : TopParam D} {fs : ℝ} (hc0 : 0 ≤ θ.2.1 - fs) (hc1 : θ.2.1 - fs ≤ 6.5 * topH1 D G) :
    sLevCost k C a G (sQ hSt hReg k C a D G δL j) j θ fs (sPst k C a D G j) (sDi k C a D G j) ≤
      ENNReal.ofReal (sMon D G δL (cbLev k C a Cr sr) 23 (2 * a + 2 * sr + 9) 1) := by
  have hkb := one_le_kb hk
  have hco := R.OCo_le hj hk hSt hReg hc0 hc1
  have hoct := R.octCostB_le j
    (sOCo k G (sQ hSt hReg k C a D G δL j).toSOctPar j θ fs (topKappa3 D * (sGj D G j / sC) / (80 * bbC f2cE)))
  have hlct := R.LCt_le hk hj hSt hReg hc0 hc1
  have hG0 : (0 : ℝ) ≤ (sP k C a D G j).G := (R.Gpp_pos j).le
  have hK0 : (0 : ℝ) ≤ (sP k C a D G j).K := Nat.cast_nonneg _
  have hSP0 : (0 : ℝ) ≤ stagePlaysN (sP k C a D G j) := Nat.cast_nonneg _
  have hF0 : (0 : ℝ) ≤ finT (sP k C a D G j) := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ (sP k C a D G j).Ntot := Nat.cast_nonneg _
  have hcSP := cbSP_nonneg hk C a
  have hcFT := cbFT_nonneg (k := k) C a
  have hcCo := cbCo_nonneg hk Cr sr
  have hgC := gcC_nonneg hk
  -- (a) the stages
  have h1 : ((sP k C a D G j).K : ℝ) * stagePlaysN (sP k C a D G j) ≤
      sMon D G δL (12 * (kNine * kS k) * cbSP k C a) 23 (2 * a + 2 * sr + 9) 2 :=
    (R.mul_le_sMon hSP0 (by linarith) (R.K_sMon hk j hj) (R.stagePlaysN_le hk hj)).trans
      (R.sMon_mono (mul_nonneg (by linarith) hcSP) le_rfl (by norm_num) (by omega) le_rfl)
  have ha : ((sP k C a D G j).K : ℝ) * (stagePlaysN (sP k C a D G j) * (sP k C a D G j).G) ≤
      sMon D G δL (3 * (12 * (kNine * kS k) * cbSP k C a)) 23 (2 * a + 2 * sr + 9) 1 := by
    rw [show ((sP k C a D G j).K : ℝ) * (stagePlaysN (sP k C a D G j) * (sP k C a D G j).G) =
      (sP k C a D G j).G * ((sP k C a D G j).K * stagePlaysN (sP k C a D G j)) by ring]
    exact R.Gpp_mul_sMon j 23 (2 * a + 2 * sr + 9) 1 (mul_nonneg hK0 hSP0) h1
  -- (b) the final stage
  have h2 : (finT (sP k C a D G j) : ℝ) ≤ sMon D G δL (cbFT k C a) 23 (2 * a + 2 * sr + 9) 2 :=
    (R.finT_le hk hj).trans (R.sMon_mono (by have := cbT_nonneg k C a; linarith) le_rfl (by norm_num) (by omega) le_rfl)
  have hb : (sP k C a D G j).G * finT (sP k C a D G j) ≤ sMon D G δL (3 * cbFT k C a) 23 (2 * a + 2 * sr + 9) 1 :=
    R.Gpp_mul_sMon j 23 (2 * a + 2 * sr + 9) 1 hF0 h2
  -- (c) the oracles
  have hc : ((sP k C a D G j).Ntot : ℝ) * sMon D G δL (cbCo k Cr sr) 21 (2 * sr + 4 + 1) 1 ≤
      sMon D G δL (400000 * (kNine * kS k) ^ 2 * cbCo k Cr sr) 23 (2 * a + 2 * sr + 9) 1 :=
    (R.mul_le_sMon (R.sMon_nonneg hcCo _ _ _) (by positivity) (R.Ntot_sMon hk j hj) le_rfl).trans
      (R.sMon_mono (mul_nonneg (by positivity) hcCo) le_rfl (by norm_num) (by omega) le_rfl)
  -- (d) the check
  have hd : sMon D G δL (gcA (cbMc k) 10400 (23 * (kNine * kS k)) 32) 8 4 1 ≤
      sMon D G δL (gcA (cbMc k) 10400 (23 * (kNine * kS k)) 32) 23 (2 * a + 2 * sr + 9) 1 :=
    R.sMon_mono hgC le_rfl (by norm_num) (by omega) le_rfl
  have hX1 : 0 ≤ 33 * (((sP k C a D G j).K : ℝ) * (stagePlaysN (sP k C a D G j) * (sP k C a D G j).G)) +
      5.8 * ((sP k C a D G j).G * finT (sP k C a D G j)) := by positivity
  have hNs : 0 ≤ ((sP k C a D G j).Ntot : ℝ) * sMon D G δL (cbCo k Cr sr) 21 (2 * sr + 4 + 1) 1 :=
    mul_nonneg hN0 (R.sMon_nonneg hcCo _ _ _)
  have hg : 0 ≤ sMon D G δL (gcA (cbMc k) 10400 (23 * (kNine * kS k)) 32) 8 4 1 := R.sMon_nonneg hgC _ _ _
  have hsum : octCostB (sP k C a D G j) (sPst k C a D G j) (sDi k C a D G j)
        (sOCo k G (sQ hSt hReg k C a D G δL j).toSOctPar j θ fs (topKappa3 D * (sGj D G j / sC) / (80 * bbC f2cE))) +
        sLCt D G (sQ hSt hReg k C a D G δL j) j θ fs ≤
      ENNReal.ofReal (33 * (((sP k C a D G j).K : ℝ) * (stagePlaysN (sP k C a D G j) * (sP k C a D G j).G)) +
        5.8 * ((sP k C a D G j).G * finT (sP k C a D G j)) +
        ((sP k C a D G j).Ntot : ℝ) * sMon D G δL (cbCo k Cr sr) 21 (2 * sr + 4 + 1) 1 +
        sMon D G δL (gcA (cbMc k) 10400 (23 * (kNine * kS k)) 32) 8 4 1) := by
    calc _ ≤ ENNReal.ofReal (33 * (((sP k C a D G j).K : ℝ) * (stagePlaysN (sP k C a D G j) * (sP k C a D G j).G)) +
            5.8 * ((sP k C a D G j).G * finT (sP k C a D G j))) +
          ((sP k C a D G j).Ntot : ℝ≥0∞) * sOCo k G (sQ hSt hReg k C a D G δL j).toSOctPar j θ fs
            (topKappa3 D * (sGj D G j / sC) / (80 * bbC f2cE)) +
          ENNReal.ofReal (sMon D G δL (gcA (cbMc k) 10400 (23 * (kNine * kS k)) 32) 8 4 1) := add_le_add hoct hlct
      _ ≤ ENNReal.ofReal (33 * (((sP k C a D G j).K : ℝ) * (stagePlaysN (sP k C a D G j) * (sP k C a D G j).G)) +
            5.8 * ((sP k C a D G j).G * finT (sP k C a D G j))) +
          ((sP k C a D G j).Ntot : ℝ≥0∞) * ENNReal.ofReal (sMon D G δL (cbCo k Cr sr) 21 (2 * sr + 4 + 1) 1) +
          ENNReal.ofReal (sMon D G δL (gcA (cbMc k) 10400 (23 * (kNine * kS k)) 32) 8 4 1) := by gcongr
      _ = _ := by
          rw [natCast_mul_ofReal, ← ENNReal.ofReal_add hX1 hNs, ← ENNReal.ofReal_add (add_nonneg hX1 hNs) hg]
  have hreal : 50 * (33 * (((sP k C a D G j).K : ℝ) * (stagePlaysN (sP k C a D G j) * (sP k C a D G j).G)) +
        5.8 * ((sP k C a D G j).G * finT (sP k C a D G j)) +
        ((sP k C a D G j).Ntot : ℝ) * sMon D G δL (cbCo k Cr sr) 21 (2 * sr + 4 + 1) 1 +
        sMon D G δL (gcA (cbMc k) 10400 (23 * (kNine * kS k)) 32) 8 4 1) ≤
      sMon D G δL (cbLev k C a Cr sr) 23 (2 * a + 2 * sr + 9) 1 := by
    calc _ ≤ 50 * (33 * sMon D G δL (3 * (12 * (kNine * kS k) * cbSP k C a)) 23 (2 * a + 2 * sr + 9) 1 +
          5.8 * sMon D G δL (3 * cbFT k C a) 23 (2 * a + 2 * sr + 9) 1 +
          sMon D G δL (400000 * (kNine * kS k) ^ 2 * cbCo k Cr sr) 23 (2 * a + 2 * sr + 9) 1 +
          sMon D G δL (gcA (cbMc k) 10400 (23 * (kNine * kS k)) 32) 23 (2 * a + 2 * sr + 9) 1) := by linarith
      _ = _ := by unfold sMon cbLev; ring
  have hM : (sQ hSt hReg k C a D G δL j).M = 50 := rfl
  unfold sLevCost
  rw [hM]
  calc _ ≤ ((50 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (33 * (((sP k C a D G j).K : ℝ) * (stagePlaysN (sP k C a D G j) *
          (sP k C a D G j).G)) + 5.8 * ((sP k C a D G j).G * finT (sP k C a D G j)) +
          ((sP k C a D G j).Ntot : ℝ) * sMon D G δL (cbCo k Cr sr) 21 (2 * sr + 4 + 1) 1 +
          sMon D G δL (gcA (cbMc k) 10400 (23 * (kNine * kS k)) 32) 8 4 1) := mul_le_mul' le_rfl hsum
    _ = ENNReal.ofReal (50 * (33 * (((sP k C a D G j).K : ℝ) * (stagePlaysN (sP k C a D G j) *
          (sP k C a D G j).G)) + 5.8 * ((sP k C a D G j).G * finT (sP k C a D G j)) +
          ((sP k C a D G j).Ntot : ℝ) * sMon D G δL (cbCo k Cr sr) 21 (2 * sr + 4 + 1) 1 +
          sMon D G δL (gcA (cbMc k) 10400 (23 * (kNine * kS k)) 32) 8 4 1)) := by
        rw [natCast_mul_ofReal]
        norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

include hk in
/-- **The plays of level `j`**: `≤ c_{PL} u²³ Λ^{q₀}/w²`. -/
lemma SRange.levPlays_le (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ} (hReg : RegThreeHalvesN Cr sr) (j : ℕ) (hj : j ≤ 11)
    (hτ : 0 < (sP k C a D G j).τ0) :
    ((sLevM k C a G (sQ hSt hReg k C a D G δL j) j hτ).bound : ℝ) ≤
      sMon D G δL (cbPL k C a Cr sr) 23 (2 * a + 2 * sr + 9) 2 := by
  have hkb := one_le_kb hk
  have hcSP := cbSP_nonneg hk C a
  have hcFT := cbFT_nonneg (k := k) C a
  have hcNO := cbNO_nonneg hk
  have hcNC := cbNC_nonneg hk
  have hcTj := cbTj_nonneg Cr sr
  have hcR := one_le_cbR hk
  have hSt' := R.St_le hk hSt hReg j hj
  have hR : ((sQ hSt hReg k C a D G δL j).R : ℝ) ≤ sMon D G δL (cbR k) 0 1 0 := by
    have h : ((sQ hSt hReg k C a D G δL j).R : ℝ) ≤ cbR k * log (sY D G δL) := R.Rj_le hk hj
    refine h.trans (le_of_eq ?_)
    unfold sMon
    ring
  have hT : ((sQ hSt hReg k C a D G δL j).T : ℝ) ≤ sMon D G δL (cbTj Cr sr) 18 (2 * sr + 2) 2 :=
    (show ((sQ hSt hReg k C a D G δL j).T : ℝ) ≤ sMon D G δL (cbTj Cr sr) 18 (2 * sr) 2 from R.Tj_le hj Cr sr).trans
      (R.sMon_mono hcTj le_rfl le_rfl (by omega) le_rfl)
  have hNO : ((sOVP D (sGj D G j / sC) (sQ hSt hReg k C a D G δL j).w0 (sQ hSt hReg k C a D G δL j).m
      (sQ hSt hReg k C a D G δL j).Lt).N : ℝ) ≤ sMon D G δL (cbNO k) 18 (2 * sr + 2) 2 :=
    (show ((sOVP D (sGj D G j / sC) (sQ hSt hReg k C a D G δL j).w0 (sQ hSt hReg k C a D G δL j).m
      (sQ hSt hReg k C a D G δL j).Lt).N : ℝ) ≤ sMon D G δL (cbNO k) 4 2 2 from R.NO_le hk hj).trans
      (R.sMon_mono hcNO le_rfl (by norm_num) (by omega) le_rfl)
  have hTN : ((sQ hSt hReg k C a D G δL j).T : ℝ) + (sOVP D (sGj D G j / sC) (sQ hSt hReg k C a D G δL j).w0
      (sQ hSt hReg k C a D G δL j).m (sQ hSt hReg k C a D G δL j).Lt).N ≤
      sMon D G δL (cbTj Cr sr + cbNO k) 18 (2 * sr + 2) 2 := by
    rw [← sMon_add]
    linarith
  have hRTN := R.mul_le_sMon (by positivity) (by linarith) hR hTN
  have hN : ((sP k C a D G j).Ntot : ℝ) + 1 ≤ sMon D G δL (2 * (400000 * (kNine * kS k) ^ 2)) 2 4 0 := by
    have h1 := R.Ntot_sMon hk j hj
    have h2 : (1 : ℝ) ≤ (sP k C a D G j).Ntot := by exact_mod_cast R.one_le_Ntot (k := k) (C := C) (a := a) j
    rw [← sMon_smul]
    linarith
  have hNRTN := (R.mul_le_sMon (by positivity) (by positivity) hN hRTN).trans
    (R.sMon_mono (by positivity) le_rfl (show 2 + (0 + 18) ≤ 22 by norm_num)
      (show 4 + (1 + (2 * sr + 2)) ≤ 2 * a + 2 * sr + 7 by omega) (show 0 + (0 + 2) ≤ 2 by norm_num))
  have hS2 : ((sQ hSt hReg k C a D G δL j).St.bound : ℝ) ≤ sMon D G δL (cbSP k C a) 22 (2 * a + 2 * sr + 7) 2 :=
    hSt'.trans (R.sMon_mono hcSP le_rfl le_rfl (by omega) le_rfl)
  have hIn : ((sQ hSt hReg k C a D G δL j).St.bound : ℝ) + ((sP k C a D G j).Ntot + 1) *
      ((sQ hSt hReg k C a D G δL j).R * ((sQ hSt hReg k C a D G δL j).T +
        (sOVP D (sGj D G j / sC) (sQ hSt hReg k C a D G δL j).w0 (sQ hSt hReg k C a D G δL j).m
          (sQ hSt hReg k C a D G δL j).Lt).N)) ≤
      sMon D G δL (cbSP k C a + 2 * (400000 * (kNine * kS k) ^ 2) * (cbR k * (cbTj Cr sr + cbNO k))) 22
        (2 * a + 2 * sr + 7) 2 := by
    rw [← sMon_add]
    linarith
  have hKIn := (R.mul_le_sMon (by positivity) (by linarith) (R.K_sMon hk j hj) hIn).trans
    (R.sMon_mono (mul_nonneg (by linarith) (by positivity)) le_rfl (show 1 + 22 ≤ 23 by norm_num)
      (show 2 + (2 * a + 2 * sr + 7) ≤ 2 * a + 2 * sr + 9 by omega) (show 0 + 2 ≤ 2 by norm_num))
  have hF : (finT (sP k C a D G j) : ℝ) ≤ sMon D G δL (cbFT k C a) 23 (2 * a + 2 * sr + 9) 2 :=
    (R.finT_le hk hj).trans (R.sMon_mono (by have := cbT_nonneg k C a; linarith) le_rfl (by norm_num) (by omega) le_rfl)
  have hNC : ((sVP D G (sQ hSt hReg k C a D G δL j) j).N : ℝ) ≤ sMon D G δL (cbNC k) 23 (2 * a + 2 * sr + 9) 2 :=
    (R.NC_le hk hj hSt hReg).trans (R.sMon_mono hcNC le_rfl (by norm_num) (by omega) le_rfl)
  have hM : (sQ hSt hReg k C a D G δL j).M = 50 := rfl
  rw [sLevM_bound, hM]
  push_cast
  calc _ ≤ 50 * (sMon D G δL (12 * (kNine * kS k) *
          (cbSP k C a + 2 * (400000 * (kNine * kS k) ^ 2) * (cbR k * (cbTj Cr sr + cbNO k)))) 23
          (2 * a + 2 * sr + 9) 2 +
        2 * sMon D G δL (cbFT k C a) 23 (2 * a + 2 * sr + 9) 2 +
        sMon D G δL (cbNC k) 23 (2 * a + 2 * sr + 9) 2) := by linarith
    _ = _ := by unfold sMon cbPL; ring

include hk in
/-- **The price of Case S**: the right side of `sTop_ecostN` at the numbers of `sTopS` is at most
`c_o u²³ Λ^{q₀+1}/w`. -/
theorem SRange.price_le (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ} (hReg : RegThreeHalvesN Cr sr) {θ : TopParam D}
    {fs : ℝ} (hc0 : 0 ≤ θ.2.1 - fs) (hc1 : θ.2.1 - fs ≤ 6.5 * topH1 D G) (hτ : ∀ j, 0 < (sP k C a D G j).τ0) :
    ((sTopS hSt hReg k C a D G δL).R : ℝ≥0∞) *
      ((∑ j ∈ Finset.range (11 + 1), ENNReal.ofReal sC *
          sLevCost k C a G ((sTopS hSt hReg k C a D G δL).Q j) j θ fs (sPst k C a D G j) (sDi k C a D G j) +
        ∑ j ∈ Finset.range 11,
          ((sLevM k C a G ((sTopS hSt hReg k C a D G δL).Q (j + 1)) (j + 1) (hτ (j + 1))).bound : ℝ≥0∞) *
            ENNReal.ofReal (2 * topH1 D G + 11) *
            (((sTopS hSt hReg k C a D G δL).Q j).M * sDc ((sTopS hSt hReg k C a D G δL).Q j))) +
        sTopCt k G (sTopS hSt hReg k C a D G δL) θ fs) ≤
      ENNReal.ofReal (sMon D G δL (cbPrice k C a Cr sr) 23 (2 * a + 2 * sr + 9 + 1) 1) := by
  have hc := sC_bounds
  have hLv := cbLev_nonneg hk C a Cr sr
  have hPL := cbPL_nonneg hk C a Cr sr
  have hgT := gcT_nonneg (k := k)
  have hLv0 := R.sMon_nonneg hLv 23 (2 * a + 2 * sr + 9) 1
  have hPL0 := R.sMon_nonneg hPL 23 (2 * a + 2 * sr + 9) 1
  have hgT0 := R.sMon_nonneg hgT 23 (2 * a + 2 * sr + 9) 1
  have hh1 := R.HN.h1
  have hh0 := topH1_nonneg (D := D) R.G0
  -- the levels
  have hS1 : ∑ j ∈ Finset.range (11 + 1), ENNReal.ofReal sC *
      sLevCost k C a G ((sTopS hSt hReg k C a D G δL).Q j) j θ fs (sPst k C a D G j) (sDi k C a D G j) ≤
      ENNReal.ofReal (12 * (11 * sMon D G δL (cbLev k C a Cr sr) 23 (2 * a + 2 * sr + 9) 1)) := by
    have h : ∀ j ∈ Finset.range (11 + 1), ENNReal.ofReal sC *
        sLevCost k C a G ((sTopS hSt hReg k C a D G δL).Q j) j θ fs (sPst k C a D G j) (sDi k C a D G j) ≤
        ENNReal.ofReal (11 * sMon D G δL (cbLev k C a Cr sr) 23 (2 * a + 2 * sr + 9) 1) := by
      intro j hj
      have hj' : j ≤ 11 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hc.2) (R.levCost_le hk hSt hReg j hj' hc0 hc1)
    refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, natCast_mul_ofReal]
    norm_num
  -- the bad branches
  have hS2 : ∑ j ∈ Finset.range 11,
      ((sLevM k C a G ((sTopS hSt hReg k C a D G δL).Q (j + 1)) (j + 1) (hτ (j + 1))).bound : ℝ≥0∞) *
        ENNReal.ofReal (2 * topH1 D G + 11) *
        (((sTopS hSt hReg k C a D G δL).Q j).M * sDc ((sTopS hSt hReg k C a D G δL).Q j)) ≤
      ENNReal.ofReal (11 * sMon D G δL (cbPL k C a Cr sr) 23 (2 * a + 2 * sr + 9) 1) := by
    have h : ∀ j ∈ Finset.range 11,
        ((sLevM k C a G ((sTopS hSt hReg k C a D G δL).Q (j + 1)) (j + 1) (hτ (j + 1))).bound : ℝ≥0∞) *
          ENNReal.ofReal (2 * topH1 D G + 11) *
          (((sTopS hSt hReg k C a D G δL).Q j).M * sDc ((sTopS hSt hReg k C a D G δL).Q j)) ≤
        ENNReal.ofReal (sMon D G δL (cbPL k C a Cr sr) 23 (2 * a + 2 * sr + 9) 1) := by
      intro j hj
      have hj' : j + 1 ≤ 11 := Finset.mem_range.mp hj
      have hB := R.levPlays_le hk hSt hReg (j + 1) hj' (hτ (j + 1))
      have hB0 : (0 : ℝ) ≤ ((sLevM k C a G (sQ hSt hReg k C a D G δL (j + 1)) (j + 1) (hτ (j + 1))).bound : ℝ) :=
        Nat.cast_nonneg _
      have hEc := R.Ec_pos
      have hY := R.Y_pos
      have hdc : sDc ((sTopS hSt hReg k C a D G δL).Q j) = ENNReal.ofReal (sEc D G δL) :=
        dc_eq (gL (sWc D G j) (sBc k C a D G j)) hEc
      have hM : ((sTopS hSt hReg k C a D G δL).Q j).M = 50 := rfl
      rw [hdc, hM, natCast_mul_ofReal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiv := R.sMon_div_Y hPL 23 (2 * a + 2 * sr + 9) 1
      have hB' : ((sLevM k C a G ((sTopS hSt hReg k C a D G δL).Q (j + 1)) (j + 1) (hτ (j + 1))).bound : ℝ) ≤
          sMon D G δL (cbPL k C a Cr sr) 23 (2 * a + 2 * sr + 9) 2 := hB
      have hB0' : (0 : ℝ) ≤
          ((sLevM k C a G ((sTopS hSt hReg k C a D G δL).Q (j + 1)) (j + 1) (hτ (j + 1))).bound : ℝ) := hB0
      have e : ((50 : ℕ) : ℝ) * sEc D G δL = 50 / 14400 / sY D G δL := by
        unfold sEc
        field_simp
        ring
      rw [e]
      have hq : (2 * topH1 D G + 11) * (50 / 14400 / sY D G δL) ≤ 1 / sY D G δL := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hY]
        nlinarith
      have hq0 : 0 ≤ (2 * topH1 D G + 11) * (50 / 14400 / sY D G δL) := by positivity
      calc ((sLevM k C a G ((sTopS hSt hReg k C a D G δL).Q (j + 1)) (j + 1) (hτ (j + 1))).bound : ℝ) *
            (2 * topH1 D G + 11) * (50 / 14400 / sY D G δL)
          = ((sLevM k C a G ((sTopS hSt hReg k C a D G δL).Q (j + 1)) (j + 1) (hτ (j + 1))).bound : ℝ) *
            ((2 * topH1 D G + 11) * (50 / 14400 / sY D G δL)) := by ring
        _ ≤ sMon D G δL (cbPL k C a Cr sr) 23 (2 * a + 2 * sr + 9) 2 * (1 / sY D G δL) :=
            mul_le_mul hB' hq hq0 (R.sMon_nonneg hPL _ _ _)
        _ = sMon D G δL (cbPL k C a Cr sr) 23 (2 * a + 2 * sr + 9) (1 + 1) / sY D G δL := by ring
        _ ≤ _ := hdiv
    refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, natCast_mul_ofReal]
    norm_num
  -- the top test
  have hS3 : sTopCt k G (sTopS hSt hReg k C a D G δL) θ fs ≤
      ENNReal.ofReal (sMon D G δL (gcA (cbMt k) 1 (cbBt k) 2) 23 (2 * a + 2 * sr + 9) 1) :=
    (R.TopCt_le hk hSt hReg hc0 hc1).trans
      (ENNReal.ofReal_le_ofReal (R.sMon_mono hgT le_rfl (by norm_num) (by omega) le_rfl))
  have hRt : ((sTopS hSt hReg k C a D G δL).R : ℝ) ≤ 2 * log (sY D G δL) := R.Rtop_le
  have hZ0 : 0 ≤ 12 * (11 * sMon D G δL (cbLev k C a Cr sr) 23 (2 * a + 2 * sr + 9) 1) +
      11 * sMon D G δL (cbPL k C a Cr sr) 23 (2 * a + 2 * sr + 9) 1 +
      sMon D G δL (gcA (cbMt k) 1 (cbBt k) 2) 23 (2 * a + 2 * sr + 9) 1 := by positivity
  calc _ ≤ ((sTopS hSt hReg k C a D G δL).R : ℝ≥0∞) *
        ((ENNReal.ofReal (12 * (11 * sMon D G δL (cbLev k C a Cr sr) 23 (2 * a + 2 * sr + 9) 1)) +
          ENNReal.ofReal (11 * sMon D G δL (cbPL k C a Cr sr) 23 (2 * a + 2 * sr + 9) 1)) +
          ENNReal.ofReal (sMon D G δL (gcA (cbMt k) 1 (cbBt k) 2) 23 (2 * a + 2 * sr + 9) 1)) := by gcongr
    _ = ENNReal.ofReal (((sTopS hSt hReg k C a D G δL).R : ℝ) *
          (12 * (11 * sMon D G δL (cbLev k C a Cr sr) 23 (2 * a + 2 * sr + 9) 1) +
          11 * sMon D G δL (cbPL k C a Cr sr) 23 (2 * a + 2 * sr + 9) 1 +
          sMon D G δL (gcA (cbMt k) 1 (cbBt k) 2) 23 (2 * a + 2 * sr + 9) 1)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) hgT0,
          natCast_mul_ofReal]
    _ ≤ ENNReal.ofReal (2 * log (sY D G δL) *
          (12 * (11 * sMon D G δL (cbLev k C a Cr sr) 23 (2 * a + 2 * sr + 9) 1) +
          11 * sMon D G δL (cbPL k C a Cr sr) 23 (2 * a + 2 * sr + 9) 1 +
          sMon D G δL (gcA (cbMt k) 1 (cbBt k) 2) 23 (2 * a + 2 * sr + 9) 1)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hRt hZ0)
    _ = _ := by
        congr 1
        unfold sMon cbPrice
        ring

include hk in
/-- **The plays of Case S**: the machine `sTopM` at the numbers of `sTopS` plays at most `c_b u²³ Λ^{q₀+1}/w²`. -/
theorem SRange.plays_le (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ} (hReg : RegThreeHalvesN Cr sr)
    (hτ : ∀ j, 0 < (sP k C a D G j).τ0) :
    ((sTopM k C a G (sTopS hSt hReg k C a D G δL) hτ).bound : ℝ) ≤
      sMon D G δL (cbPlays k C a Cr sr) 23 (2 * a + 2 * sr + 9 + 1) 2 := by
  have hPL := cbPL_nonneg hk C a Cr sr
  have hNT := cbNT_nonneg (k := k)
  have hsum : ∑ j ∈ Finset.range 12,
      ((sLevM k C a G ((sTopS hSt hReg k C a D G δL).Q j) j (hτ j)).bound : ℝ) ≤
      12 * sMon D G δL (cbPL k C a Cr sr) 23 (2 * a + 2 * sr + 9) 2 := by
    have h : ∀ j ∈ Finset.range 12, ((sLevM k C a G ((sTopS hSt hReg k C a D G δL).Q j) j (hτ j)).bound : ℝ) ≤
        sMon D G δL (cbPL k C a Cr sr) 23 (2 * a + 2 * sr + 9) 2 := fun j hj =>
      R.levPlays_le hk hSt hReg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (hτ j)
    refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have hN : ((sTopVP D G (sTopS hSt hReg k C a D G δL)).N : ℝ) ≤
      sMon D G δL (cbNT k) 23 (2 * a + 2 * sr + 9) 2 :=
    (R.NTop_le hk hSt hReg).trans (R.sMon_mono hNT le_rfl (by norm_num) (by omega) le_rfl)
  have hRt : ((sTopS hSt hReg k C a D G δL).R : ℝ) ≤ 2 * log (sY D G δL) := R.Rtop_le
  have hR0 : (0 : ℝ) ≤ (sTopS hSt hReg k C a D G δL).R := Nat.cast_nonneg _
  have hZ0 : 0 ≤ 12 * sMon D G δL (cbPL k C a Cr sr) 23 (2 * a + 2 * sr + 9) 2 +
      sMon D G δL (cbNT k) 23 (2 * a + 2 * sr + 9) 2 := by
    have := R.sMon_nonneg hPL 23 (2 * a + 2 * sr + 9) 2
    have := R.sMon_nonneg hNT 23 (2 * a + 2 * sr + 9) 2
    linarith
  rw [sTopM_bound]
  push_cast
  calc _ ≤ ((sTopS hSt hReg k C a D G δL).R : ℝ) * (12 * sMon D G δL (cbPL k C a Cr sr) 23 (2 * a + 2 * sr + 9) 2 +
        sMon D G δL (cbNT k) 23 (2 * a + 2 * sr + 9) 2) := mul_le_mul_of_nonneg_left (by linarith) hR0
    _ ≤ 2 * log (sY D G δL) * (12 * sMon D G δL (cbPL k C a Cr sr) 23 (2 * a + 2 * sr + 9) 2 +
        sMon D G δL (cbNT k) 23 (2 * a + 2 * sr + 9) 2) := mul_le_mul_of_nonneg_right hRt hZ0
    _ = _ := by unfold sMon cbPlays; ring

end Total

end BcoDim.Oct30.Count
