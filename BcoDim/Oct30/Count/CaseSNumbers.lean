/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSPick
public import BcoDim.Oct30.Count.CaseSHorizon

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the numbers, and Case S as a threshold oracle

Case S: the numbers of the twelve levels and of the top, as functions of `D`, `G`, `δ_L` and of
the constants, and the conditions `SLevOK` of `sTop_threshold` at these numbers.

* `sY = 2D/(δ_L G)`, the scale of the logarithms; the stage of level `j` chosen by the stage lemma (`sSt`),
  the black box of regret exponent `s` at the horizon `T_j = hT D C_r⁺ ε_j Λ s` (`sBB`, `sTj`),
  `ε_j = κ₃ G''_j/(80 c_φ)`, `Λ = hLam s (c_Y Y)`;
  the sub-leader at confidence `δ_i = 1/(100 N_tot²)` (`sDi`), its test of band `κ₃ G''_j/c_ψ²` and cap `sOBmax`;
  the check of band `0.15 G''_{j+1}` and cap `sBc` at error `ε_c = 1/(14400 Y)` (`sEc`); `M = 50` tries, the radius
  `ρ_j = D_0 + 4.75 D_j + 80^{1/2} R_1` (`sRhoJ`); the top test of band `κ₂ G` and cap `sTopB` at confidence `δ_L`;
* `SRange`: the range of Case S with the facts the numbers use, and `sRange_of`: it holds from a dimension on;
* `sQ_ok`: `SLevOK` at every level, with `p_st = (R/D)²/(32 K)` and the Markov level `2/5`;
* **`sCase_threshold`**: Case S at these numbers is `ThresholdOracleN P 2 δ_L` of the top octave on `topDir θ`.
-/

open MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

namespace BcoDim.Oct30.Count

open Anchor

variable {D : ℕ}

/-! ### The numbers -/

/-- The scale of the logarithms of Case S, `Y = 2D/(δ_L G)`. -/
noncomputable def sY (D : ℕ) (G δL : ℝ) : ℝ := 2 * D / (δL * G)

/-- The factor of the scale of the black box, `c_Y = C_r⁺ + 1 + 80·113 c_ψ 2^{11}/29`. -/
noncomputable def sYc (Cr : ℝ) : ℝ := max Cr 0 + 1 + 80 * 113 * sC * 2 ^ 11 / 29

/-- The mean regret asked of the black box at level `j`, `ε_j = κ₃ G''_j/(80 c_φ)`. -/
noncomputable def sEps (D : ℕ) (G : ℝ) (j : ℕ) : ℝ := topKappa3 D * (sGj D G j / sC) / (80 * bbC f2cE)

/-- The horizon of the black box at level `j`. -/
noncomputable def sTj (Cr : ℝ) (sr : ℕ) (D : ℕ) (G δL : ℝ) (j : ℕ) : ℕ :=
  hT D (max Cr 0) (sEps D G j) (hLam sr (sYc Cr * sY D G δL)) sr

/-- The confidence of the sub-leader of level `j`, `δ_i = 1/(100 N_tot²)`. -/
noncomputable def sDi (k : LGConst) (C : ℝ) (a : ℕ) (D : ℕ) (G : ℝ) (j : ℕ) : ℝ :=
  1 / (100 * ((sP k C a D G j).Ntot : ℝ) ^ 2)

/-- The failure of a stage of level `j`, `p_st = (R/D)²/(32 K)`. -/
noncomputable def sPst (k : LGConst) (C : ℝ) (a : ℕ) (D : ℕ) (G : ℝ) (j : ℕ) : ℝ :=
  ((sP k C a D G j).R / (sP k C a D G j).D) ^ 2 / (32 * (sP k C a D G j).K)

/-- The band of the test of the sub-leader, `κ₃ G''_j/c_ψ²`. -/
noncomputable def sOW (D : ℕ) (G : ℝ) (j : ℕ) : ℝ := topKappa3 D * (sGj D G j / sC) / sC

/-- The radius of the kept outputs of level `j`, `ρ_j = D_0 + 4.75 D_j + (200·2/5)^{1/2} R_1`. -/
noncomputable def sRhoJ (k : LGConst) (C : ℝ) (a : ℕ) (D : ℕ) (G : ℝ) (j : ℕ) : ℝ :=
  sD0 k D G + (4.75 * sDj k D G j + √(200 * (2 / 5 : ℝ)) * sR1 k C a D G)

/-- The band of the check of level `j`, `0.15 G''_{j+1}`. -/
noncomputable def sWc (D : ℕ) (G : ℝ) (j : ℕ) : ℝ := 0.15 * (sGj D G (j + 1) / sC)

/-- The cap of the bill of a point read by the check of level `j`. -/
noncomputable def sBc (k : LGConst) (C : ℝ) (a : ℕ) (D : ℕ) (G : ℝ) (j : ℕ) : ℝ :=
  16.4 * topKappa2 D * G / sC + 5 / 2 * √2 / √(D : ℝ) * sRhoJ k C a D G j

/-- The error of a check, `ε_c = 1/(14400 Y)`. -/
noncomputable def sEc (D : ℕ) (G δL : ℝ) : ℝ := 1 / (14400 * sY D G δL)

/-- The cap of the bill of a point read by the top test, `2 h₁ + (5/2) (2/D)^{1/2} 2 D₁`. -/
noncomputable def sTopB (k : LGConst) (D : ℕ) (G : ℝ) : ℝ :=
  2 * topH1 D G + 5 / 2 * (√(2 / D) * (2 * topD1 k D G))

open Classical in
/-- The stage of level `j`, chosen by Link 3 in the regime. -/
noncomputable def sSt (hSt : LemmaStageN) (k : LGConst) (C : ℝ) (a : ℕ) (D : ℕ) (G : ℝ) (j : ℕ) :
    Machine (Euc D) (Euc D) (Euc D) :=
  if h : Regime (sP k C a D G j) then (hSt (Euc D) (sP k C a D G j) h).choose else Machine.pure id measurable_id

/-- The black box of regret exponent `s` at the horizon `T`. -/
noncomputable def sBB {Cr : ℝ} {sr : ℕ} (hReg : RegThreeHalvesN Cr sr) (D T : ℕ) : Machine (Euc D) Unit (Euc D) :=
  if h : 1 ≤ D ∧ 2 ≤ T then (hReg D h.1 T h.2).choose else Machine.pure (fun _ => 0) measurable_const

/-- **The numbers of level `j`.** -/
noncomputable def sQ (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ} (hReg : RegThreeHalvesN Cr sr) (k : LGConst) (C : ℝ)
    (a : ℕ) (D : ℕ) (G δL : ℝ) (j : ℕ) : SLevPar D where
  St := sSt hSt k C a D G j
  B := sBB hReg D (sTj Cr sr D G δL j)
  T := sTj Cr sr D G δL j
  w0 := gW (sOW D G j) (sOBmax D G (sDj k D G j))
  m := mReps (rReps (sDi k C a D G j)) (gL (sOW D G j) (sOBmax D G (sDj k D G j)))
    (sDi k C a D G j / sY D G δL ^ 2)
  Lt := gL (sOW D G j) (sOBmax D G (sDj k D G j))
  R := rReps (sDi k C a D G j)
  ρ := sRhoJ k C a D G j
  wc := gW (sWc D G j) (sBc k C a D G j)
  mc := mDc (gL (sWc D G j) (sBc k C a D G j)) (sEc D G δL)
  Lc := gL (sWc D G j) (sBc k C a D G j)
  M := 50

/-- **The numbers of the top.** -/
noncomputable def sTopS (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ} (hReg : RegThreeHalvesN Cr sr) (k : LGConst) (C : ℝ)
    (a : ℕ) (D : ℕ) (G δL : ℝ) : STopPar D where
  Q := sQ hSt hReg k C a D G δL
  w0 := gW (topKappa2 D * G) (sTopB k D G)
  m := mReps (rReps δL) (gL (topKappa2 D * G) (sTopB k D G)) (δL / sY D G δL ^ 2)
  L := gL (topKappa2 D * G) (sTopB k D G)
  R := rReps δL

/-! ### The range -/

/-- The range of Case S at `(D, G, δ_L)`, with the facts on the depths the numbers use. -/
structure SRange (k : LGConst) (C : ℝ) (a : ℕ) (D : ℕ) (G δL : ℝ) : Prop where
  D32 : (10 : ℝ) ^ 32 ≤ D
  G0 : 0 < G
  S : topKappa2 D * G < (D : ℝ) ^ (-(7 / 16 : ℝ))
  Ge : exp (-(D : ℝ) ^ sC1 a) ≤ G
  δ0 : 0 < δL
  δ1 : δL < 1
  reg : ∀ j ≤ 11, Regime (sP k C a D G j)
  R1 : sR1 k C a D G ≤ sD0 k D G / 100
  r1 : ∀ j ≤ 11, 1 ≤ sDj k D G j / sR1 k C a D G

/-- **The range holds from a dimension on.** -/
theorem sRange_of (k : LGConst) (hk : k.Valid) (C : ℝ) (a : ℕ) :
    ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, 0 < G → topKappa2 D * G < (D : ℝ) ^ (-(7 / 16 : ℝ)) →
      exp (-(D : ℝ) ^ sC1 a) ≤ G → ∀ δL : ℝ, 0 < δL → δL < 1 → SRange k C a D G δL := by
  obtain ⟨N1, hN1⟩ := sP_regime k hk C a
  obtain ⟨N2, hN2⟩ := caseSRegime_asymp k hk C a
  refine ⟨max (max N1 N2) ⌈(10 : ℝ) ^ 32⌉₊, fun D hD G hG hS hGe δL hδ0 hδ1 => ?_⟩
  have d1 : N1 ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD)
  have d2 : N2 ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD)
  have d32 : (10 : ℝ) ^ 32 ≤ D := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hD)
  exact ⟨d32, hG, hS, hGe, hδ0, hδ1, hN1 D d1 G hG hS hGe, (hN2 D d2 G hG hS hGe 0 (by norm_num)).2.2.1,
    fun j hj => (hN2 D d2 G hG hS hGe j hj).2.2.2.2.2.1⟩

lemma natCast_mul_ofReal (n : ℕ) (x : ℝ) : (n : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (n * x) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

section Range

variable {k : LGConst} {C : ℝ} {a : ℕ} {G δL : ℝ} (R : SRange k C a D G δL)
include R

lemma SRange.HN : CaseSNum D G := caseSNum R.D32 R.G0 R.S

lemma SRange.D1 : 1 ≤ D := by
  have : (1 : ℝ) ≤ D := le_trans (by norm_num) R.D32
  exact_mod_cast this

lemma SRange.D2 : 2 ≤ D := by
  have : (2 : ℝ) ≤ D := le_trans (by norm_num) R.D32
  exact_mod_cast this

lemma SRange.one_le_kappa2 : 1 ≤ topKappa2 D := by
  unfold topKappa2
  exact Real.one_le_rpow (by exact_mod_cast R.D1) (by norm_num)

lemma SRange.one_le_kappa3 : 1 ≤ topKappa3 D := by
  unfold topKappa3
  exact Real.one_le_rpow (by exact_mod_cast R.D1) (by norm_num)

lemma SRange.G1 : G ≤ 1 := by
  have h1 := R.one_le_kappa2
  have h2 := R.HN.k2
  have h0 := R.G0
  nlinarith

lemma SRange.κG1 : topKappa2 D * G ≤ 1 := by have := R.HN.k2; linarith

lemma SRange.Y_pos : 0 < sY D G δL := by
  have := R.G0; have := R.δ0
  have : (0 : ℝ) < D := lt_of_lt_of_le (by norm_num) (show (1 : ℝ) ≤ D by exact_mod_cast R.D1)
  unfold sY
  positivity

lemma SRange.δG : δL * G < 1 := by
  have := R.G1; have := R.δ1; have := R.G0; have := R.δ0
  nlinarith

lemma SRange.D_le_Y : (D : ℝ) ≤ sY D G δL := by
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast R.D1
  have h := R.δG
  have h0 : 0 < δL * G := mul_pos R.δ0 R.G0
  unfold sY
  rw [le_div_iff₀ h0]
  nlinarith

lemma SRange.one_le_Y : 1 ≤ sY D G δL :=
  le_trans (by exact_mod_cast R.D1) R.D_le_Y

lemma SRange.inv_G_le_Y : 1 / G ≤ sY D G δL := by
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast R.D1
  have h0 := R.G0
  have hδ := R.δ0
  unfold sY
  rw [div_le_div_iff₀ h0 (mul_pos hδ h0)]
  have := R.δ1
  nlinarith

lemma SRange.Gpp_pos (j : ℕ) : 0 < sGj D G j / sC := sGpp_pos R.HN R.G0 j


lemma SRange.R1_pos : 0 < sR1 k C a D G := by
  have hD : (0 : ℝ) < D := lt_of_lt_of_le (by norm_num) (show (1 : ℝ) ≤ D by exact_mod_cast R.D1)
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hD _) (le_max_left _ _)

lemma SRange.D0_pos : 0 < sD0 k D G := by have := R.R1_pos; have := R.R1; linarith

lemma SRange.Dj_pos (j : ℕ) : 0 < sDj k D G j := by unfold sDj; have := R.D0_pos; positivity

lemma SRange.D0_le_Dj (j : ℕ) : sD0 k D G ≤ sDj k D G j := by
  have h0 := R.D0_pos
  have h1 : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
  unfold sDj
  nlinarith

lemma SRange.R1_le_Dj (j : ℕ) : sR1 k C a D G ≤ sDj k D G j / 100 := by
  have := R.R1; have := R.D0_le_Dj j; linarith

lemma SRange.K_pos (j : ℕ) : 0 < (sP k C a D G j).K := by
  have h1 := R.R1_pos (k := k)
  have h2 := R.Dj_pos (k := k) j
  show 0 < ⌈8 * √2 * sDj k D G j / sR1 k C a D G⌉₊
  exact Nat.ceil_pos.2 (by positivity)

lemma SRange.one_le_Ntot (j : ℕ) : 1 ≤ (sP k C a D G j).Ntot := by
  have := R.K_pos j
  show 1 ≤ (sP k C a D G j).K + _
  omega

lemma SRange.Kpst (j : ℕ) : ((sP k C a D G j).K : ℝ) * sPst k C a D G j ≤ 1 / 32 := by
  have hK : (0 : ℝ) < (sP k C a D G j).K := by exact_mod_cast R.K_pos j
  have h1 := R.R1_pos (k := k)
  have h2 := R.Dj_pos (k := k) j
  have h3 := R.R1_le_Dj (k := k) j
  have hr : (sR1 k C a D G / sDj k D G j) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    exact pow_le_pow_left₀ h1.le (by linarith) 2
  have e : ((sP k C a D G j).K : ℝ) * sPst k C a D G j = (sR1 k C a D G / sDj k D G j) ^ 2 / 32 := by
    unfold sPst
    show _ * ((sR1 k C a D G / sDj k D G j) ^ 2 / (32 * _)) = _
    field_simp
  rw [e]
  linarith

lemma SRange.Ndi (j : ℕ) : ((sP k C a D G j).Ntot : ℝ) * sDi k C a D G j ≤ 1 / 100 := by
  have hN : (1 : ℝ) ≤ (sP k C a D G j).Ntot := by exact_mod_cast R.one_le_Ntot j
  unfold sDi
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The failure of one try of level `j` is at most `0.9`. -/
lemma SRange.q_le (j : ℕ) :
    (sP k C a D G j).K * ENNReal.ofReal (sPst k C a D G j) + (sP k C a D G j).Ntot * ENNReal.ofReal (sDi k C a D G j) +
      ENNReal.ofReal (0.34 / (2 / 5)) ≤ ENNReal.ofReal 0.9 := by
  have h1 := R.Kpst (k := k) (C := C) (a := a) j
  have h2 := R.Ndi (k := k) (C := C) (a := a) j
  have h1' : 0 ≤ ((sP k C a D G j).K : ℝ) * sPst k C a D G j := by
    unfold sPst; positivity
  have h2' : 0 ≤ ((sP k C a D G j).Ntot : ℝ) * sDi k C a D G j := by
    unfold sDi; positivity
  rw [natCast_mul_ofReal, natCast_mul_ofReal, ← ENNReal.ofReal_add h1' h2',
    ← ENNReal.ofReal_add (add_nonneg h1' h2') (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num at h1 h2 ⊢; linarith)

lemma SRange.Di_pos (j : ℕ) : 0 < sDi k C a D G j := by
  have hN : (0 : ℝ) < (sP k C a D G j).Ntot := by exact_mod_cast R.one_le_Ntot j
  unfold sDi
  positivity

lemma SRange.Di_le (j : ℕ) : sDi k C a D G j ≤ 1 := by
  have hN : (1 : ℝ) ≤ (sP k C a D G j).Ntot := by exact_mod_cast R.one_le_Ntot j
  unfold sDi
  rw [div_le_one (by positivity)]
  nlinarith

lemma SRange.div_Y_sq (x : ℝ) (hx : 0 < x) : 0 < x / sY D G δL ^ 2 ∧ x / sY D G δL ^ 2 ≤ x := by
  have hY := R.one_le_Y
  refine ⟨by have := R.Y_pos; positivity, div_le_self hx.le (one_le_pow₀ hY)⟩

lemma SRange.Ec_pos : 0 < sEc D G δL := by unfold sEc; have := R.Y_pos; positivity

lemma SRange.Ec_le : sEc D G δL ≤ 1 / 14400 := by
  have hY := R.one_le_Y
  unfold sEc
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma SRange.OW_pos (j : ℕ) : 0 < sOW D G j := by
  have := R.Gpp_pos j; have := R.one_le_kappa3; have := sC_bounds
  unfold sOW
  exact div_pos (by positivity) (by linarith)

lemma SRange.Wc_pos (j : ℕ) : 0 < sWc D G j := by
  have := R.Gpp_pos (j + 1); unfold sWc; positivity

lemma SRange.Eps_pos (j : ℕ) : 0 < sEps D G j := by
  have := R.Gpp_pos j; have := R.one_le_kappa3; have := bbC_f2cE_bounds
  unfold sEps
  exact div_pos (by positivity) (by linarith)

/-- `1 ≤ ε_j c_Y Y`: the black box's scale is large enough. -/
lemma SRange.Eps_Y (Cr : ℝ) (j : ℕ) (hj : j ≤ 11) : 1 ≤ sEps D G j * (sYc Cr * sY D G δL) := by
  have hc := sC_bounds
  have hb := bbC_f2cE_bounds
  have hk2 := R.one_le_kappa2
  have hk3 := R.one_le_kappa3
  have hG := R.G0
  have hY := R.inv_G_le_Y
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ 11 := pow_le_pow_right₀ (by norm_num) hj
  have hYc : 80 * 113 * sC * 2 ^ 11 / 29 ≤ sYc Cr := by
    unfold sYc; have := le_max_right Cr 0; linarith
  have hc0 : sC ≠ 0 := ne_of_gt (by linarith [hc.1])
  have hb0 : bbC f2cE ≠ 0 := ne_of_gt (by linarith [hb.1])
  have e : sEps D G j * (80 * 113 * sC * 2 ^ 11 / 29) =
      topKappa3 D * topKappa2 D * G * (113 / bbC f2cE) * (2 ^ 11 / 2 ^ j) := by
    unfold sEps sGj
    field_simp
  have hge : G ≤ sEps D G j * (80 * 113 * sC * 2 ^ 11 / 29) := by
    rw [e]
    have a1 : 1 ≤ 113 / bbC f2cE := by rw [le_div_iff₀ (by linarith)]; linarith
    have a2 : 1 ≤ (2 : ℝ) ^ 11 / 2 ^ j := by rw [le_div_iff₀ (by positivity)]; linarith
    have a3 : 1 ≤ topKappa3 D * topKappa2 D := one_le_mul_of_one_le_of_one_le hk3 hk2
    have a4 : 1 ≤ topKappa3 D * topKappa2 D * (113 / bbC f2cE) * (2 ^ 11 / 2 ^ j) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a3 a1) a2
    calc G = 1 * G := (one_mul G).symm
      _ ≤ topKappa3 D * topKappa2 D * (113 / bbC f2cE) * (2 ^ 11 / 2 ^ j) * G :=
          mul_le_mul_of_nonneg_right a4 hG.le
      _ = _ := by ring
  have hε := R.Eps_pos j
  have h1 : G ≤ sEps D G j * sYc Cr :=
    hge.trans (mul_le_mul_of_nonneg_left hYc hε.le)
  have h2 : 1 ≤ G * sY D G δL := by
    rw [div_le_iff₀ hG] at hY
    linarith
  calc (1 : ℝ) ≤ G * sY D G δL := h2
    _ ≤ sEps D G j * sYc Cr * sY D G δL := mul_le_mul_of_nonneg_right h1 R.Y_pos.le
    _ = _ := by ring

lemma SRange.OBmax_nonneg (j : ℕ) : 0 ≤ sOBmax D G (sDj k D G j) := by
  have := R.Dj_pos (k := k) j; have := sC_bounds; have := R.G0; have := R.one_le_kappa2
  unfold sOBmax
  have : 0 ≤ 16.4 * topKappa2 D * G / sC := div_nonneg (by positivity) (by linarith)
  positivity

lemma SRange.RhoJ_pos (j : ℕ) : 0 < sRhoJ k C a D G j := by
  have := R.D0_pos (k := k); have := R.Dj_pos (k := k) j; have := R.R1_pos (k := k)
  unfold sRhoJ
  positivity

lemma SRange.Bc_nonneg (j : ℕ) : 0 ≤ sBc k C a D G j := by
  have := R.RhoJ_pos (k := k) (C := C) (a := a) j; have := sC_bounds; have := R.G0; have := R.one_le_kappa2
  unfold sBc
  have : 0 ≤ 16.4 * topKappa2 D * G / sC := div_nonneg (by positivity) (by linarith)
  positivity

/-- **The conditions on the numbers of level `j`.** -/
theorem SRange.sQ_ok (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ} (hReg : RegThreeHalvesN Cr sr) {j : ℕ} (hj : j ≤ 11) :
    SLevOK k C a G (sQ hSt hReg k C a D G δL j) j (sPst k C a D G j) (sDi k C a D G j) (2 / 5) where
  regime := R.reg j hj
  stage := by
    intro φ ψs Kout SF
    show StageSpecN _ _ φ ψs Kout (sSt hSt k C a D G j)
    unfold sSt
    rw [dite_eq_left (R.reg j hj)]
    exact (hSt (Euc D) (sP k C a D G j) (R.reg j hj)).choose_spec φ ψs Kout SF
  hT := le_trans (by norm_num) (two_le_hT (D := D) (C := max Cr 0) (ε := sEps D G j)
    (Λ := hLam sr (sYc Cr * sY D G δL)) (s := sr))
  hB := by
    intro Φ hΦ N hN
    have hT2 : 2 ≤ sTj Cr sr D G δL j := two_le_hT
    show (sBB hReg D (sTj Cr sr D G δL j)).elvalN N (physOracle Φ) (physBill Φ) (sTj Cr sr D G δL j) () ≤
      ENNReal.ofReal (sEps D G j * (sTj Cr sr D G δL j))
    unfold sBB
    rw [dite_eq_left ⟨R.D1, hT2⟩]
    refine ((hReg D R.D1 _ hT2).choose_spec Φ hΦ N hN).trans ?_
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast R.D1
    have hY1 := R.one_le_Y
    have hYc1 : 1 ≤ sYc Cr := by
      unfold sYc; have := le_max_right Cr 0; have := sC_bounds; have : 0 ≤ 80 * 113 * sC * 2 ^ 11 / 29 := by
        linarith [sC_bounds.1]
      linarith
    have hDY : (D : ℝ) ≤ sYc Cr * sY D G δL := by
      have := R.D_le_Y
      nlinarith
    have hCY : max Cr 0 ≤ sYc Cr * sY D G δL := by
      have : max Cr 0 ≤ sYc Cr := by
        unfold sYc; have := sC_bounds; have : 0 ≤ 80 * 113 * sC * 2 ^ 11 / 29 := by linarith [sC_bounds.1]
        linarith
      nlinarith
    have hlog := log_hT_le (s := sr) R.D1 (le_max_right Cr 0) (R.Eps_pos j) hDY hCY (R.Eps_Y Cr j hj)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hT_ok' R.D1 (le_max_right Cr 0) (R.Eps_pos j) hlog)
    have hT1 : (1 : ℝ) ≤ sTj Cr sr D G δL j := by exact_mod_cast le_trans (by norm_num) hT2
    have hl : 0 ≤ log (2 * D * (sTj Cr sr D G δL j : ℝ)) := Real.log_nonneg (by nlinarith)
    have hX : 0 ≤ (D : ℝ) ^ (3 / 2 : ℝ) * √(sTj Cr sr D G δL j : ℝ) *
        log (2 * D * (sTj Cr sr D G δL j : ℝ)) ^ sr :=
      mul_nonneg (by positivity) (pow_nonneg hl _)
    have := mul_le_mul_of_nonneg_right (le_max_left Cr 0) hX
    show Cr * (D : ℝ) ^ (3 / 2 : ℝ) * √(sTj Cr sr D G δL j : ℝ) * log (2 * D * (sTj Cr sr D G δL j : ℝ)) ^ sr ≤
      max Cr 0 * (D : ℝ) ^ (3 / 2 : ℝ) * √(sTj Cr sr D G δL j : ℝ) * log (2 * D * (sTj Cr sr D G δL j : ℝ)) ^ sr
    calc _ = Cr * ((D : ℝ) ^ (3 / 2 : ℝ) * √(sTj Cr sr D G δL j : ℝ) *
          log (2 * D * (sTj Cr sr D G δL j : ℝ)) ^ sr) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  hw0 := gW_pos (R.OW_pos j)
  hm := mReps_pos (one_le_rReps _) (R.div_Y_sq _ (R.Di_pos j)).1 ((R.div_Y_sq _ (R.Di_pos j)).2.trans (R.Di_le j))
  hwL := (gW_hL (R.OW_pos j)).le
  hδL := reps_ok (R.div_Y_sq _ (R.Di_pos j)).1 (R.div_Y_sq _ (R.Di_pos j)).2 _
  hwc0 := gW_pos (R.Wc_pos j)
  hmc := mDc_pos _ R.Ec_pos (R.Ec_le.trans (by norm_num))
  hwc := (gW_hL (R.Wc_pos j)).le
  hρ := le_rfl
  hq := (R.q_le j).trans (ENNReal.ofReal_le_one.2 (by norm_num))

/-- The start of level `j + 1` is within `(1 + 2^{1/2}) D_{j+1}` of `v` from an output of level `j` within `ρ_j`. -/
lemma SRange.next (j : ℕ) : sRhoJ k C a D G j + sD0 k D G ≤ (1 + √2) * sDj k D G (j + 1) := by
  have h0 := R.D0_pos (k := k)
  have hR := R.R1 (k := k) (C := C) (a := a)
  have hR0 := R.R1_pos (k := k) (C := C) (a := a)
  have h80 : √(200 * (2 / 5 : ℝ)) ≤ 9 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs2 : 1.41 ≤ √(2 : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h3 : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
  set X := (3 : ℝ) ^ j * sD0 k D G with hX
  have hXD : sD0 k D G ≤ X := by rw [hX]; nlinarith
  have hs : 1.41 * (3 * X) ≤ √2 * (3 * X) := mul_le_mul_of_nonneg_right hs2 (by positivity)
  have h9 : √(200 * (2 / 5 : ℝ)) * sR1 k C a D G ≤ 9 * sR1 k C a D G := mul_le_mul_of_nonneg_right h80 hR0.le
  unfold sRhoJ sDj
  rw [pow_succ, show (3 : ℝ) ^ j * 3 * sD0 k D G = 3 * X by rw [hX]; ring, ← hX]
  nlinarith

/-- The failures of the twelve levels sum to at most `1/4`. -/
lemma SRange.fail (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ} (hReg : RegThreeHalvesN Cr sr) :
    ∑ j ∈ Finset.range 12, sLevFail k C a G (sQ hSt hReg k C a D G δL j) j (sPst k C a D G j)
      (sDi k C a D G j) (2 / 5) ≤ 1 / 4 := by
  have hε := R.Ec_pos
  have hε1 := R.Ec_le
  have hlev : ∀ j, sLevFail k C a G (sQ hSt hReg k C a D G δL j) j (sPst k C a D G j) (sDi k C a D G j) (2 / 5) ≤
      ENNReal.ofReal ((0.9 : ℝ) ^ 50 + 150 * (1 / 14400)) := by
    intro j
    have hdc : sDc (sQ hSt hReg k C a D G δL j) = ENNReal.ofReal (sEc D G δL) := dc_eq _ hε
    have hq := R.q_le (k := k) (C := C) (a := a) j
    unfold sLevFail
    rw [hdc, show ((sQ hSt hReg k C a D G δL j).M : ℝ≥0∞) = 50 from rfl]
    have e1 : (2 : ℝ≥0∞) * 50 * ENNReal.ofReal (sEc D G δL) + 50 * ENNReal.ofReal (sEc D G δL) =
        ENNReal.ofReal (150 * sEc D G δL) := by
      rw [ENNReal.ofReal_mul (by norm_num), ← add_mul]
      congr 1
      rw [ENNReal.ofReal_ofNat]
      norm_num
    rw [add_assoc, e1, ENNReal.ofReal_add (by norm_num) (by norm_num)]
    gcongr
    · calc _ ≤ (ENNReal.ofReal 0.9) ^ 50 := pow_le_pow_left₀ bot_le hq 50
        _ = ENNReal.ofReal ((0.9 : ℝ) ^ 50) := (ENNReal.ofReal_pow (by norm_num) 50).symm
  calc _ ≤ ∑ _j ∈ Finset.range 12, ENNReal.ofReal ((0.9 : ℝ) ^ 50 + 150 * (1 / 14400)) :=
        Finset.sum_le_sum fun j _ => hlev j
    _ = ENNReal.ofReal (12 * ((0.9 : ℝ) ^ 50 + 150 * (1 / 14400))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal (by norm_num)
    _ = 1 / 4 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

/-- **Case S at the chosen numbers is a threshold oracle** of the top octave under the class N3. -/
theorem sCase_threshold (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ} (hReg : RegThreeHalvesN Cr sr) (hk : k.Valid)
    (hSm : LemmaSmoothPhi) {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} (hf : f ∈ LossB D)
    (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1) (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x)
    (H : FaLeaderHyp k C a G f xo θ) (P : OctParams) (hPG : P.G = G) (hPD : P.D = topD1 k D G) :
    ThresholdOracleN P 2 δL (topLoss f θ) (topComp xo θ) (topKout k G f θ) (topDir θ)
      ((sTopM k C a G (sTopS hSt hReg k C a D G δL) (fun j => sP_tau0_pos R.HN R.G0 j)).comap (Prod.mk θ)
        measurable_prodMk_left) := by
  have hw : 0 < topKappa2 D * G := mul_pos (lt_of_lt_of_le one_pos R.one_le_kappa2) R.G0
  have hδ := R.div_Y_sq δL R.δ0
  exact sTop_threshold hf hxo hmin H R.G0 R.D1 R.HN hk hSm (sTopS hSt hReg k C a D G δL) _ (a' := 2 / 5)
    (by norm_num) (by norm_num) (fun j hj => R.sQ_ok hSt hReg hj) (fun j _ => R.next j) (R.fail hSt hReg)
    (gW_pos hw) (mReps_pos (one_le_rReps _) hδ.1 (hδ.2.trans R.δ1.le)) (gW_hL hw).le
    (reps_ok hδ.1 hδ.2 _) P hPG hPD

end Range

end BcoDim.Oct30.Count
