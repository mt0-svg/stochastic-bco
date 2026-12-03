/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSTotal
public import BcoDim.Oct30.Count.FaLeaderNC

@[expose] public section

/-!
# Lemma 7.7 of the paper under the noise class of Lemma 2.1

Case S and the assembly.

* `faLeader_caseS3`: Case S (`κ₂ G < D^{-7/16}`), from the range `SRange` on (`sRange_of`): the machine `sTopM` at the
  numbers of `sTopS` is a threshold oracle on the directions of `topDir θ` (`sCase_threshold`), it plays at most
  `c_b D⁵ log^c(2D/(δ_L G))/G²` (`SRange.plays_le`, `u²³ = D^{23/8} ≤ D⁵`, `κ₂ ≥ 1`) and its bill under every noise
  of the class is at most `c_o D^{23/8} log^c(2D/(δ_L G))/(κ₂ G)` (`sTop_ecostN`, `SRange.price_le`), with
  `c = 2a + 2s + 10`, `s` the exponent of the regret bound;
* `faLeaderN3`: **Lemma 7.7 of the paper under the noise class** (`FaLeaderN3`), Case N (`faLeader_caseN3`) or
  Case S by the sign of `D^{-7/16} - κ₂ G`, the constants the larger of the two (`fa_mono`), `c₁ = sC1 a`.

The inputs are the stage lemma under the noise class (`LemmaStageN`), the regret bound under the same class
(`RegThreeHalvesN`) and the smoothing of `φ` (`LemmaSmoothPhi`).
-/

open MeasureTheory Real
open scoped ENNReal

namespace BcoDim.Oct30.Count

open Anchor

/-- The constants of a bound may be raised: `A Y L^c/Z ≤ A' Y L^{c'}/Z` for `A ≤ A'`, `0 ≤ A'`, `1 ≤ L`, `c ≤ c'`. -/
lemma fa_mono {A A' Y Z L : ℝ} {c c' : ℕ} (hA : A ≤ A') (hA' : 0 ≤ A') (hY : 0 ≤ Y) (hZ : 0 < Z) (hL : 1 ≤ L)
    (hc : c ≤ c') : A * Y * L ^ c / Z ≤ A' * Y * L ^ c' / Z := by
  refine div_le_div_of_nonneg_right ?_ hZ.le
  have h1 : L ^ c ≤ L ^ c' := pow_le_pow_right₀ hL hc
  have h0 : 0 ≤ L ^ c := pow_nonneg (by linarith) c
  calc A * Y * L ^ c ≤ A' * Y * L ^ c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hY) h0
    _ ≤ A' * Y * L ^ c' := mul_le_mul_of_nonneg_left h1 (mul_nonneg hA' hY)

/-- **Lemma 7.7 of the paper, Case S, under every noise of the class of Lemma 2.1** (`κ₂ G < D^{-7/16}`): the
conclusions of `FaLeaderN3` on the directions of `topDir θ`, with `c = 2a + 2s + 10`. -/
theorem faLeader_caseS3 {k : LGConst} (hk : k.Valid) (C : ℝ) (a : ℕ) (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ}
    (hReg : RegThreeHalvesN Cr sr) (hSm : LemmaSmoothPhi) :
    ∃ (Co Cb : ℝ) (c D0 : ℕ), ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, 0 < G →
    topKappa2 D * G < (D : ℝ) ^ (-(7 / 16 : ℝ)) → Real.exp (-(D : ℝ) ^ sC1 a) ≤ G →
    ∀ δL : ℝ, 0 < δL → δL < 1 →
    ∃ O : Machine (Euc D) (TopParam D × Euc D) (Bool × Euc D),
      (O.bound : ℝ) ≤ Cb * (D : ℝ) ^ 5 * log (2 * D / (δL * G)) ^ c / G ^ 2 ∧
      ∀ P : OctParams, P.n = D → P.G = G → P.D = topD1 k D G →
      ∀ f ∈ LossB D, ∀ xo ∈ Metric.closedBall (0 : Euc D) 1,
        (∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) →
      ∀ θ : TopParam D, FaLeaderHyp k C a G f xo θ →
        ThresholdOracleN P 2 δL (topLoss f θ) (topComp xo θ) (topKout k G f θ) (topDir θ)
            (O.comap (Prod.mk θ) measurable_prodMk_left) ∧
          ∀ N ∈ noiseN3, ∀ g : Euc D, O.ecostN N (topLoss f θ) (octBill (topLoss f θ) (f xo)) (θ, g) ≤
            ENNReal.ofReal (Co * (D : ℝ) ^ (23 / 8 : ℝ) * log (2 * D / (δL * G)) ^ c / (topKappa2 D * G)) := by
  obtain ⟨D0, hD0⟩ := sRange_of k hk C a
  refine ⟨cbPrice k C a Cr sr, cbPlays k C a Cr sr, 2 * a + 2 * sr + 9 + 1, D0, ?_⟩
  intro D hD G hG hS hGe δL hδ0 hδ1
  have R := hD0 D hD G hG hS hGe δL hδ0 hδ1
  have hτ : ∀ j, 0 < (sP k C a D G j).τ0 := fun j => sP_tau0_pos R.HN R.G0 j
  have hu23 : sU8 D ^ 23 = (D : ℝ) ^ (23 / 8 : ℝ) := by rw [R.u_pow]; norm_num
  refine ⟨sTopM k C a G (sTopS hSt hReg k C a D G δL) hτ, ?_, ?_⟩
  · refine (R.plays_le hk hSt hReg hτ).trans ?_
    have hD1 := R.D_one
    have hk2 := R.one_le_kappa2
    have hΛ := R.Λ_nonneg
    have hcb := cbPlays_nonneg hk C a Cr sr
    have h5 : sU8 D ^ 23 ≤ (D : ℝ) ^ 5 := by
      rw [hu23, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have hG2 : G ^ 2 ≤ (topKappa2 D * G) ^ 2 := by
      have h1 : G ≤ topKappa2 D * G := le_mul_of_one_le_left R.G0.le hk2
      exact pow_le_pow_left₀ R.G0.le h1 2
    have hL0 : 0 ≤ log (sY D G δL) ^ (2 * a + 2 * sr + 9 + 1) := pow_nonneg hΛ _
    have hnum : cbPlays k C a Cr sr * sU8 D ^ 23 * log (sY D G δL) ^ (2 * a + 2 * sr + 9 + 1) ≤
        cbPlays k C a Cr sr * (D : ℝ) ^ 5 * log (sY D G δL) ^ (2 * a + 2 * sr + 9 + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hcb) hL0
    have hnum0 : 0 ≤ cbPlays k C a Cr sr * (D : ℝ) ^ 5 * log (sY D G δL) ^ (2 * a + 2 * sr + 9 + 1) := by
      have : (0 : ℝ) ≤ (D : ℝ) ^ 5 := by positivity
      positivity
    unfold sMon
    calc cbPlays k C a Cr sr * sU8 D ^ 23 * log (sY D G δL) ^ (2 * a + 2 * sr + 9 + 1) / (topKappa2 D * G) ^ 2
        ≤ cbPlays k C a Cr sr * (D : ℝ) ^ 5 * log (sY D G δL) ^ (2 * a + 2 * sr + 9 + 1) / (topKappa2 D * G) ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ ≤ cbPlays k C a Cr sr * (D : ℝ) ^ 5 * log (sY D G δL) ^ (2 * a + 2 * sr + 9 + 1) / G ^ 2 :=
          div_le_div_of_nonneg_left hnum0 (pow_pos R.G0 2) hG2
  · intro P hPn hPG hPD f hf xo hxo hmin θ H
    refine ⟨sCase_threshold R hSt hReg hk hSm hf hxo hmin H P hPG hPD, ?_⟩
    intro N hN g
    have hc0 : 0 ≤ θ.2.1 - f xo := by
      have := fxo_add_le_lam hf hxo hmin H
      have := topH1_nonneg (D := D) R.G0
      linarith
    have hc1 := lam_sub_fxo_le H
    have hw : 0 < topKappa2 D * G := R.w_pos
    have hδ := R.div_Y_sq δL R.δ0
    refine (sTop_ecostN hf hxo hmin H R.G0 R.D1 R.HN hk hSm (sTopS hSt hReg k C a D G δL) hτ
      (fun j hj => R.sQ_ok hSt hReg hj) (gW_pos hw) (mReps_pos (one_le_rReps _) hδ.1 (hδ.2.trans R.δ1.le)) g
      hN).trans ?_
    refine (R.price_le hk hSt hReg hc0 hc1 hτ).trans (le_of_eq ?_)
    congr 1
    unfold sMon sY
    rw [hu23, pow_one]

/-- **Lemma 7.7 of the paper under the noise class**, from the stage lemma, the regret bound under the class
and the smoothing of `φ`. -/
theorem faLeaderN3 {k : LGConst} (hk : k.Valid) (C : ℝ) (a : ℕ) (hSt : LemmaStageN) {Cr : ℝ} {sr : ℕ}
    (hReg : RegThreeHalvesN Cr sr) (hSm : LemmaSmoothPhi) : FaLeaderN3 k C a := by
  obtain ⟨CoN, CbN, cN, D0N, hN⟩ := faLeader_caseN3 hk C a
  obtain ⟨CoS, CbS, cS, D0S, hS⟩ := faLeader_caseS3 hk C a hSt hReg hSm
  refine ⟨max (max CoN CoS) 0, max (max CbN CbS) 0, max cN cS, max (max D0N D0S) 2, sC1 a, sC1_pos a, ?_⟩
  intro D hD G hG hGt hGe δL hδ0 hδ1
  have hD2 : 2 ≤ D := le_trans (le_max_right _ _) hD
  have hDN : D0N ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hDS : D0S ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hD1 : (2 : ℝ) ≤ D := by exact_mod_cast hD2
  have hG1 : G ≤ 1 := hGt.le.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have hδG : δL * G < 1 := by nlinarith
  have hY : 0 < 2 * (D : ℝ) / (δL * G) := by positivity
  have hΛ : 1 ≤ log (2 * D / (δL * G)) := by
    rw [Real.le_log_iff_exp_le hY]
    have h4 : 4 ≤ 2 * (D : ℝ) / (δL * G) := by
      rw [le_div_iff₀ (mul_pos hδ0 hG)]
      nlinarith
    have := Real.exp_one_lt_d9
    linarith
  have hk2 : 0 < topKappa2 D := by unfold topKappa2; exact Real.rpow_pos_of_pos (by linarith) _
  have hw : 0 < topKappa2 D * G := mul_pos hk2 hG
  have hD5 : (0 : ℝ) ≤ (D : ℝ) ^ 5 := by positivity
  have hD238 : (0 : ℝ) ≤ (D : ℝ) ^ (23 / 8 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg D) _
  have hCb : 0 ≤ max (max CbN CbS) 0 := le_max_right _ _
  have hCo : 0 ≤ max (max CoN CoS) 0 := le_max_right _ _
  by_cases hcase : (D : ℝ) ^ (-(7 / 16 : ℝ)) ≤ topKappa2 D * G
  · obtain ⟨O, hb, hO⟩ := hN D hDN G hG hGt hcase δL hδ0 hδ1
    refine ⟨O, hb.trans (fa_mono (le_trans (le_max_left _ _) (le_max_left _ _)) hCb hD5 (pow_pos hG 2) hΛ
      (le_max_left _ _)), fun P hn hPG hPD f hf xo hxo hmin θ H => ?_⟩
    obtain ⟨h1, h2⟩ := hO P hn hPG hPD f hf xo hxo hmin θ H (topDir θ)
    exact ⟨h1, fun Nz hNz g => (h2 Nz hNz g).trans (ENNReal.ofReal_le_ofReal
      (fa_mono (le_trans (le_max_left _ _) (le_max_left _ _)) hCo hD238 hw hΛ (le_max_left _ _)))⟩
  · obtain ⟨O, hb, hO⟩ := hS D hDS G hG (lt_of_not_ge hcase) hGe δL hδ0 hδ1
    refine ⟨O, hb.trans (fa_mono (le_trans (le_max_right _ _) (le_max_left _ _)) hCb hD5 (pow_pos hG 2) hΛ
      (le_max_right _ _)), fun P hn hPG hPD f hf xo hxo hmin θ H => ?_⟩
    obtain ⟨h1, h2⟩ := hO P hn hPG hPD f hf xo hxo hmin θ H
    exact ⟨h1, fun Nz hNz g => (h2 Nz hNz g).trans (ENNReal.ofReal_le_ofReal
      (fa_mono (le_trans (le_max_right _ _) (le_max_left _ _)) hCo hD238 hw hΛ (le_max_right _ _)))⟩

end BcoDim.Oct30.Count
