/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Params.Link1Six
public import BcoDim.Field.Link1.Link1N
public import BcoDim.Field.Width.AWGood

@[expose] public section

/-!
# Link 1 for random losses at the anchor's constants, with the power `6` of the width

* `propAnchorWidthF6_of_p1F`: Proposition C.1 of the paper under a field noise with the power `6` written out; the
  proof is that of `propAnchorWidthN6_of_p1N` (BcoDim/PMain/Params/Link1Six.lean) on `Blk.awGoodF`.
* `link1NF_kStar6`: `∃ C, 0 ≤ C ∧ Link1NF kStar C 6`, from `Link1.link1F_of` on the settings of the paths.
* `link1NF_mono`: `Link1NF k C a` is monotone in `C`.
-/

open MeasureTheory Real Finset Metric
open scoped RealInnerProductSpace NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.PMain

open BcoDim.Anchor BcoDim.Width

/-- **Proposition C.1 of the paper** under a field noise, with the power `a = 6` of the logarithm. -/
def PropAnchorWidthF6 : Prop :=
  RadialExtFacts →
  ∀ k : LGConst, k.Valid → (∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK) → k.HorizonOK →
  ∃ C : ℝ,
  ∀ d : ℕ, 1 ≤ d → ∀ f : Euc d → ℝ, f ∈ LossB d →
  ∀ xo ∈ Metric.closedBall (0 : Euc d) 1, (∀ x ∈ Metric.closedBall (0 : Euc d) 1, f xo ≤ f x) →
  ∀ h : ℝ, 0 < h → h ≤ 1 →
    let n₁ := anchorHorizon k d h
    let p := anchorPar k d n₁
    ∀ (Ω : Type) [MeasurableSpace Ω] (G : LGSettingF d Ω),
      G.P {ω | ¬ ∀ T ≤ n₁, ∀ l0 : ℝ, f xo ≤ l0 →
          gaussianWidth (cutFrame p (ext f) l0 (p.run (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) T)) (gam d)
            ≤ C * log (2 * d / h) ^ 6 * ((l0 - f xo) / h + 1) * d} ≤ ENNReal.ofReal (C / n₁)

/-- **Proposition C.1 of the paper** from `P1F`, with the power `6`: the proof of `propAnchorWidthN6_of_p1N`. -/
theorem propAnchorWidthF6_of_p1F (hP1 : P1F) : PropAnchorWidthF6 := by
  intro hR k hk hsz hH
  obtain ⟨KN, hKN, hcut⟩ := exists_cutoff hk hsz hH hP1.2.1
  set KW : ℝ := k.ceta * k.clam * √(2 * k.Chor) / 8 with hKW
  set Kc : ℝ := 2 + k.ceta * k.clam with hKc
  have hce : 0 < k.ceta := hk.pos.1
  have hcl : 0 < k.clam := hk.pos.2.1
  have hCF : 1 ≤ k.CF := hk.pos.2.2
  have hKX : 0 ≤ awKX k := by unfold awKX; positivity
  have hKL : 0 ≤ awKL k := by
    unfold awKL
    have hm : (6 : ℝ) ≤ k.m := by exact_mod_cast hk.R3
    have : 0 ≤ log (max 1 (2 * k.Chor)) := Real.log_nonneg (le_max_left _ _)
    positivity
  have hKW0 : 0 ≤ KW := by rw [hKW]; positivity
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  set C₀ := awC KN (awKX k) (awKL k) KW Kc with hC₀
  have hC₀13 : 13 ≤ C₀ := awC_ge KN (awKX k) (awKL k) KW Kc hKX hKL hKW0 hKc0
  refine ⟨2 * C₀, fun d hd f hf xo hxo hmin h hh hh1 => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨h2, -, hL⟩ := hH (m + 1) hd h hh hh1
  have hb : Blk k (m + 1) (anchorHorizon k (m + 1) h) := blk_of_p1Step hP1.2.1 hk hd h2 (hsz _ _ hd h2)
  obtain ⟨N, hN1, hNle, hcutN⟩ := hcut (m + 1) hd h hh hh1
  dsimp only
  intro Ω _ G
  set n₁ := anchorHorizon k (m + 1) h with hn₁
  set p := anchorPar k (m + 1) n₁ with hp
  set ℓ := log (2 * ((m + 1 : ℕ) : ℝ) / h) with hℓ
  have hφc := anchorLoss_convex hR hf
  have hφl := anchorLoss_lip hR hf
  have hxs : ∀ x, anchorLoss f xo ≤ anchorLoss f x := anchorLoss_min hxo hmin
  have hxsn : ‖xo‖ ≤ √((m + 1 : ℕ) : ℝ) :=
    (mem_closedBall_zero_iff.1 hxo).trans (Real.one_le_sqrt.2 hb.one_le_d_real)
  have hGood := hb.awGoodF hP1 hL hφc hφl (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num : (2 / 5 : ℝ) ≤ 1) hxs hxsn G
  have hdn : ((m + 1 : ℕ) : ℝ) ≤ n₁ := by
    have h4 := hb.four_le_LP
    have hd1 := hb.one_le_d_real
    nlinarith
  have hℓ2 : log 2 ≤ ℓ := log_two_le_log_horizon hd hh hh1
  have hℓ0 : 0 ≤ ℓ := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans hℓ2
  have hlg := hb.logSig_le
  have hdet : ∀ ω, (ModGood p (anchorLoss f) (2 / 5) xo (G.wseq ω) (G.zseq ω) ∧
      Sandwich p (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) ∧
      ∀ T ≤ n₁, ∀ y : Euc (m + 1),
        ‖(p.run (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) T).S
            (y - (p.run (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) T).mu)‖ ≤ p.D1 →
        CentreIneq p (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) T y) →
      ∀ T ≤ n₁, ∀ l0 : ℝ, f xo ≤ l0 →
        gaussianWidth (cutFrame p (ext f) l0 (p.run (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) T)) (gam (m + 1))
          ≤ 2 * C₀ * ℓ ^ 6 * ((l0 - f xo) / h + 1) * ((m + 1 : ℕ) : ℝ) := by
    rintro ω ⟨hMG, hS, hC⟩ T hT l0 hl0
    have hδ0 : 0 ≤ l0 - f xo := by linarith
    have hch := hb.width_chain hR hf hxo hmin hMG hS hC hT hl0 hN1
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hAr : awBound p N (l0 - f xo) ≤ C₀ * ℓ ^ 6 * ((l0 - f xo) / h + 1) * ((m + 1 : ℕ) : ℝ) := by
      unfold awBound awBracket
      exact awArith (KN := KN) hKX hKL hKW0 hKc0 hb.one_le_d_real hℓ2 hh hh1 hδ0 hN0 hNle hb.rhoS_le
        (hb.lam_xiCS_le hdn) (LP_horizon_le hH hd hh hh1) (wRead_mul_horizon_le hH hb hh hh1) hcutN
        hb.cLD_le hlg.1 hlg.2
    have hX : 0 ≤ C₀ * ℓ ^ 6 * ((l0 - f xo) / h + 1) * ((m + 1 : ℕ) : ℝ) := by
      have : 0 ≤ (l0 - f xo) / h := div_nonneg hδ0 hh.le
      have : (0 : ℝ) ≤ C₀ := by linarith
      positivity
    set W := gaussianWidth (cutFrame p (ext f) l0 (p.run (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) T))
      (gam (m + 1)) with hWdef
    have hε := hb.size.K4
    have hε0 := hb.epsS_nonneg
    by_cases hW : W ≤ 0
    · linarith
    · have hW' : 0 < W := not_le.1 hW
      have h1 : p.epsS * W ≤ 1 / 10 * W := mul_le_mul_of_nonneg_right hε hW'.le
      have h2 : (1 - p.epsS) * W ≤ C₀ * ℓ ^ 6 * ((l0 - f xo) / h + 1) * ((m + 1 : ℕ) : ℝ) := hch.trans hAr
      nlinarith
  refine (measure_mono fun ω hω => ?_).trans (hGood.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [Set.mem_ofPred_eq] at hω ⊢
    exact fun hg => hω (hdet ω hg)
  · have hn : (0 : ℝ) < n₁ := hb.n_pos
    gcongr
    linarith

/-- **Link 1 for random losses at the anchor's constants `kStar`**, with a nonnegative constant and the power `6`. -/
theorem link1NF_kStar6 : ∃ C : ℝ, 0 ≤ C ∧ Link1NF kStar C 6 := by
  obtain ⟨CW, hWd⟩ :=
    propAnchorWidthF6_of_p1F p1F radialExtFacts kStar kStar_valid Main.kStar_sizeOK kStar_horizonOK
  refine ⟨|CW| + 12 + 30000, by positivity, ?_⟩
  exact Link1.link1F_of kStar kStar_valid Main.kStar_sizeOK kStar_horizonOK
    fun D hD R xo hxo hmin h hh0 hh1 =>
      hWd D hD R.mean R.mean_mem xo hxo hmin h hh0 hh1 _ (Link1.randSetting _ R)

end BcoDim.PMain

namespace BcoDim

open Anchor

/-- Link 1 for random losses is monotone in its constant `C`: every bound it states grows with `C`. -/
theorem link1NF_mono {k : LGConst} {C C' : ℝ} {a : ℕ} (hCC : C ≤ C') (hL : Link1NF k C a) : Link1NF k C' a := by
  intro D hD h h0 h1 δ hδ0 hδ1
  obtain ⟨M, hOK, hB, hM⟩ := hL D hD h h0 h1 δ hδ0 hδ1
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog : 0 ≤ log (2 * D / h) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hl2 : 0 ≤ log (2 / δ) ^ 2 := sq_nonneg _
  refine ⟨M, hOK, hB.trans (by gcongr), fun R xo hxo hmin => ?_⟩
  obtain ⟨hcost, hgood⟩ := hM R xo hxo hmin
  refine ⟨fun v => (hcost v).trans (ENNReal.ofReal_le_ofReal ?_), fun v hv hρ => ?_⟩
  · have hy : (0 : ℝ) ≤ h ^ 2 * anchorHorizon k D h := by positivity
    have hz : (0 : ℝ) ≤ h * anchorHorizon k D h / 2 + 12 :=
      add_nonneg (div_nonneg (mul_nonneg h0.le (Nat.cast_nonneg _)) (by norm_num)) (by norm_num)
    have hq : C * log (2 / δ) ^ 2 / (h ^ 2 * anchorHorizon k D h) ≤
        C' * log (2 / δ) ^ 2 / (h ^ 2 * anchorHorizon k D h) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hl2) hy
    exact mul_le_mul_of_nonneg_right (by linarith) hz
  · refine (measure_mono ?_).trans ((hgood v hv hρ).trans (ENNReal.ofReal_le_ofReal (by gcongr)))
    intro fr hfr hC
    obtain ⟨g1, g2, g3, g4⟩ := hC
    refine hfr ⟨g1, g2, g3, fun l0 hl0 => (g4 l0 hl0).trans ?_⟩
    have hY : 0 ≤ (l0 - R.mean xo) / h + 1 := by
      have : 0 ≤ (l0 - R.mean xo) / h := div_nonneg (by linarith) h0.le
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC (pow_nonneg hlog _)) hY) (by linarith)

end BcoDim
