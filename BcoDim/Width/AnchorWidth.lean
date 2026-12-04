/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.AWChain
public import BcoDim.Width.AWGood
public import BcoDim.Width.AWSizeXi
public import BcoDim.Width.AWSizeHor
public import BcoDim.Width.AWArith

@[expose] public section

/-!
# Proposition C.1 of the paper

`propAnchorWidthN_of_p1N : P1N → PropAnchorWidthN`: off the event of `Blk.awGood` (probability at most `13/n₁`), the
width chain (`Blk.width_chain`) holds at every `T ≤ n₁` and every level `ℓ₀ ≥ f(x_o)`; with the cut-off of
`exists_cutoff` and the sizes at the horizon (`LP_horizon_le`, `wRead_mul_horizon_le`, `Blk.lam_xiCS_le`,
`Blk.logSig_le`, `Blk.rhoS_le`, `Blk.cLD_le`) the arithmetic of `awArith` gives the bound
`C log⁶(2d/h) ((ℓ₀ - f(x_o))/h + 1) d` with `C = 2 awC(K_N, K_X, K_L, K_W, K_c)` (`a = 6`), and `C ≥ 13` covers the
probability. `propAnchorWidthN` applies it to `p1N`.
-/

open MeasureTheory Real Finset Metric
open scoped RealInnerProductSpace NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

open BcoDim.Anchor

variable {d : ℕ}

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- `c ≤ 2 + c_η c_λ`: `ε_S ≤ 1/10`, `W = η λ/8 ≤ c_η c_λ/8`, `(2/π)^{1/2} ≤ 1`, `2^{1/2} σ₁ ≤ 2`. -/
theorem cLD_le : cLD (anchorPar k d n) ≤ 2 + k.ceta * k.clam := by
  have hε := hb.size.K4
  have heta := hb.eta_le_ceta
  have heta0 := hb.eta_pos.le
  have hlam0 := hb.lam_pos.le
  have hlam : (anchorPar k d n).lam ≤ k.clam := by
    have h1 := hb.lam_mul_d_le
    have h2 := hb.one_le_d_real
    nlinarith
  have hce := hb.ceta_pos.le
  have hcl := hb.clam_pos.le
  have hW : (anchorPar k d n).wRead ≤ k.ceta * k.clam / 8 := by
    rw [Blk.wRead_eq, Blk.kap_eq]
    have := mul_le_mul heta hlam hlam0 hce
    nlinarith
  have hW0 := hb.wRead_pos.le
  have hpi : √(2 / π) ≤ 1 := by
    rw [Real.sqrt_le_one]
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hsig : √2 * (anchorPar k d n).sig1 ≤ 2 := by
    have h1 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have h2 : (anchorPar k d n).sig1 ≤ 1 := by
      have h := hb.sig1_sq
      have h0 := hb.sig1_pos.le
      have h3 : (anchorPar k d n).sig1 ^ 2 ≤ 1 := by rw [h]; exact div_le_one_of_le₀ hb.one_le_d_real (by positivity)
      nlinarith
    nlinarith [Real.sqrt_nonneg 2, hb.sig1_pos.le]
  have h3 : (anchorPar k d n).wRead * √(2 / π) * (√2 * (anchorPar k d n).sig1) ≤ k.ceta * k.clam / 8 * 1 * 2 := by
    have h4 : (0 : ℝ) ≤ √2 * (anchorPar k d n).sig1 := by have := hb.sig1_pos.le; positivity
    exact mul_le_mul (mul_le_mul hW hpi (Real.sqrt_nonneg _) (by positivity)) hsig h4 (by positivity)
  unfold cLD
  have : 0 ≤ k.ceta * k.clam := mul_nonneg hce hcl
  linarith

end Blk

/-- `log 2 ≤ log(2d/h)` for `d ≥ 1`, `0 < h ≤ 1`. -/
theorem log_two_le_log_horizon {d : ℕ} (hd : 1 ≤ d) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    log 2 ≤ log (2 * d / h) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine Real.log_le_log (by norm_num) ?_
  rw [le_div_iff₀ hh0]
  nlinarith

/-- **Proposition C.1 of the paper** from `P1N`, under the noise class N3. -/
theorem propAnchorWidthN_of_p1N (hP1 : P1N) : PropAnchorWidthN := by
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
  refine ⟨2 * C₀, 6, fun d hd f hf xo hxo hmin h hh hh1 => ?_⟩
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
  have hGood := hb.awGood hP1 hL hφc hφl (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num : (2 / 5 : ℝ) ≤ 1) hxs hxsn G
  have hdn : ((m + 1 : ℕ) : ℝ) ≤ n₁ := by
    have h4 := hb.four_le_LP
    have hd1 := hb.one_le_d_real
    nlinarith
  have hℓ2 : log 2 ≤ ℓ := log_two_le_log_horizon hd hh hh1
  have hℓ0 : 0 ≤ ℓ := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans hℓ2
  have hlg := hb.logSig_le
  -- the deterministic bound on the good event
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
  -- the probability
  refine (measure_mono fun ω hω => ?_).trans (hGood.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [Set.mem_ofPred_eq] at hω ⊢
    exact fun hg => hω (hdet ω hg)
  · have hn : (0 : ℝ) < n₁ := hb.n_pos
    gcongr
    linarith

/-- **Proposition C.1 of the paper** under the noise class N3. -/
theorem propAnchorWidthN : PropAnchorWidthN := propAnchorWidthN_of_p1N p1N

end BcoDim.Width
