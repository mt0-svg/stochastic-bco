/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.StabNet
public import BcoDim.Field.Width.Sandwich

@[expose] public section

/-!
# Theorem 3.3 of the paper, stability, under a field noise: the net step

`Blk.rho_zero_le_bern` and `Blk.measure_badNet_le` of `BcoDim/Anchor/Learner/StabNet.lean` for a sequence of noise
laws and a setting under a field noise: the Bernstein bounds of the width block's families (`incPairF`, `incAbsF`)
are taken through `LGSettingF.bernstein_unionF`, the path lemma with the noise laws of the rounds at the sample point.
The gate and the deterministic net lemmas are those of the N3 file.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ}

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- **Step 4 at a net point, the long horizon**: under the gate up to `T - 1` and the two Bernstein bounds of
the width block's families at `x`, `|x|²_{P_0} ≤ e^{1/4} |x|²_{P_T}`. -/
theorem rho_zero_le_bernF (hCF : CloudFacts) (hBB : BiasBF) {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ)
    (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (w : ℕ → Euc d) (z : ℕ → ℝ) (Ls : ℕ → NoiseLaw (Euc d)) {T : ℕ}
    (hT : T ≤ n)
    (hgate : ∀ r, 1 ≤ r → r < T → (anchorPar k d n).StabAB ((anchorPar k d n).run φ σ w z r) ∧
      (anchorPar k d n).StabC φ ((anchorPar k d n).run φ σ w z r))
    {x : Euc d} (hx : x ≠ 0)
    (h1 : ∑ r ∈ range n,
      ((if 0 ≤ r ∧ r < T then (-1 : ℝ) else 0) * yR (anchorPar k d n) φ σ w z x r -
        (if 0 ≤ r ∧ r < T then (-1 : ℝ) else 0) * eRF (anchorPar k d n) φ σ w z Ls x r) < (anchorPar k d n).epsB)
    (h2 : ∑ r ∈ range n, (|yR (anchorPar k d n) φ σ w z x r| - aRF (anchorPar k d n) φ σ w z Ls x r) <
      (anchorPar k d n).epsB) :
    rhoR (anchorPar k d n) φ σ w z x 0 ≤ exp (1 / 4) * rhoR (anchorPar k d n) φ σ w z x T := by
  set p := anchorPar k d n
  have ha : 0 ≤ kap p * p.lam / (d * n) := by
    have := hb.kap_pos
    have := hb.lam_pos
    have := hb.d_pos
    have := hb.n_pos
    positivity
  have he : ∀ r ∈ Ico 0 T, -(kap p * p.lam / (d * n)) ≤ eRF p φ σ w z Ls x r := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · rw [Width.Blk.eR_zeroF]
      linarith
    · obtain ⟨hAB, hC⟩ := hgate r hr1 (mem_Ico.1 hr).2
      exact hb.integral_yInc_geF hCF hBB hφc hφL hσ0 hσ1 (Ls r) hr1 (hb.run_SA φ σ w z r) hAB hC x
        (hb.S_ne_zero φ σ w z r hx)
  have h1' : -p.epsB ≤ ∑ r ∈ Ico 0 T, (yR p φ σ w z x r - eRF p φ σ w z Ls x r) := by
    have heq : ∑ r ∈ range n, ((if 0 ≤ r ∧ r < T then (-1 : ℝ) else 0) * yR p φ σ w z x r -
        (if 0 ≤ r ∧ r < T then (-1 : ℝ) else 0) * eRF p φ σ w z Ls x r) =
        -∑ r ∈ Ico 0 T, (yR p φ σ w z x r - eRF p φ σ w z Ls x r) := by
      rw [← sum_range_ind_neg_mul hT]
      refine sum_congr rfl fun r _ => ?_
      ring
    rw [heq] at h1
    linarith
  have h2' : ∑ r ∈ range n, |yR p φ σ w z x r| ≤ 0.97 * n * (kap p * p.lam * p.Dmax) + p.epsB := by
    have hA : ∑ r ∈ range n, aRF p φ σ w z Ls x r ≤ ∑ _r ∈ range n, 0.97 * (kap p * p.lam * p.Dmax) :=
      sum_le_sum fun r _ => hb.aR_leF φ σ w z Ls r hx
    rw [sum_const, card_range, nsmul_eq_mul] at hA
    rw [sum_sub_distrib] at h2
    linarith
  have h := le_exp_mul_of_rec (rhoR p φ σ w z x) (yR p φ σ w z x) (Width.Blk.rhoR_nonneg φ σ w z x)
    (hb.rhoR_succ φ σ w z x) (hb.abs_yR_le φ σ w z x) hb.ybar_le_quarter
    (eRF p φ σ w z Ls x) ha (Nat.zero_le T) hT he
    h1' h2'
  rw [← hb.epsTwo_eq] at h
  refine h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (Width.Blk.rhoR_nonneg φ σ w z x T))
  have := hb.size.K3
  linarith

/-- **Step 4, the event**: the probability that for some `T < n` the gate holds at `T`, `tr P_{T+1} ≤ Σ_max⁻¹`, and
`Σ_{T+1} ⪯ 2 Σ₁` fails, is at most `1/n`. -/
theorem measure_badNet_leF (hCF : CloudFacts) (hBB : BiasBF) (hRM : RunMeasF) {φ : Euc d → ℝ}
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) :
    G.P {ω | ∃ T < n, gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T ∧
      precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S ≤ (anchorPar k d n).SigInvMax ∧
      ¬ ∀ x : Euc d, ‖ContinuousLinearMap.adjoint ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).A x‖ ^ 2 ≤
        2 * (anchorPar k d n).sig1 ^ 2 * ‖x‖ ^ 2} ≤ ENNReal.ofReal (1 / n) := by
  classical
  set p := anchorPar k d n
  have := G.isProb
  have hφ : Continuous φ := hφL.continuous
  have hd := hb.one_le_d_real
  have hdpos := hb.d_pos
  -- the adjoint bound from the lower bound on the precision
  have hadj : ∀ (w : ℕ → Euc d) (z : ℕ → ℝ) (T : ℕ),
      (∀ y : Euc d, (d : ℝ) * ‖y‖ ^ 2 ≤ 2 * ‖(p.run φ σ w z T).S y‖ ^ 2) →
      ∀ x : Euc d, ‖ContinuousLinearMap.adjoint (p.run φ σ w z T).A x‖ ^ 2 ≤ 2 * p.sig1 ^ 2 * ‖x‖ ^ 2 := by
    intro w z T h x
    have h1 := norm_adjoint_sq_le_of_lower (hb.run_SA φ σ w z T) hdpos h x
    have hs : 2 * p.sig1 ^ 2 = 2 / d := by rw [hb.sig1_sq]; ring
    rw [hs]
    exact h1
  rcases le_total (n : ℝ) (3 * d * p.LP) with hL | hL
  · -- the short horizon: the event is empty
    have hemp : {ω | ∃ T < n, gateR p φ σ (G.wseq ω) (G.zseq ω) T ∧
        precTrace (p.run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S ≤ p.SigInvMax ∧
        ¬ ∀ x : Euc d, ‖ContinuousLinearMap.adjoint (p.run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).A x‖ ^ 2 ≤
          2 * p.sig1 ^ 2 * ‖x‖ ^ 2} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨T, hT, -, -, hno⟩
      refine hno (hadj _ _ _ fun y => ?_)
      have h := sixteen_le_of_rho hb φ σ (G.wseq ω) (G.zseq ω) y
        (rho_zero_le_short hb hL φ σ (G.wseq ω) (G.zseq ω) (show T + 1 ≤ n by omega) y)
      have h0 : 0 ≤ (d : ℝ) * ‖y‖ ^ 2 := by positivity
      linarith
    rw [hemp, measure_empty]
    exact bot_le
  · -- the long horizon: the net and the Bernstein bounds
    have hcP := hb.cP_pos
    obtain ⟨C, hCball, -, hCnet, hCcard⟩ :=
      BcoDim.Vendor.AdversarialBco.Poly.existsNet d 1 (1 / p.cP) zero_le_one (by positivity)
    have hCnet' : ∀ u : Euc d, ‖u‖ ≤ 1 → ∃ x ∈ C, ‖u - x‖ ≤ 1 / p.cP := fun u hu => by
      obtain ⟨x, hx, hdist⟩ := hCnet u (by rwa [Metric.mem_closedBall, dist_zero_right])
      exact ⟨x, hx, by rwa [dist_eq_norm] at hdist⟩
    obtain ⟨C', hC'⟩ : ∃ C' : Finset (Euc d), C' = C.filter (fun x => x ≠ 0) := ⟨_, rfl⟩
    have hmem : ∀ x ∈ C, x ≠ 0 → x ∈ C' := fun x hx hx0 => by rw [hC']; exact mem_filter.2 ⟨hx, hx0⟩
    have hC'card : (C'.card : ℝ) ≤ (3 * p.cP) ^ d := by
      have h1 : (C'.card : ℝ) ≤ C.card := by rw [hC']; exact_mod_cast card_filter_le _ _
      have h2 : (1 + 2 * 1 / (1 / p.cP)) ≤ 3 * p.cP := by
        rw [mul_one, div_div_eq_mul_div, div_one]
        linarith [hb.two_le_cP]
      exact h1.trans (hCcard.trans (pow_le_pow_left₀ (by positivity) h2 d))
    obtain ⟨α0, hα0⟩ : ∃ α0 : ℝ, α0 = 5 * (kap p * p.lam * p.Dmax) := ⟨_, rfl⟩
    have hα0pos : 0 < α0 := by
      rw [hα0]
      have := hb.kap_pos
      have := hb.lam_pos
      have := hb.Dmax_pos
      positivity
    obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 3 * d * p.LP := ⟨_, rfl⟩
    have hL0 : 0 ≤ L := by rw [hLdef]; have := hb.LP_pos; positivity
    have hLn : L ≤ n := by rw [hLdef]; exact hL
    have hεB : p.epsB = 66 * α0 * √(n * L) := by rw [hα0, hLdef]; exact Width.Blk.epsB_eq
    obtain ⟨I1, hI1⟩ : ∃ I1 : Finset (Euc d × ℕ × ℕ), I1 = C' ×ˢ (range 1 ×ˢ range (n + 1)) := ⟨_, rfl⟩
    have hB1 := G.bernstein_unionF I1
      (measurable_incPairF hRM k n hφ σ G) (fun _ => hα0pos) (by rw [hα0]; exact hb.psi_incPairF φ σ G) n hL0 hLn
    have hB2 := G.bernstein_unionF C'
      (measurable_incAbsF hRM k n hφ σ G) (fun _ => hα0pos) (by rw [hα0]; exact hb.psi_incAbsF φ σ G) n hL0 hLn
    have hsub : {ω | ∃ T < n, gateR p φ σ (G.wseq ω) (G.zseq ω) T ∧
        precTrace (p.run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S ≤ p.SigInvMax ∧
        ¬ ∀ x : Euc d, ‖ContinuousLinearMap.adjoint (p.run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).A x‖ ^ 2 ≤
          2 * p.sig1 ^ 2 * ‖x‖ ^ 2} ⊆
        {ω | ∃ i ∈ I1, 66 * α0 * √(n * L) ≤
          ∑ t ∈ range n, (incPairF p φ σ G i t (ω, G.U t ω) -
            ∫ u, incPairF p φ σ G i t (ω, u) ∂(nuF d (G.lawAt t ω)))} ∪
        {ω | ∃ x ∈ C', 66 * α0 * √(n * L) ≤
          ∑ t ∈ range n, (incAbsF p φ σ G x t (ω, G.U t ω) -
            ∫ u, incAbsF p φ σ G x t (ω, u) ∂(nuF d (G.lawAt t ω)))} := by
      intro ω hω
      obtain ⟨T, hT, hg, htr, hno⟩ := hω
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
      obtain ⟨h1, h2⟩ := hcon
      refine hno (hadj _ _ _ fun y => ?_)
      have hS : ∀ v, ‖(p.run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S v‖ ≤ √p.SigInvMax * ‖v‖ := fun v =>
        Real.le_sqrt_mul_of_sq_le_mul (norm_nonneg _)
          ((norm_sq_le_precTrace _ v).trans (mul_le_mul_of_nonneg_right htr (sq_nonneg _)))
      have hc16 : 16 ≤ p.cP := by
        have hK2 := hb.size.K2b
        have hn3 := hb.eight_le_n_cube
        simp only [anchorPar_n] at hK2
        linarith
      refine lower_of_net hd hS hc16 hb.sqrt_SigInvMax_div_cP_le hCnet' (fun x hx hx0 => ?_) y
      refine sixteen_le_of_rho hb φ σ (G.wseq ω) (G.zseq ω) x ?_
      refine rho_zero_le_bernF hb hCF hBB hφc hφL hσ0 hσ1 (G.wseq ω) (G.zseq ω) (fun r => G.lawAt r ω) (show T + 1 ≤ n by omega)
        (fun r hr1 hrT => ⟨(hg r (by omega)).1, (hg r (by omega)).2 hr1⟩) hx0 ?_ ?_
      · rw [← sum_incPair_eqF, hεB]
        exact h1 (x, 0, T + 1) (by rw [hI1]; exact mem_product.2 ⟨hmem x hx hx0, mem_product.2
          ⟨mem_range.2 (show 0 < 1 by norm_num), mem_range.2 (show T + 1 < n + 1 by omega)⟩⟩)
      · rw [← sum_incAbs_eqF, hεB]
        exact h2 x (hmem x hx hx0)
    have hcount : (I1.card : ℝ) * exp (-L) + (C'.card : ℝ) * exp (-L) ≤ 1 / n := by
      have hcard : (I1.card : ℝ) = C'.card * ((n : ℝ) + 1) := by
        rw [hI1, card_product, card_product, card_range, card_range]
        push_cast
        ring
      have e : (I1.card : ℝ) * exp (-L) + (C'.card : ℝ) * exp (-L) =
          (C'.card : ℝ) * ((n : ℝ) + 2) * exp (-(3 * d * p.LP)) := by
        rw [hcard, hLdef]
        ring
      rw [e]
      refine hb.count_le (by positivity) hC'card (by positivity) ?_
      have h0 := hb.twelve_n_cube_le
      have hn2 := hb.two_le_n_real
      have h3 : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hn2 (sq_nonneg _)
      have h1 : 3 * (((n : ℝ) + 2) * n) ≤ 12 * (n : ℝ) ^ 3 := by nlinarith
      linarith
    calc G.P _ ≤ G.P _ := measure_mono hsub
      _ ≤ G.P _ + G.P _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (I1.card * exp (-L)) + ENNReal.ofReal (C'.card * exp (-L)) := add_le_add hB1 hB2
      _ = ENNReal.ofReal (I1.card * exp (-L) + C'.card * exp (-L)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (1 / n) := ENNReal.ofReal_le_ofReal hcount

end Blk

end BcoDim.Anchor
