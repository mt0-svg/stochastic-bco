/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.Reg
public import BcoDim.Anchor.Learner.Stop

@[expose] public section

/-!
# The anchor's run: Lemma 3.5 of the paper and the expected regret of the run

The anchor runs `A(1/2, d^{1/2})` on `φ = (2/5) e`, `e = ext f`, with noise `(2/5) Z`, up to the horizon
`n₁ = anchorHorizon k d h`. On the conclusions of Theorem 3.3 of the paper at the minimiser `x_o`:
1. every state `t ≤ n₁` has `Σ ⪯ (2/d) I` (Rule STOP, `stopOK_of_modGood`) and holds `x_o` at whitened depth below
   `D₁`: the sum of the potential is nonnegative at a minimiser, so `|S(μ - x_o)|²/2 < F_max = D₁²/2`
   (`anchorM_item1`);
2. with `Δ_t = (5/2) F_t - f(x_o) = (5/2)(F_t - φ(x_o)) ≥ 0`, item 2 of Theorem 3.3 of the paper at `t = n₁` gives
   `Σ_{t<n₁} Δ_t < (5/2) F_max/η ≤ h n₁/2` (the horizon condition), so fewer than `n₁/2` rounds have `Δ_t > h`
   (`anchorM_item2`, Markov's count);
3. the expected physical regret over the `n₁` rounds is Lemma 3.4 of the paper at `T = n₁` (`reg_core`).
-/

open MeasureTheory Real Finset Metric
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ} {k : LGConst} {f : Euc d → ℝ} {xo : Euc d}

/-- The covariance and depth bounds of Lemma 3.5 of the paper at any horizon `n`. -/
theorem anchorM_item1 (hR : RadialExtFacts) (hk : k.Valid) (hd : 1 ≤ d) (hf : f ∈ LossB d)
    (hxo : xo ∈ closedBall (0 : Euc d) 1) (hmin : ∀ x ∈ closedBall (0 : Euc d) 1, f xo ≤ f x) {n : ℕ}
    {w : ℕ → Euc d} {z : ℕ → ℝ} (hG : ModGood (anchorPar k d n) (anchorLoss f) (2 / 5) xo w z) {t : ℕ}
    (ht : t ≤ n) :
    (∀ x : Euc d, ‖ContinuousLinearMap.adjoint ((anchorPar k d n).run (anchorLoss f) (2 / 5) w z t).A x‖ ^ 2 ≤
        2 / d * ‖x‖ ^ 2) ∧
      depth ((anchorPar k d n).run (anchorLoss f) (2 / 5) w z t) xo < (anchorPar k d n).D1 := by
  have hφc := anchorLoss_convex hR hf
  have hφL := anchorLoss_lip hR hf
  have hxs : ∀ x, anchorLoss f xo ≤ anchorLoss f x := anchorLoss_min hxo hmin
  have hxs1 : ‖xo‖ ≤ 1 := mem_closedBall_zero_iff.1 hxo
  refine ⟨(stopOK_of_modGood hk hd hφc hφL hxs hxs1 hG ht).1.1, ?_⟩
  set p := anchorPar k d n with hp
  set s := p.run (anchorLoss f) (2 / 5) w z t with hs
  have hm : 6 ≤ p.k.m := hk.R3
  have hD1 : p.D1 ^ 2 = 2 * p.Fmax := p.D1_sq hk.pos.2.2 hd hm
  have hD10 : 0 ≤ p.D1 := Real.sqrt_nonneg _
  have heta : 0 ≤ p.eta := eta_nonneg_gen hk hd
  have hsum : 0 ≤ ∑ r ∈ range t, (cloudMean (anchorLoss f) (p.run (anchorLoss f) (2 / 5) w z r) -
      anchorLoss f xo) := by
    refine sum_nonneg fun r _ => ?_
    have h1 := le_cloudMean hφc hφL (p.run (anchorLoss f) (2 / 5) w z r)
    have h2 := hxs (p.run (anchorLoss f) (2 / 5) w z r).mu
    linarith
  have hpt := hG.2.2 t ht
  have hprod := mul_nonneg heta hsum
  have hpos : pot s xo < p.Fmax := by linarith
  have e : depth s xo = ‖s.S (s.mu - xo)‖ := by
    unfold depth
    rw [← norm_neg, ← map_neg, neg_sub]
  have h2 : depth s xo ^ 2 < p.D1 ^ 2 := by
    rw [e, hD1]
    unfold pot at hpos
    linarith
  exact (pow_lt_pow_iff_left₀ (by rw [e]; exact norm_nonneg _) hD10 two_ne_zero).mp h2

/-- The count of good rounds of Lemma 3.5 of the paper at any horizon `n` meeting `5 F_max/η ≤ h n`: at least half of the rounds
`t < n` have cost `(5/2) F_t - f(x_o) ≤ h`. -/
theorem anchorM_item2 (hR : RadialExtFacts) {n : ℕ} (hb : Blk k d n) (hf : f ∈ LossB d)
    (hxo : xo ∈ closedBall (0 : Euc d) 1) (hmin : ∀ x ∈ closedBall (0 : Euc d) 1, f xo ≤ f x) {h : ℝ}
    (hh : 0 < h) (hH : 5 * ((anchorPar k d n).Fmax / (anchorPar k d n).eta) / n ≤ h)
    {w : ℕ → Euc d} {z : ℕ → ℝ} (hG : ModGood (anchorPar k d n) (anchorLoss f) (2 / 5) xo w z) :
    n ≤ 2 * ((range n).filter fun t =>
      (5 / 2) * cloudMean (anchorLoss f) ((anchorPar k d n).run (anchorLoss f) (2 / 5) w z t) - f xo ≤ h).card := by
  have hφc := anchorLoss_convex hR hf
  have hφL := anchorLoss_lip hR hf
  have hxs : ∀ x, anchorLoss f xo ≤ anchorLoss f x := anchorLoss_min hxo hmin
  have heta := hb.eta_pos
  have hn0 : (0 : ℝ) < n := by have := hb.two_le_n_real; linarith
  set p := anchorPar k d n with hp
  set Δ : ℕ → ℝ := fun t => (5 / 2) * cloudMean (anchorLoss f) (p.run (anchorLoss f) (2 / 5) w z t) - f xo
    with hΔ
  have hext : (5 / 2) * anchorLoss f xo = f xo := by
    simp only [anchorLoss]
    rw [ext_of_norm_le f (mem_closedBall_zero_iff.1 hxo)]
    ring
  have hΔ0 : ∀ t, 0 ≤ Δ t := fun t => by
    have h1 := le_cloudMean hφc hφL (p.run (anchorLoss f) (2 / 5) w z t)
    have h2 := hxs (p.run (anchorLoss f) (2 / 5) w z t).mu
    simp only [hΔ]
    linarith
  have hsum : p.eta * ∑ t ∈ range n, (cloudMean (anchorLoss f) (p.run (anchorLoss f) (2 / 5) w z t) -
      anchorLoss f xo) < p.Fmax := by
    have hpt := hG.2.2 n le_rfl
    have hpot : 0 ≤ pot (p.run (anchorLoss f) (2 / 5) w z n) xo := by
      unfold pot
      positivity
    linarith
  have hsumΔ : ∑ t ∈ range n, Δ t = 5 / 2 * ∑ t ∈ range n,
      (cloudMean (anchorLoss f) (p.run (anchorLoss f) (2 / 5) w z t) - anchorLoss f xo) := by
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [hΔ]
    linarith
  have hsD : ∑ t ∈ range n, Δ t < 5 / 2 * (p.Fmax / p.eta) := by
    have h1 : ∑ t ∈ range n, (cloudMean (anchorLoss f) (p.run (anchorLoss f) (2 / 5) w z t) -
        anchorLoss f xo) < p.Fmax / p.eta := by
      rw [lt_div_iff₀ heta]
      linarith
    rw [hsumΔ]
    linarith
  have hHn : 5 / 2 * (p.Fmax / p.eta) ≤ h * n / 2 := by
    rw [div_le_iff₀ hn0] at hH
    linarith
  have hcard : ((range n).filter fun t => Δ t ≤ h).card + ((range n).filter fun t => ¬ Δ t ≤ h).card = n := by
    rw [card_filter_add_card_filter_not, card_range]
  have hbad : h * ((range n).filter fun t => ¬ Δ t ≤ h).card ≤ ∑ t ∈ range n, Δ t := by
    calc h * (((range n).filter fun t => ¬ Δ t ≤ h).card : ℝ)
        = ∑ _t ∈ (range n).filter fun t => ¬ Δ t ≤ h, h := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ t ∈ (range n).filter fun t => ¬ Δ t ≤ h, Δ t :=
          sum_le_sum fun t ht => le_of_lt (not_le.1 (mem_filter.1 ht).2)
      _ ≤ ∑ t ∈ range n, Δ t := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => hΔ0 t
  have hb2 : (((range n).filter fun t => ¬ Δ t ≤ h).card : ℝ) * 2 < n := by
    have h1 : h * ((((range n).filter fun t => ¬ Δ t ≤ h).card : ℝ) * 2) < h * n := by linarith
    exact lt_of_mul_lt_mul_left h1 hh.le
  have hc : (((range n).filter fun t => Δ t ≤ h).card : ℝ) +
      ((range n).filter fun t => ¬ Δ t ≤ h).card = n := by exact_mod_cast hcard
  have hfin : (n : ℝ) ≤ 2 * ((range n).filter fun t => Δ t ≤ h).card := by linarith
  exact_mod_cast hfin

/-- **Lemma 3.5 of the paper** and the expected regret of the run (Lemma 3.4 of the paper at `T = n₁`), under the noise class N3 (`LemmaAnchorMN`). -/
theorem lemmaAnchorMN : LemmaAnchorMN := by
  intro hR k hk hsz hH d hd f hf xo hxo hmin h hh hh1
  obtain ⟨h2, h5, -⟩ := hH d hd h hh hh1
  have hb : Blk k d (anchorHorizon k d h) := blk_of_p1Step p1Step hk hd h2 (hsz d _ hd h2)
  dsimp only
  exact ⟨fun w z hG => ⟨fun t ht => anchorM_item1 hR hk hd hf hxo hmin hG ht,
    anchorM_item2 hR hb hf hxo hmin hh h5 hG⟩,
    fun Ω _ G => reg_core hR hk hd h2 (hsz d _ hd h2) hf hxo hmin G⟩

end BcoDim.Anchor
