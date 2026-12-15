/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.CSPath
public import BcoDim.Field.Width.CSRound
public import BcoDim.Field.Anchor.Spec.P1

@[expose] public section

/-!
# Lemma C.5 of the paper under a field noise: one path

The declaration of `BcoDim/Width/CSPath.lean` that reads the noise of the rounds, `Blk.centreSum_detF`, for a path
`(w, z)` of the run with a sequence of noise laws `Ls t : NoiseLaw (Euc d)` in place of the N3 noise sequence `N` with
`N ∈ noiseN3`: the round `t` has randomness of law `nuF d (Ls t)`, and the bias bounds `BiasAF`, `BiasBF` take the law
directly. The proof is that of the N3 file, with the F lemmas of the earlier field files (`linAbarF`, `round_splitF`,
`linAbar_leF`). Every deterministic declaration of the N3 file is used under its original name.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Width

variable {d : ℕ}

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- **Lemma C.5 of the paper** on one path, the three random sums bounded by hypothesis: `G_A` (`hA`), `G_B` (`hB`) and
Lemma C.4 of the paper (`hU`). -/
theorem centreSum_detF (hBA : BiasAF) (hBB : BiasBF) (hFY : FocusY) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (hφc : ConvexOn ℝ Set.univ φ) (hφl : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {xs : Euc d}
    (hxs : ∀ x, φ xs ≤ φ x) {w : ℕ → Euc d} {z : ℕ → ℝ} (Ls : ℕ → NoiseLaw (Euc d))
    (hMG : ModGood (anchorPar k d n) φ σ xs w z) (hS : Sandwich (anchorPar k d n) φ σ w z) {T : ℕ} (hT : T ≤ n)
    (hA : ∑ t ∈ Ico 1 T, (linA (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) xs (w t) (z t) -
        linAbarF (anchorPar k d n) φ σ (Ls t) t ((anchorPar k d n).run φ σ w z t) xs) ≤ nA (anchorPar k d n))
    (hB : ∀ t ∈ Ico 1 T,
      quadB (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) xs (w t) (z t) ≤ thrB (anchorPar k d n))
    {y : Euc d}
    (hy : ‖((anchorPar k d n).run φ σ w z T).S (y - ((anchorPar k d n).run φ σ w z T).mu)‖ ≤ (anchorPar k d n).D1)
    (hU : ⟪∑ t ∈ Ico 1 T,
        ((xCl (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) xs (w t) (z t) -
            ∫ q, xCl (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) xs q.1 q.2 ∂(nuF d (Ls t))) +
          ∫ q, uVec (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) q.1 q.2 ∂(nuF d (Ls t))), xs - y⟫ ≤
      2 * (anchorPar k d n).D1 * (uMart (anchorPar k d n) + uJ (anchorPar k d n) + uMn (anchorPar k d n))) :
    CentreIneq (anchorPar k d n) φ σ w z T y := by
  have hD1 := hb.D1_pos
  have he := hb.eta_pos
  have hk := hb.kap_pos
  have hl := hb.lam_pos
  have hDm := hb.Dmax_pos
  have hWm := hb.Wmax_pos
  have hnR := hb.n_pos
  have hρ0 := rhoS_nonneg (anchorPar k d n)
  have hrate := hb.biasHRate_nonneg
  have hεS := hb.epsS_nonneg
  have hthr := hb.thrB_nonneg
  have hc1 := hb.cOne_nonneg
  have hc2 := hb.cTwo_nonneg
  have hal : ∀ t ≤ n, ‖alV ((anchorPar k d n).run φ σ w z t) xs‖ ≤ (anchorPar k d n).D1 :=
    fun t ht => (hb.alV_lt_D1 hφc hφl hxs hMG ht).le
  obtain ⟨hbT, hfoc⟩ := hb.focus_le hS hal hT hy
  have hSA : ∀ t x, ((anchorPar k d n).run φ σ w z t).S (((anchorPar k d n).run φ σ w z t).A x) = x :=
    fun t => hb.run_SA φ σ w z t
  have hcard : ((Ico 1 T).card : ℝ) ≤ n := by
    rw [Nat.card_Ico]
    exact_mod_cast (Nat.sub_le T 1).trans hT
  have hbT2 : ‖((anchorPar k d n).run φ σ w z T).S (xs - y)‖ ^ 2 ≤ 4 * (anchorPar k d n).D1 ^ 2 := by
    nlinarith [norm_nonneg (((anchorPar k d n).run φ σ w z T).S (xs - y))]
  -- (d) the potential telescopes from `Ψ_0(y) = (d/2)‖y‖²` and stays nonnegative
  have htel := hb.pot_run_eq φ σ w z T y
  rw [sum_range_eq_sum_Ico_one' (fun t =>
      linA (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) y (w t) (z t) +
        quadB (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) y (w t) (z t))
      (by simp only [linA_zero, quadB_zero, add_zero]) T] at htel
  have hpot0 : pot ((anchorPar k d n).run φ σ w z 0) y = d / 2 * ‖y‖ ^ 2 := hb.pot_init y
  have hpotT : 0 ≤ pot ((anchorPar k d n).run φ σ w z T) y := by unfold pot; positivity
  -- (D2) round by round
  have hsplit : ∑ t ∈ Ico 1 T, (linA (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) y (w t) (z t) +
        quadB (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) y (w t) (z t)) =
      ∑ t ∈ Ico 1 T, linAbarF (anchorPar k d n) φ σ (Ls t) t ((anchorPar k d n).run φ σ w z t) y +
      ∑ t ∈ Ico 1 T, (linA (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) xs (w t) (z t) -
        linAbarF (anchorPar k d n) φ σ (Ls t) t ((anchorPar k d n).run φ σ w z t) xs) +
      ∑ t ∈ Ico 1 T, quadB (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) xs (w t) (z t) +
      ∑ t ∈ Ico 1 T, ⟪(xCl (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) xs (w t) (z t) -
            ∫ q, xCl (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) xs q.1 q.2 ∂(nuF d (Ls t))) +
          ∫ q, uVec (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) q.1 q.2 ∂(nuF d (Ls t)), xs - y⟫ +
      ∑ t ∈ Ico 1 T, kap (anchorPar k d n) / 2 *
        (⟪xs - y, rdH (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) (w t) (z t) (xs - y)⟫ -
          ⟪xs - y, meanHF (anchorPar k d n) φ σ (Ls t) t ((anchorPar k d n).run φ σ w z t) (xs - y)⟫) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have htn : t ≤ n := (mem_Ico.1 ht).2.le.trans hT
    exact round_splitF (anchorPar k d n) σ (Ls t) t xs (hSA t) hDm.le hWm.le hk.le hl.le he.le (hal t htn) hφ y
      (w t) (z t)
  rw [sum_inner] at hU
  -- (b) the mean part, by the focus lemma and the biases
  have hmean : ∀ t ∈ Ico 1 T, linAbarF (anchorPar k d n) φ σ (Ls t) t ((anchorPar k d n).run φ σ w z t) y ≤
      -(anchorPar k d n).eta / 2 *
          ⟪cloudGrad φ ((anchorPar k d n).run φ σ w z t), ((anchorPar k d n).run φ σ w z t).mu - y⟫ +
        (anchorPar k d n).eta / 2 * (2 * trL (cloudM φ ((anchorPar k d n).run φ σ w z t)) + φ y -
          cloudMean φ ((anchorPar k d n).run φ σ w z t)) +
        ((anchorPar k d n).eta / n + (anchorPar k d n).eta * cOne (anchorPar k d n) +
          kap (anchorPar k d n) / 2 * cTwo (anchorPar k d n)) := by
    intro t ht
    obtain ⟨ht1, htT⟩ := mem_Ico.1 ht
    have htn : t ≤ n := htT.le.trans hT
    have hst := hMG.1 t htn
    have hstC := hMG.2.1 t ht1 htn
    have hf := hfoc t htT.le
    have hFoc := hFY k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφl _ (hSA t) hst y hf
    have hbA := hBA k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφl σ hσ0 hσ1 (Ls t) t ht1 _ (hSA t)
      hst hstC
      (((anchorPar k d n).run φ σ w z t).mu - y)
    have hbB := hBB k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφl σ hσ0 hσ1 (Ls t) t ht1 _ (hSA t)
      hst hstC
      (((anchorPar k d n).run φ σ w z t).mu - y)
    have hcA : |⟪((anchorPar k d n).run φ σ w z t).mu - y,
        biasGF (anchorPar k d n) φ σ (Ls t) t ((anchorPar k d n).run φ σ w z t)⟫| ≤ cOne (anchorPar k d n) := by
      refine hbA.trans ?_
      unfold cOne
      have h6 : 0 ≤ 6 * (anchorPar k d n).Dmax * (anchorPar k d n).cP ^ (-(1 / 4 : ℝ)) := by
        have := hb.cP_pos
        positivity
      exact mul_le_mul_of_nonneg_left hf h6
    have hcB : |⟪((anchorPar k d n).run φ σ w z t).mu - y, biasHF (anchorPar k d n) φ σ (Ls t) t
        ((anchorPar k d n).run φ σ w z t) (((anchorPar k d n).run φ σ w z t).mu - y)⟫| ≤ cTwo (anchorPar k d n) := by
      refine hbB.trans ?_
      unfold cTwo
      have h0 := norm_nonneg (((anchorPar k d n).run φ σ w z t).S (((anchorPar k d n).run φ σ w z t).mu - y))
      have hsq : ‖((anchorPar k d n).run φ σ w z t).S (((anchorPar k d n).run φ σ w z t).mu - y)‖ ^ 2 ≤
          (3.31 * (anchorPar k d n).D1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq hrate
    have h := linAbar_leF (anchorPar k d n) σ (Ls t) t _ hDm.le hl.le he.le kap_eq hφ y hFoc hcA hcB
    refine h.trans (le_of_eq ?_)
    ring
  have hmeanSum := sum_le_sum hmean
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at hmeanSum
  have hcn := mul_le_mul_of_nonneg_right hcard (show 0 ≤ (anchorPar k d n).eta / n +
    (anchorPar k d n).eta * cOne (anchorPar k d n) + kap (anchorPar k d n) / 2 * cTwo (anchorPar k d n) by positivity)
  -- (c) `G_B`
  have hBsum := sum_le_sum hB
  rw [sum_const, nsmul_eq_mul] at hBsum
  have hBn := mul_le_mul_of_nonneg_right hcard hthr
  -- (c) the Hessian term: `κ Σ ⟨b, H_t b⟩` telescopes, `Ĥ = λH̄ - E₂`, (S1) and (bias-b)
  have hH1 : ∑ t ∈ Ico 1 T, kap (anchorPar k d n) *
        ⟪xs - y, rdH (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) (w t) (z t) (xs - y)⟫ =
      ‖((anchorPar k d n).run φ σ w z T).S (xs - y)‖ ^ 2 - ‖((anchorPar k d n).run φ σ w z 0).S (xs - y)‖ ^ 2 := by
    rw [← sum_range_eq_sum_Ico_one' (fun t => kap (anchorPar k d n) *
        ⟪xs - y, rdH (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) (w t) (z t) (xs - y)⟫)
      (by simp only [rdH_zero, zero_apply, inner_zero_right, mul_zero]) T]
    rw [sum_congr rfl fun t _ => hb.kap_inner_rdH_run φ σ w z t (xs - y)]
    exact sum_range_sub (fun t => ‖((anchorPar k d n).run φ σ w z t).S (xs - y)‖ ^ 2) T
  have hH2 : ∀ t, ⟪xs - y, meanHF (anchorPar k d n) φ σ (Ls t) t ((anchorPar k d n).run φ σ w z t) (xs - y)⟫ =
      (anchorPar k d n).lam * ⟪xs - y, cloudHess φ ((anchorPar k d n).run φ σ w z t) (xs - y)⟫ -
        ⟪xs - y, biasHF (anchorPar k d n) φ σ (Ls t) t ((anchorPar k d n).run φ σ w z t) (xs - y)⟫ := by
    intro t
    rw [biasHF, sub_apply, smul_apply, inner_sub_right, real_inner_smul_right]
    ring
  have hHess : ∑ t ∈ Ico 1 T, kap (anchorPar k d n) / 2 *
        (⟪xs - y, rdH (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) (w t) (z t) (xs - y)⟫ -
          ⟪xs - y, meanHF (anchorPar k d n) φ σ (Ls t) t ((anchorPar k d n).run φ σ w z t) (xs - y)⟫) =
      1 / 2 * ∑ t ∈ Ico 1 T, kap (anchorPar k d n) *
          ⟪xs - y, rdH (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) (w t) (z t) (xs - y)⟫ -
        kap (anchorPar k d n) * (anchorPar k d n).lam / 2 *
          ∑ t ∈ Ico 1 T, ⟪xs - y, cloudHess φ ((anchorPar k d n).run φ σ w z t) (xs - y)⟫ +
        kap (anchorPar k d n) / 2 *
          ∑ t ∈ Ico 1 T, ⟪xs - y, biasHF (anchorPar k d n) φ σ (Ls t) t ((anchorPar k d n).run φ σ w z t) (xs - y)⟫ := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [hH2 t]
    ring
  have hE2 : ∀ t ∈ Ico 1 T,
      ⟪xs - y, biasHF (anchorPar k d n) φ σ (Ls t) t ((anchorPar k d n).run φ σ w z t) (xs - y)⟫ ≤
        rhoS (anchorPar k d n) * (4 * (anchorPar k d n).D1 ^ 2) * biasHRate (anchorPar k d n) := by
    intro t ht
    obtain ⟨ht1, htT⟩ := mem_Ico.1 ht
    have htn : t ≤ n := htT.le.trans hT
    have hbB := hBB k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφl σ hσ0 hσ1 (Ls t) t ht1 _ (hSA t)
      (hMG.1 t htn) (hMG.2.1 t ht1 htn) (xs - y)
    have h3 : ‖((anchorPar k d n).run φ σ w z t).S (xs - y)‖ ^ 2 ≤
        rhoS (anchorPar k d n) * (4 * (anchorPar k d n).D1 ^ 2) :=
      (hS.1 t T htT.le hT (xs - y)).trans (mul_le_mul_of_nonneg_left hbT2 hρ0)
    exact (le_abs_self _).trans (hbB.trans (mul_le_mul_of_nonneg_right h3 hrate))
  have hE2sum := sum_le_sum hE2
  rw [sum_const, nsmul_eq_mul] at hE2sum
  have hE2n := mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ rhoS (anchorPar k d n) * (4 * (anchorPar k d n).D1 ^ 2) * biasHRate (anchorPar k d n) by positivity)
  have hE2k := mul_le_mul_of_nonneg_left (hE2sum.trans hE2n) (show 0 ≤ kap (anchorPar k d n) / 2 by positivity)
  have hS1 := (abs_le.1 (hS.2 T hT (xs - y))).2
  unfold qR at hS1
  rw [wRead_eq] at hS1
  have hεA := mul_le_mul_of_nonneg_left hbT2 hεS
  -- (d) the sum
  unfold CentreIneq xiCS
  simp only [anchorPar_n]
  linarith [htel, hsplit, hpotT, hpot0, hmeanSum, hcn, hA, hBsum, hBn, hU, hHess, hH1, hS1, hεA, hE2k]

end Blk

end BcoDim.Width
