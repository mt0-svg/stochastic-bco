/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.CentreSum
public import BcoDim.Field.Width.CSPath
public import BcoDim.Field.Width.CSEvents
public import BcoDim.Field.Width.ULemma

@[expose] public section

/-!
# Lemma C.5 of the paper under a field noise, on the path of a sample point

The declaration of `BcoDim/Width/CentreSum.lean` that reads the setting of the run, `Blk.centreSum_pathF`: the inequality
of Lemma C.5 on the path of `ω` for a setting `G : LGSettingF d Ω` under a field noise. The noise laws of the rounds are
`G.lawAt r ω`, passed to the path lemma `Blk.centreSum_detF` as the law sequence. The three random sums are the F
bounds of `BcoDim/Field/Width/CSEvents.lean` and `BcoDim/Field/Width/ULemma.lean`. Every deterministic declaration of the
N3 file, including `measure_le_of_subset_union6`, is used under its original name.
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

/-- **Lemma C.5 of the paper** on the path of `ω`: off the events of Theorem 3.3 of the paper, Lemma C.2 of the paper,
`G_J`, the mixture, `G_A`, `G_B`. -/
theorem centreSum_pathF (hBA : BiasAF) (hBB : BiasBF) (hFY : FocusY) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (hφc : ConvexOn ℝ Set.univ φ) (hφl : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {xs : Euc d}
    (hxs : ∀ x, φ xs ≤ φ x) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (ω : Ω)
    (hMG : ModGood (anchorPar k d n) φ σ xs (G.wseq ω) (G.zseq ω))
    (hS : Sandwich (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω))
    (hJ : ∀ t < n, jInd n (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω) ≠ 0)
    (hmix : ∀ T, ⟪vsum (xiUF (anchorPar k d n) φ σ xs G) (G.U) T ω,
        Ring.inverse (gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω)
          (vsum (xiUF (anchorPar k d n) φ σ xs G) (G.U) T ω)⟫ <
      2 * log n + log (LinearMap.det (gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω :
            Euc d →ₗ[ℝ] Euc d) / LinearMap.det (vZero (anchorPar k d n) : Euc d →ₗ[ℝ] Euc d)))
    (hA : ∀ T ∈ range (n + 1), ∑ t ∈ range n,
        (incAF (anchorPar k d n) φ σ xs G T t (ω, G.U t ω) -
          ∫ u, incAF (anchorPar k d n) φ σ xs G T t (ω, u) ∂(nuF d (G.lawAt t ω))) < nA (anchorPar k d n))
    (hB : ∀ t < n, 1 ≤ t → gateA (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω) = 1 →
      quadB (anchorPar k d n) φ σ t (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω) (G.Z t ω) <
        thrB (anchorPar k d n))
    {T : ℕ} (hT : T ≤ n) {y : Euc d}
    (hy : ‖(stRF (anchorPar k d n) φ σ G T ω).S (y - (stRF (anchorPar k d n) φ σ G T ω).mu)‖ ≤ (anchorPar k d n).D1) :
    CentreIneq (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T y := by
  have hal : ∀ t ≤ n, ‖alV (stRF (anchorPar k d n) φ σ G t ω) xs‖ ≤ (anchorPar k d n).D1 :=
    fun t ht => (hb.alV_lt_D1 hφc hφl hxs hMG ht).le
  have hgate : ∀ t ≤ n, gateA (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω) = 1 :=
    fun t ht => (gateA_eq_one_iff _ xs _).2 ⟨hMG.1 t ht, hal t ht⟩
  have heInd : ∀ t ≤ n, eInd (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω) = 1 := by
    intro t ht
    unfold eInd
    exact ite_eq_left ⟨(hMG.1 t ht).2, hal t ht⟩
  obtain ⟨hbT, -⟩ := hb.focus_le hS hal hT hy
  refine hb.centreSum_detF hBA hBB hFY hφ hφc hφl hσ0 hσ1 hxs (fun r => G.lawAt r ω) hMG hS hT ?_ ?_ hy ?_
  · -- `G_A` at the horizon `T`
    refine le_trans (le_of_eq ?_) (hA T (mem_range.2 (Nat.lt_succ_of_le hT))).le
    have e : ∀ t ∈ range n, incAF (anchorPar k d n) φ σ xs G T t (ω, G.U t ω) -
          ∫ u, incAF (anchorPar k d n) φ σ xs G T t (ω, u) ∂(nuF d (G.lawAt t ω)) =
        if 1 ≤ t ∧ t < T then
          linA (anchorPar k d n) φ σ t (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω) (G.Z t ω) -
            linAbarF (anchorPar k d n) φ σ (G.lawAt t ω) t (stRF (anchorPar k d n) φ σ G t ω) xs
        else 0 := by
      intro t ht
      rw [integral_incAF]
      have hc : cA (anchorPar k d n) xs T t (stRF (anchorPar k d n) φ σ G t ω) = if 1 ≤ t ∧ t < T then 1 else 0 := by
        unfold cA
        rw [hgate t (mem_range.1 ht).le]
      simp only [incAF, hc, LGSettingF.U]
      split_ifs <;> ring
    rw [sum_congr rfl e, ← sum_filter]
    have hfil : (range n).filter (fun t => 1 ≤ t ∧ t < T) = Ico 1 T := by
      ext t
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [hfil]
    rfl
  · -- `G_B`
    intro t ht
    obtain ⟨ht1, htT⟩ := mem_Ico.1 ht
    have htn : t < n := htT.trans_le hT
    exact (hB t htn ht1 (hgate t htn.le)).le
  · -- Lemma C.4 of the paper
    have hJ' : ∀ t < T, jInd n (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω) = 1 := fun t ht =>
      (jInd_eq_zero_or_one n (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω)).resolve_left (hJ t (ht.trans_le hT))
    have hU := hb.lemmaU_pathF hφ σ xs G ω hT (fun t ht => heInd t (ht.le.trans hT)) hJ' hmix hS (xs - y)
    have hsum : ∑ t ∈ Ico 1 T,
        ((xCl (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) t) xs (G.wseq ω t)
              (G.zseq ω t) -
            ∫ q, xCl (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) t) xs q.1 q.2
              ∂(nuF d (G.lawAt t ω))) +
          ∫ q, uVec (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) t) q.1 q.2
            ∂(nuF d (G.lawAt t ω))) =
        ∑ t ∈ range T, (xRunF (anchorPar k d n) φ σ xs G t ω - xMeanF (anchorPar k d n) φ σ xs G t ω) +
          ∑ t ∈ range T, uMeanF (anchorPar k d n) φ σ G t ω :=
      (sum_range_eq_sum_Ico_one' (fun t => (xRunF (anchorPar k d n) φ σ xs G t ω -
          xMeanF (anchorPar k d n) φ σ xs G t ω) + uMeanF (anchorPar k d n) φ σ G t ω)
        (by simp [xRunF, xMeanF, uMeanF, xCl_zero, uVec_zero]) T).symm.trans sum_add_distrib
    rw [hsum]
    refine (le_abs_self _).trans (hU.trans ?_)
    rw [mul_comm (2 * (anchorPar k d n).D1)]
    exact mul_le_mul_of_nonneg_left hbT hb.uSum_nonneg

end Blk

end BcoDim.Width
