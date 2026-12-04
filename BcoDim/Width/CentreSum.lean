/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.CSPath

@[expose] public section

/-!
# Lemma C.5 of the paper

For the run of `anchorPar k d n` on a convex `1`-Lipschitz loss `φ` with a
global minimiser `x⋆`, `‖x⋆‖ ≤ d^{1/2}`, except on an event of probability at most `13/n`: for every `T ≤ n` and every
`y` with `‖S_T(y - μ_T)‖ ≤ D₁`,
`(η/2) Σ_{1 ≤ t < T} ⟨ḡ_t, μ_t - y⟩ ≤ (d/2)‖y‖² + Ξ + (η/2) Σ_{1 ≤ t < T} (2 tr M_t + φ(y) - F_t)` (`CentreIneq`).

* `Blk.centreSum_path`: the inequality on the path of `ω`, off the events of Theorem 4.2 of the paper,
  Lemma C.2 of the paper, `G_J`, the mixture, `G_A` and `G_B`.
* The probability, `6/n + 3/n + n⁻² + 1/n + 1/n + 1/n ≤ 13/n`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

variable {d : ℕ}

theorem measure_le_of_subset_union6 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {S A B C D E F : Set Ω}
    {a b c e f g : ENNReal} (h : S ⊆ A ∪ B ∪ C ∪ D ∪ E ∪ F) (ha : μ A ≤ a) (hb : μ B ≤ b) (hc : μ C ≤ c)
    (hd : μ D ≤ e) (he : μ E ≤ f) (hf : μ F ≤ g) : μ S ≤ a + b + c + e + f + g := by
  refine (measure_mono h).trans ?_
  refine (measure_union_le _ _).trans (add_le_add ?_ hf)
  refine (measure_union_le _ _).trans (add_le_add ?_ he)
  refine (measure_union_le _ _).trans (add_le_add ?_ hd)
  refine (measure_union_le _ _).trans (add_le_add ?_ hc)
  exact (measure_union_le _ _).trans (add_le_add ha hb)

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- **Lemma C.5 of the paper** on the path of `ω`: off the events of Theorem 4.2 of the paper, Lemma C.2 of the paper,
`G_J`, the mixture, `G_A`, `G_B`. -/
theorem centreSum_path (hBA : BiasAN) (hBB : BiasBN) (hFY : FocusY) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (hφc : ConvexOn ℝ Set.univ φ) (hφl : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {xs : Euc d}
    (hxs : ∀ x, φ xs ≤ φ x) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (ω : Ω)
    (hMG : ModGood (anchorPar k d n) φ σ xs (G.wseq ω) (G.zseq ω))
    (hS : Sandwich (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω))
    (hJ : ∀ t < n, jInd n (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω) ≠ 0)
    (hmix : ∀ T, ⟪vsum (xiU (anchorPar k d n) φ σ xs G) (LGSettingWN.U G) T ω,
        Ring.inverse (gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω)
          (vsum (xiU (anchorPar k d n) φ σ xs G) (LGSettingWN.U G) T ω)⟫ <
      2 * log n + log (LinearMap.det (gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω :
            Euc d →ₗ[ℝ] Euc d) / LinearMap.det (vZero (anchorPar k d n) : Euc d →ₗ[ℝ] Euc d)))
    (hA : ∀ T ∈ range (n + 1), ∑ t ∈ range n,
        (incA (anchorPar k d n) φ σ xs G T t (ω, LGSettingWN.U G t ω) -
          ∫ u, incA (anchorPar k d n) φ σ xs G T t (ω, u) ∂(nuN d (G.N t))) < nA (anchorPar k d n))
    (hB : ∀ t < n, 1 ≤ t → gateA (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t ω) = 1 →
      quadB (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω) (G.Z t ω) <
        thrB (anchorPar k d n))
    {T : ℕ} (hT : T ≤ n) {y : Euc d}
    (hy : ‖(stR (anchorPar k d n) φ σ G T ω).S (y - (stR (anchorPar k d n) φ σ G T ω).mu)‖ ≤ (anchorPar k d n).D1) :
    CentreIneq (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T y := by
  have hal : ∀ t ≤ n, ‖alV (stR (anchorPar k d n) φ σ G t ω) xs‖ ≤ (anchorPar k d n).D1 :=
    fun t ht => (hb.alV_lt_D1 hφc hφl hxs hMG ht).le
  have hgate : ∀ t ≤ n, gateA (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t ω) = 1 :=
    fun t ht => (gateA_eq_one_iff _ xs _).2 ⟨hMG.1 t ht, hal t ht⟩
  have heInd : ∀ t ≤ n, eInd (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t ω) = 1 := by
    intro t ht
    unfold eInd
    exact ite_eq_left ⟨(hMG.1 t ht).2, hal t ht⟩
  obtain ⟨hbT, -⟩ := hb.focus_le hS hal hT hy
  refine hb.centreSum_det hBA hBB hFY hφ hφc hφl hσ0 hσ1 hxs G.hN hMG hS hT ?_ ?_ hy ?_
  · -- `G_A` at the horizon `T`
    refine le_trans (le_of_eq ?_) (hA T (mem_range.2 (Nat.lt_succ_of_le hT))).le
    have e : ∀ t ∈ range n, incA (anchorPar k d n) φ σ xs G T t (ω, LGSettingWN.U G t ω) -
          ∫ u, incA (anchorPar k d n) φ σ xs G T t (ω, u) ∂(nuN d (G.N t)) =
        if 1 ≤ t ∧ t < T then
          linA (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω) (G.Z t ω) -
            linAbar (anchorPar k d n) φ σ (G.N t) t (stR (anchorPar k d n) φ σ G t ω) xs
        else 0 := by
      intro t ht
      rw [integral_incA]
      have hc : cA (anchorPar k d n) xs T t (stR (anchorPar k d n) φ σ G t ω) = if 1 ≤ t ∧ t < T then 1 else 0 := by
        unfold cA
        rw [hgate t (mem_range.1 ht).le]
      simp only [incA, hc, LGSettingWN.U]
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
    have hJ' : ∀ t < T, jInd n (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω) = 1 := fun t ht =>
      (jInd_eq_zero_or_one n (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω)).resolve_left (hJ t (ht.trans_le hT))
    have hU := hb.lemmaU_path hφ σ xs G ω hT (fun t ht => heInd t (ht.le.trans hT)) hJ' hmix hS (xs - y)
    have hsum : ∑ t ∈ Ico 1 T,
        ((xCl (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) t) xs (G.wseq ω t)
              (G.zseq ω t) -
            ∫ q, xCl (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) t) xs q.1 q.2
              ∂(nuN d (G.N t))) +
          ∫ q, uVec (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) t) q.1 q.2
            ∂(nuN d (G.N t))) =
        ∑ t ∈ range T, (xRun (anchorPar k d n) φ σ xs G t ω - xMean (anchorPar k d n) φ σ xs G t ω) +
          ∑ t ∈ range T, uMean (anchorPar k d n) φ σ G t ω :=
      (sum_range_eq_sum_Ico_one' (fun t => (xRun (anchorPar k d n) φ σ xs G t ω -
          xMean (anchorPar k d n) φ σ xs G t ω) + uMean (anchorPar k d n) φ σ G t ω)
        (by simp [xRun, xMean, uMean, xCl_zero, uVec_zero]) T).symm.trans sum_add_distrib
    rw [hsum]
    refine (le_abs_self _).trans (hU.trans ?_)
    rw [mul_comm (2 * (anchorPar k d n).D1)]
    exact mul_le_mul_of_nonneg_left hbT hb.uSum_nonneg

end Blk

end BcoDim.Width
