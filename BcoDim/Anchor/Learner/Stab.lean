/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.StabTr

@[expose] public section

/-!
# Theorem 4.2 of the paper: the stability of the run

Off the bad events of Steps 2, 3 and 4 (`Blk.measure_badRead_le`, `Blk.measure_badTrace_le`, `Blk.measure_badNet_le`,
each of probability at most `1/n`), the gate holds at every `T ≤ n` by induction (`Blk.gateR_of_good`): the start is
stable (`Blk.stabAB_init`), and from the gate at `T < n` the next state has `|F - Y_prev| ≤ D_max/2` (Step 2),
`tr P ≤ Σ_max⁻¹` (Step 3) and `Σ ⪯ 2 Σ₁` (Step 4). So the run is stable up to `n` except with probability at most
`3/n` (`Blk.measure_not_stabRun_le`), as in Lemma B.2 of the paper. A separate event `G` for the quadratic remainder
of Step 4 would give `3.5/n`; here the Bernstein bound of the width block on `Σ_r |y_r(x)|`, which enters `ε₂`, takes
its place inside the union of Step 4.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ}

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- The start is stable: `Σ₀ = Σ₁` and `tr P₀ = d² ≤ Σ_max⁻¹`. -/
theorem stabAB_init : (anchorPar k d n).StabAB (anchorPar k d n).init := by
  have hd := hb.d_pos
  have hlow : ∀ y : Euc d, (d : ℝ) * ‖y‖ ^ 2 ≤ 2 * ‖(anchorPar k d n).init.S y‖ ^ 2 := fun y => by
    rw [hb.init_S_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hd.le]
    nlinarith [sq_nonneg ‖y‖]
  refine ⟨fun x => ?_, ?_⟩
  · have h := norm_adjoint_sq_le_of_lower ((anchorPar k d n).init_SA hb.sig1_pos.ne') hd hlow x
    have hs : 2 * (anchorPar k d n).sig1 ^ 2 = 2 / d := by rw [hb.sig1_sq]; ring
    rw [hs]
    exact h
  · rw [precTrace_init hb]
    have hSIM := hb.one_le_SigInvMax
    have h1 : (d : ℝ) ≤ √(anchorPar k d n).SigInvMax := by
      rw [hb.sqrt_SigInvMax_eq]
      nlinarith [hb.two_le_n_real, hb.one_le_d_real]
    calc (d : ℝ) ^ 2 ≤ (√(anchorPar k d n).SigInvMax) ^ 2 := pow_le_pow_left₀ hd.le h1 2
      _ = (anchorPar k d n).SigInvMax := Real.sq_sqrt (by linarith)

/-- **The induction of the stability lemma**: off the three bad events, the gate holds at every `T ≤ n`. -/
theorem gateR_of_good {φ : Euc d → ℝ} (hφ : LipschitzWith 1 φ) {σ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    (G : LGSettingN d Ω) (ω : Ω)
    (hC : ¬ ∃ r < n, (anchorPar k d n).StabAB ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r) ∧
      √(6 * (anchorPar k d n).LP) ≤
        |φ (((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r).play (G.W r ω)) + σ * G.Z r ω -
          cloudMean φ ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r)|)
    (hT : ¬ ∃ T < n, gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T ∧
      (anchorPar k d n).SigInvMax < precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S)
    (hN : ¬ ∃ T < n, gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T ∧
      precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S ≤ (anchorPar k d n).SigInvMax ∧
      ¬ ∀ x : Euc d, ‖ContinuousLinearMap.adjoint ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).A x‖ ^ 2 ≤
        2 * (anchorPar k d n).sig1 ^ 2 * ‖x‖ ^ 2) :
    ∀ T ≤ n, gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T := by
  intro T
  induction T with
  | zero =>
    intro _ r hr
    have hr0 : r = 0 := by omega
    subst hr0
    exact ⟨stabAB_init hb, fun h => absurd h (by norm_num)⟩
  | succ T ih =>
    intro hT1
    have hg := ih (by omega)
    have hTn : T < n := by omega
    have hAB := (hg T le_rfl).1
    have hY : |φ (((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) T).play (G.W T ω)) + σ * G.Z T ω -
        cloudMean φ ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) T)| < √(6 * (anchorPar k d n).LP) := by
      by_contra h
      push Not at h
      exact hC ⟨T, hTn, hAB, h⟩
    have hCn : (anchorPar k d n).StabC φ ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)) :=
      stabC_step hb hφ σ T hAB (G.W T ω) (G.Z T ω) hY
    have htr : precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S ≤
        (anchorPar k d n).SigInvMax := by
      by_contra h
      push Not at h
      exact hT ⟨T, hTn, hg, h⟩
    have hadj : ∀ x : Euc d,
        ‖ContinuousLinearMap.adjoint ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).A x‖ ^ 2 ≤
          2 * (anchorPar k d n).sig1 ^ 2 * ‖x‖ ^ 2 := by
      by_contra h
      exact hN ⟨T, hTn, hg, htr, h⟩
    intro r hr
    rcases Nat.lt_or_ge r (T + 1) with h | h
    · exact hg r (by omega)
    · have hr' : r = T + 1 := by omega
      subst hr'
      exact ⟨⟨hadj, htr⟩, fun _ => hCn⟩

/-- **The stability lemma** (items (a) to (c) of `E` for every state up to `n`): the run of `A(1/2, d^{1/2})` on a convex
`1`-Lipschitz loss is stable up to `n` except with probability at most `3/n`. -/
theorem measure_not_stabRun_le (hCF : CloudFacts) (hBB : BiasBN) (hRM : RunMeasN) {φ : Euc d → ℝ}
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) :
    G.P {ω | ¬ StabRun (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω)} ≤ ENNReal.ofReal (3 / n) := by
  have h1 := measure_badRead_le hb hRM hφL hσ0 hσ1 G
  have h2 := measure_badTrace_le hb hCF hBB hRM hφc hφL hσ0 hσ1 G
  have h3 := measure_badNet_le hb hCF hBB hRM hφc hφL hσ0 hσ1 G
  have hsub : {ω | ¬ StabRun (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω)} ⊆
      {ω | ∃ r < n, (anchorPar k d n).StabAB ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r) ∧
        √(6 * (anchorPar k d n).LP) ≤
          |φ (((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r).play (G.W r ω)) + σ * G.Z r ω -
            cloudMean φ ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r)|} ∪
      {ω | ∃ T < n, gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T ∧
        (anchorPar k d n).SigInvMax < precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S} ∪
      {ω | ∃ T < n, gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T ∧
        precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S ≤ (anchorPar k d n).SigInvMax ∧
        ¬ ∀ x : Euc d,
          ‖ContinuousLinearMap.adjoint ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).A x‖ ^ 2 ≤
            2 * (anchorPar k d n).sig1 ^ 2 * ‖x‖ ^ 2} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq] at hcon
    obtain ⟨⟨hC, hT⟩, hN⟩ := hcon
    have hg := gateR_of_good hb hφL G ω hC hT hN n le_rfl
    exact hω ⟨fun t ht => (hg t ht).1, fun t ht1 htn => (hg t htn).2 ht1⟩
  calc G.P _ ≤ G.P _ := measure_mono hsub
    _ ≤ G.P _ + G.P _ + G.P _ := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (1 / n) + ENNReal.ofReal (1 / n) + ENNReal.ofReal (1 / n) := add_le_add (add_le_add h1 h2) h3
    _ = ENNReal.ofReal (3 / n) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end Blk

end BcoDim.Anchor
