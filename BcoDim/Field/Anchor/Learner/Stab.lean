/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.Stab
public import BcoDim.Field.Anchor.Learner.StabC
public import BcoDim.Field.Anchor.Learner.StabTr

@[expose] public section

/-!
# The stability lemma under a field noise

`Blk.measure_not_stabRun_le` of `BcoDim/Anchor/Learner/Stab.lean` on a setting under a field noise: the run is stable
up to `n` except with probability at most `3/n`, from the three bad events of `StabC`, `StabTr` and `StabNet` under
a field noise (`Blk.measure_badRead_leF`, `Blk.measure_badTrace_leF`, `Blk.measure_badNet_leF`). The induction
(`Blk.gateR_of_goodF`) is pathwise and is that of the N3 file.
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

/-- **The induction of the stability lemma**: off the three bad events, the gate holds at every `T ≤ n`. -/
theorem gateR_of_goodF {φ : Euc d → ℝ} (hφ : LipschitzWith 1 φ) {σ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    (G : LGSettingF d Ω) (ω : Ω)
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
theorem measure_not_stabRun_leF (hCF : CloudFacts) (hBB : BiasBF) (hRM : RunMeasF) {φ : Euc d → ℝ}
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) :
    G.P {ω | ¬ StabRun (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω)} ≤ ENNReal.ofReal (3 / n) := by
  have h1 := measure_badRead_leF hb hRM hφL hσ0 hσ1 G
  have h2 := measure_badTrace_leF hb hCF hBB hRM hφc hφL hσ0 hσ1 G
  have h3 := measure_badNet_leF hb hCF hBB hRM hφc hφL hσ0 hσ1 G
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
    have hg := gateR_of_goodF hb hφL G ω hC hT hN n le_rfl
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
