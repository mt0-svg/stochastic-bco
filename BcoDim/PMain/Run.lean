/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Ranges
public import BcoDim.Anchor.Alone
public import BcoDim.Anchor.Learner.Exists
public import BcoDim.Anchor.Learner.Reg

/-!
# The theorem at the exponent `17/12` from a run of the middle range

`RunAt12 C s D G`: a stage of the octave of `G` in dimension `D`, fixed before the loss, which from every centre of
excess at most `G` reaches excess at most `0.46 G` with probability at least `1/5`, with a mean bill `B` such that
`G B ≤ C D^{17/6} log^s(2D/G)`. At every large `D`, uniformly in `G` in `[exp(-D^{c₁}), D^{-5/12})`, it gives the
middle range (`stageRange12_of_run`, as `stageRange_of_run` at the exponents `17/6` and `5/12`), and with the near
learner and the anchor alone the theorem at the exponent `17/12` (`theoremOct12_of_run`).
-/

@[expose] public section

open MeasureTheory Real

namespace BcoDim.PMain

open BcoDim.Lib.Bandit

/-- The run's facts at `(D, G)`: failure at most `4/5` at `0.46 G` and a bill that the octave's price absorbs. -/
def RunAt12 (CS : ℝ) (s : ℕ) (D : ℕ) (G : ℝ) : Prop :=
  ∃ (S : Stage D) (B : ℝ), 0 ≤ B ∧ G * B ≤ CS * (D : ℝ) ^ (17 / 6 : ℝ) * log (2 * D / G) ^ s ∧
    ∀ f ∈ LossB D, ∀ c : Euc D, excess f c ≤ G → ∀ N ∈ noiseN3,
      S.olawN N (physOracle f) c {y | excess f y ≤ 23 / 50 * G}ᶜ ≤ 4 / 5 ∧
      S.ecostN N (physOracle f) (physBill f) c ≤ ENNReal.ofReal B

/-- **The middle range at the exponent `17/12` from the run.** -/
theorem stageRange12_of_run {c1 : ℝ} {D0 : ℕ} {CS : ℝ} {s : ℕ}
    (hrun : ∀ D : ℕ, D0 ≤ D → 1 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → exp (-(D : ℝ) ^ c1) ≤ G →
      G < (D : ℝ) ^ (-(5 / 12 : ℝ)) → RunAt12 CS s D G) :
    StageRangeBound12 c1 D0 CS s := by
  intro D hD0 hD1 G hG hG1 hexp hGD
  obtain ⟨S, B, hB0, hbill, hS⟩ := hrun D hD0 hD1 G hG hG1 hexp hGD
  have hsucc : OctaveSucceedsN D G S := by
    intro f hf N hN c hc
    have hA : MeasurableSet {y : Euc D | excess f y ≤ 23 / 50 * G} :=
      measurableSet_le (measurable_excess hf) measurable_const
    have hsub : {y : Euc D | excess f y ≤ 23 / 50 * G} ⊆ {y | excess f y ≤ G / 2} := fun y hy => by
      simp only [Set.mem_ofPred_eq] at hy ⊢
      linarith
    have h := (hS f hf c hc N hN).1
    rw [prob_compl_eq_one_sub hA, tsub_le_iff_right] at h
    have e : (1 / 5 : ENNReal) = 1 - 4 / 5 :=
      ENNReal.eq_sub_of_add_eq (ENNReal.div_ne_top (by norm_num) (by norm_num))
        (by rw [ENNReal.div_add_div_same, show (1 : ENNReal) + 4 = 5 by norm_num,
          ENNReal.div_self (by norm_num) (by norm_num)])
    refine le_trans ?_ (measure_mono hsub)
    rw [e, tsub_le_iff_left]
    exact h
  calc octavePriceN D G ≤ stagePriceN D G S := by
        unfold octavePriceN
        exact iInf₂_le _ hsucc
    _ ≤ ENNReal.ofReal (CS * (D : ℝ) ^ (17 / 6 : ℝ) * log (2 * D / G) ^ s) := by
        unfold stagePriceN
        refine iSup₂_le fun f hf => iSup₂_le fun N hN => iSup₂_le fun c hc => ?_
        refine (mul_le_mul_of_nonneg_left (hS f hf c hc N hN).2 zero_le).trans ?_
        rw [← ENNReal.ofReal_mul hG.le]
        exact ENNReal.ofReal_le_ofReal hbill

/-- **The theorem at the exponent `17/12` from the run**, at every large `D` uniformly in `G` in the middle range. -/
theorem theoremOct12_of_run {c1 : ℝ} (hc1 : 0 < c1) {D0 : ℕ} {CS : ℝ} {s : ℕ}
    (hrun : ∀ D : ℕ, D0 ≤ D → 1 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → exp (-(D : ℝ) ^ c1) ≤ G →
      G < (D : ℝ) ^ (-(5 / 12 : ℝ)) → RunAt12 CS s D G) :
    TheoremOct12 := by
  obtain ⟨CA, hA⟩ := octaveBound_anchorAloneN ⟨Anchor.existsValid, Anchor.lemmaREGTN⟩
  exact theoremOct12_of_ranges CA CS c1 8 s D0 hc1 hA (stageRange12_of_run hrun)

end BcoDim.PMain
