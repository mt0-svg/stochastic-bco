/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Ranges
public import BcoDim.Exit.Basic

@[expose] public section

/-!
# The middle range from the runs, through the exit

If at every `D ≥ D₀` and every `G` of the middle range a run, fixed before the loss, returns from every centre of
excess at most `G` a point of excess above `0.46 G` with probability at most `4/5` and has a mean bill at most `B`,
the exit (twenty runs and the screened comparisons) meets the octave task with mean bill at most
`20 (B + 200000 m/G)`; when `G` times this is at most `C D^{26/9} log^s(2D/G)`, so is the octave price
(`stageRange_of_runs`).
-/

open MeasureTheory Real

namespace BcoDim

open BcoDim.Lib.Bandit BcoDim.Exit

theorem three_quarters_eq' : (3 / 4 : ENNReal) = 1 - 1 / 4 :=
  ENNReal.eq_sub_of_add_eq (ENNReal.div_ne_top (by norm_num) (by norm_num))
    (by rw [ENNReal.div_add_div_same, show (3 : ENNReal) + 1 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)])

/-- **The middle range from the runs.** -/
theorem stageRange_of_runs {c1 : ℝ} {D0 : ℕ} {CS : ℝ} {s : ℕ}
    (hrun : ∀ D : ℕ, D0 ≤ D → 1 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → exp (-(D : ℝ) ^ c1) ≤ G →
      G < (D : ℝ) ^ (-(4 / 9 : ℝ)) → ∃ (S : Stage D) (B : ℝ), 0 ≤ B ∧
        G * (20 * (B + 200000 * exitM G / G)) ≤ CS * (D : ℝ) ^ (26 / 9 : ℝ) * log (2 * D / G) ^ s ∧
        ∀ f ∈ LossB D, ∀ c : Euc D, excess f c ≤ G → ∀ N ∈ noiseN3,
          S.olawN N (physOracle f) c {y | excess f y ≤ 23 / 50 * G}ᶜ ≤ 4 / 5 ∧
          S.ecostN N (physOracle f) (physBill f) c ≤ ENNReal.ofReal B) :
    StageRangeBound18 c1 D0 CS s := by
  intro D hD0 hD1 G hG hG1 hexp hGD
  obtain ⟨S, B, hB0, hbill, hS⟩ := hrun D hD0 hD1 G hG hG1 hexp hGD
  have hcost : ∀ f ∈ LossB D, ∀ N ∈ noiseN3, ∀ c : Euc D, excess f c ≤ G →
      (exitStage S G).ecostN N (physOracle f) (physBill f) c ≤
          ENNReal.ofReal (20 * (B + 200000 * exitM G / G)) ∧
        (exitStage S G).olawN N (physOracle f) c {y | excess f y ≤ G / 2}ᶜ ≤ 1 / 4 := by
    intro f hf N hN c hc
    obtain ⟨hec, hol⟩ := exitStage_spec hG hG1 hf hc (fun N' hN' => (hS f hf c hc N' hN').1)
      (fun N' hN' => (hS f hf c hc N' hN').2) hN
    refine ⟨hec.trans (le_of_eq ?_), hol⟩
    have hE : 0 ≤ 200000 * (exitM G : ℝ) / G := by positivity
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add hB0 hE, ENNReal.ofReal_ofNat]
  have hsucc : OctaveSucceedsN D G (exitStage S G) := by
    intro f hf N hN c hc
    have hA : MeasurableSet {y : Euc D | excess f y ≤ G / 2} :=
      measurableSet_le (measurable_excess hf) measurable_const
    have h := (hcost f hf N hN c hc).2
    rw [prob_compl_eq_one_sub hA, tsub_le_iff_right] at h
    rw [three_quarters_eq', tsub_le_iff_left]
    exact h
  calc octavePriceN D G ≤ stagePriceN D G (exitStage S G) := by
        unfold octavePriceN
        exact iInf₂_le _ hsucc
    _ ≤ ENNReal.ofReal (CS * (D : ℝ) ^ (26 / 9 : ℝ) * log (2 * D / G) ^ s) := by
        unfold stagePriceN
        refine iSup₂_le fun f hf => iSup₂_le fun N hN => iSup₂_le fun c hc => ?_
        refine (mul_le_mul_of_nonneg_left (hcost f hf N hN c hc).1 zero_le).trans ?_
        rw [← ENNReal.ofReal_mul hG.le]
        exact ENNReal.ofReal_le_ofReal hbill

end BcoDim
