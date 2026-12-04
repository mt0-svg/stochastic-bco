/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.StageRange
public import BcoDim.Main.Params
public import BcoDim.Anchor.Alone
public import BcoDim.Anchor.Learner.Exists
public import BcoDim.Anchor.Learner.Reg

@[expose] public section

/-!
# The theorem from the runs at the points of the range

`RunsAt I C s P`: at the point `P` (dimension `n`, accuracy `G`), some run, fixed before the loss, returns from every
centre of excess at most `G` a point of excess above `0.46 G` with probability at most `4/5`, with a mean bill `B`
such that `G · 20 (B + 200000 m/G) ≤ C n^{26/9} log^s(2n/G)`. If it holds at every large `n`, uniformly in `G` in the
range `[exp(-n^{c₁}), n^{-4/9}]`, the middle range holds (`stageRange_of_runs`), and with the near learner and the
anchor alone the theorem at the exponent `13/9` follows (`theoremOct18_of_runs`).
-/

open MeasureTheory Real

namespace BcoDim.Main

open BcoDim.Lib.Bandit BcoDim.Exit

/-- The runs' facts at a point: failure `4/5` at `0.46 G` and a bill that the octave's price absorbs. -/
def RunsAt (CS : ℝ) (s : ℕ) (P : Point) : Prop :=
  ∃ (S : Stage P.n) (B : ℝ), 0 ≤ B ∧
    P.G * (20 * (B + 200000 * exitM P.G / P.G)) ≤ CS * (P.n : ℝ) ^ (26 / 9 : ℝ) * log (2 * P.n / P.G) ^ s ∧
    ∀ f ∈ LossB P.n, ∀ c : Euc P.n, excess f c ≤ P.G → ∀ N ∈ noiseN3,
      S.olawN N (physOracle f) c {y | excess f y ≤ 23 / 50 * P.G}ᶜ ≤ 4 / 5 ∧
      S.ecostN N (physOracle f) (physBill f) c ≤ ENNReal.ofReal B

/-- **The theorem at the exponent `13/9` from the runs**, at every large `n` uniformly in `G` in the range. -/
theorem theoremOct18_of_runs {I : Inputs} (hc1 : 0 < I.c1) (hg : (I.E.g : ℝ) = 4 / 9) {CS : ℝ} {s : ℕ}
    (h : I.Eventually (RunsAt CS s)) : TheoremOct18 := by
  obtain ⟨CA, hA⟩ := octaveBound_anchorAloneN ⟨Anchor.existsValid, Anchor.lemmaREGTN⟩
  obtain ⟨n0, hn0⟩ := h
  refine theoremOct18_of_ranges hc1 hA (stageRange_of_runs (D0 := n0) (CS := CS) (s := s)
    fun D hD0 _ G _ _ hexp hGD => ?_)
  exact hn0 D hD0 G ⟨hexp, by rw [hg]; exact hGD.le⟩

end BcoDim.Main
