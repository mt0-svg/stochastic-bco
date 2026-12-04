/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Assembly
public import BcoDim.Main.Top.BillDef
public import BcoDim.Main.Asymp

@[expose] public section

/-!
# The runs' facts at every large `n`

If at every large `n` some run, fixed before the loss, fails at `0.46 G` with probability at most `topFail P` and
bills at most `topBill P` from every centre `c` with `f(retr c) ≤ f(x°) + G`, and if `topFail P ≤ 4/5`,
`topBill P ≥ 0` and `G · 20 (topBill P + 200000 m/G) ≤ C n^{26/9} log^s(2n/G)` at every large `n`, then `RunsAt C s`
holds at every large `n` (`eventually_runsAt`): a centre of excess at most `G` is such a centre for a minimiser `x°`
of `f` on the ball, and the failure set at `0.46 G` is the complement of `{excess ≤ 0.46 G}`.
-/

open MeasureTheory Real

namespace BcoDim.Main

open BcoDim.Lib.Bandit BcoDim.Exit

/-- The run's facts at a point, at the failure `topFail P` and the bill `topBill P`. -/
def TopAt (P : Point) : Prop :=
  ∃ S : Stage P.n, ∀ f ∈ LossB P.n, ∀ xo ∈ Metric.closedBall (0 : Euc P.n) 1,
    (∀ x ∈ Metric.closedBall (0 : Euc P.n) 1, f xo ≤ f x) → ∀ c : Euc P.n, f (retr c) ≤ f xo + P.G →
    ∀ N ∈ noiseN3,
      S.olawN N (physOracle f) c {y | 23 / 50 * P.G < excess f y} ≤ ENNReal.ofReal (topFail P) ∧
      S.ecostN N (physOracle f) (physBill f) c ≤ ENNReal.ofReal (topBill P)

/-- **The runs' facts at every large `n`.** -/
theorem eventually_runsAt {I : Inputs} {CS : ℝ} {s : ℕ} (hAt : I.Eventually TopAt)
    (hF : I.Eventually fun P => topFail P ≤ 4 / 5) (hB0 : I.Eventually fun P => 0 ≤ topBill P)
    (hB : I.Eventually fun P => P.G * (20 * (topBill P + 200000 * exitM P.G / P.G)) ≤
      CS * (P.n : ℝ) ^ (26 / 9 : ℝ) * log (2 * P.n / P.G) ^ s) :
    I.Eventually (RunsAt CS s) := by
  refine (((hAt.and hF).and hB0).and hB).mono ?_
  rintro P ⟨⟨⟨⟨S, hS⟩, hFP⟩, hB0P⟩, hBP⟩
  refine ⟨S, topBill P, hB0P, hBP, fun f hf c hc N hN => ?_⟩
  obtain ⟨xo, hxo, hfxo⟩ := LossB.exists_minimizer hf
  have hmin : ∀ x ∈ Metric.closedBall (0 : Euc P.n) 1, f xo ≤ f x := by
    intro x hx
    rw [hfxo]
    exact LossB.minB_le hf hx
  have hc' : f (retr c) ≤ f xo + P.G := by
    have : excess f c = f (retr c) - minB f := rfl
    rw [hfxo]
    linarith
  obtain ⟨hfail, hbill⟩ := hS f hf xo hxo hmin c hc' N hN
  refine ⟨?_, hbill⟩
  have hset : {y | excess f y ≤ 23 / 50 * P.G}ᶜ = {y | 23 / 50 * P.G < excess f y} := by
    ext y
    simp [not_le]
  rw [hset]
  refine hfail.trans ((ENNReal.ofReal_le_ofReal hFP).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

end BcoDim.Main
