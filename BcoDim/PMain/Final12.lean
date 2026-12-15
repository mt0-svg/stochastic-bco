/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.TopAt
public import BcoDim.PMain.Params.Defs
public import BcoDim.PMain.TheoremOf

/-!
# The theorem at the exponent `17/12` from its parts

`runAt12_of_point`: at the point `psPointAt D G`, the run of the octave by route PS (`topPS_at`, with link 1 at
`kStar` and the width's power `6`) gives `RunAt12 CS s D G` when the point is valid, its failure `topFail12` is at most
`4/5` and its bill `topBill12` is nonnegative with `G topBill12 ≤ CS D^{17/6} log^s(2D/G)` (a centre of excess at most
`G` is such a centre for a minimiser of `f` on the ball, and the failure set at `0.46 G` is the complement of
`{excess ≤ 0.46 G}`, as in the 1/18 `eventually_runAt`). `theoremOct12_of_parts`: with the count (`RunSpecPS`), the
solve (`PSSolveSpec`) and the three facts at every large `D` uniformly in `G` in the middle range, `TheoremOct12`.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

open BcoDim.Lib.Bandit

/-- **The run's facts at the point `(D, G)`.** -/
theorem runAt12_of_point {D : ℕ} {G CS : ℝ} {s : ℕ} (hRun : PRun.RunSpecPS) (hSolve : Persp.PSSolveSpec)
    (hV : (psPointAt D G).Valid) (hF : (psPointAt D G).topFail12 ≤ 4 / 5) (hB0 : 0 ≤ (psPointAt D G).topBill12)
    (hB : G * (psPointAt D G).topBill12 ≤ CS * (D : ℝ) ^ (17 / 6 : ℝ) * log (2 * D / G) ^ s) :
    RunAt12 CS s D G := by
  obtain ⟨S, hS⟩ := topPS_at (psPointAt D G) hV (psPointAt.link1N D G) hRun hSolve
  refine ⟨S, (psPointAt D G).topBill12, hB0, hB, fun f hf c hc N hN => ?_⟩
  obtain ⟨xo, hxo, hfxo⟩ := LossB.exists_minimizer hf
  have hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x := by
    intro x hx
    rw [hfxo]
    exact LossB.minB_le hf hx
  have hc' : f (retr c) ≤ f xo + G := by
    have : excess f c = f (retr c) - minB f := rfl
    rw [hfxo]
    linarith
  obtain ⟨hfail, hbill⟩ := hS f hf xo hxo hmin c hc' N hN
  refine ⟨?_, hbill⟩
  have hset : {y | excess f y ≤ 23 / 50 * G}ᶜ = {y | 23 / 50 * G < excess f y} := by
    ext y
    simp [not_le]
  rw [hset]
  refine hfail.trans ((ENNReal.ofReal_le_ofReal hF).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- **The theorem at the exponent `17/12` from its parts.** -/
theorem theoremOct12_of_parts {CS : ℝ} {s : ℕ} (hRun : PRun.RunSpecPS) (hSolve : Persp.PSSolveSpec)
    (hV : Eventually12 fun D G => (psPointAt D G).Valid)
    (hF : Eventually12 fun D G => (psPointAt D G).topFail12 ≤ 4 / 5)
    (hB : Eventually12 fun D G => 0 ≤ (psPointAt D G).topBill12 ∧
      G * (psPointAt D G).topBill12 ≤ CS * (D : ℝ) ^ (17 / 6 : ℝ) * log (2 * D / G) ^ s) :
    TheoremOct12 :=
  theoremOct12_of_eventually (((hV.and hF).and hB).mono fun _ _ h =>
    runAt12_of_point hRun hSolve h.1.1 h.1.2 h.2.1 h.2.2)

end BcoDim.PMain
