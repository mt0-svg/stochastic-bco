/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Bill.Run

/-!
# Interface: the failure potential that the run's bill reads

`FailBillSpec`: under the frame and the three machines' hypotheses of `RunSpec`, a failure potential with its values
`F0 k` at the start of stage `k`, `F1 k` after the tilt and `F2 k` after the stage, such that under every noise of
the class N3 each call's mean of the next value is at most the current one (`f0`, `f1`, `f2` of `BillHyp`), the value
after the tilt is at least `1` when the centre is not good, the value after the stage is at least `1` when the solve's
input is not good (`GoodPre` with the sign terms' budget `z_B = (c_ZB + c_sign) G/γ_a`), and the value at the start
is at most the failure probability `K p_st + 2δ + K p_v + δ_T` of `RunSpec`. BcoDim/Count/RunFail.lean proves it;
`runBill_of_fail` (RunBill.lean) reads it.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count

open Run

/-- The failure potential of the run as the bill reads it. -/
def FailBillSpec : Prop :=
  ∀ (C : CountParams) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E],
    C.toPeelParams.Valid → C.Valid →
    ∀ (St : Machine E E E) (Tm : Machine E (E × Fam E) E) (Sv : Machine E (E × Fam E × E × E) E)
      (φ Φ M : E → ℝ) (grad gradM : E → E) (fs : ℝ) (o u x0 : E),
      Measurable φ → RunFrame C Φ grad M gradM fs o u x0 → StageHyp C φ Φ fs grad M o u St →
      TiltHyp C φ gradM o Tm → SolveHyp C φ M o Sv →
      ∃ F0 F1 F2 : ℕ → RS E → ℝ≥0∞,
        (∀ k < C.K, ∀ N ∈ noiseN3, ∀ s, Inv0 C x0 o s → StepOK C x0 s → sdead s = false → sk s = k →
          ∫⁻ c, F1 k (setTilt C (s, c)) ∂(Tm.olawN N φ (tiltIn s)) ≤ F0 k s) ∧
        (∀ k < C.K, ∀ N ∈ noiseN3, ∀ t, Inv1 C x0 o t → StepOK C x0 t → sk t = k →
          ∫⁻ g, F2 k (setGh C (t, g)) ∂(St.olawN N φ (center C t)) ≤ F1 k t) ∧
        (∀ k < C.K, ∀ N ∈ noiseN3, ∀ t, Inv2 C x0 o t → StepOK C x0 t → sk t = k →
          ∫⁻ w, F0 (k + 1) (stepUpd C (t, w)) ∂(Sv.olawN N φ (solveIn t)) ≤ F2 k t) ∧
        (∀ k < C.K, ∀ t, Inv1 C x0 o t → StepOK C x0 t → sk t = k →
          ¬ Φ (center C t) - fs ≤ 2 * C.Emax * C.G → 1 ≤ F1 k t) ∧
        (∀ k < C.K, ∀ t, Inv2 C x0 o t → StepOK C x0 t → sk t = k →
          ¬ GoodPre C ((C.cZB + C.csign) * C.G / C.γa) Φ grad M gradM fs o u t → 1 ≤ F2 k t) ∧
        F0 0 (init (x0, o)) ≤ ENNReal.ofReal (C.K * C.pst + 2 * C.δc + C.K * C.pv + C.δT)

end BcoDim.Count
