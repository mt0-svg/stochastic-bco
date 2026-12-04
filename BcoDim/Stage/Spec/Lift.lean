/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Spec.BatchUla
public import BcoDim.Const.Stage

@[expose] public section

/-!
# Interface: the stage at the regime (R')

The stage of the raise to `δ = 1/18` (the stage lemma, on the calibrated stage under the noise class (N3)): the
calibrated stage of `StageSpecN`, read at the parameters `S : StageParams` of the regime (R') (`StageParams.Regime'`:
`B₀` up to `n`, no padding, no share condition) with the shares of the shares lemma as definitions (`StageParams.bF`,
`bS`, `bng`, `eNorm`, `pst`).

* `StageGood'`: the good event (S3) at the accuracies `b_F` on the far body and `b_S` on the span, `‖x̄‖ ≤ 12 R`, and
  the error's norm `‖e‖ ≤ L₀ ((π/2) n^{1/2} + t) + b_ng G/D`, which is (S2) and (S4) together
  (`e = (m(y) - x̄)/γ`, `t = (2 log(1/δ'))^{1/2}`, `L₀ = L_st`). It is a property of the stage's output, the centre,
  the span and the far body being fixed before the plays.
* `StageFrame'`: the frame of a stage with the width of the far body bounded by `w` (`StageParams.w`, the bound of the
  far body lemma) in place of the padding condition.
* `StageSpec'`: the stage's plays, its good event off a probability `p_st` for every span of dimension at most `d_S`
  and every centre with `Φ(y) - f⋆ ≤ 4G`, and its bill, under every noise of the class (N3), the machine fixed before
  the noise.
* `LemmaStage'`: in the regime (R'), one stage, chosen from the parameters alone, serves every frame.

Junk values: `S.γ⁻¹` reads `R²/G > 0` under the regime; `p_st` larger than `1` makes the good field void, which the
budget `K r² p_st ≤ pstBudget` of `Main.Point.Valid` excludes; `t` is real for `0 < δ' < 1` (in the regime).
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim.Count

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The good event of a stage at (R'): (S3) at the shares `b_F`, `b_S`, `‖x̄‖ ≤ 12 R`, and `‖e‖ ≤ e_N` ((S2) with
(S4)), for `e = (m - x̄)/γ`. -/
def StageGood' (S : StageParams) (Kout : Set E) (my : E) (V : Submodule ℝ E) (xbar : E) : Prop :=
  StageGood S.toOctParams S.bF S.bS Kout my V xbar ∧ ‖S.γ⁻¹ • (my - xbar)‖ ≤ S.eNorm

/-- The frame of a stage at (R'): the loss (convex, `(5/2) C_L n^{-1/2}`-Lipschitz, at least `ψs`) and the far body
`K_out` (holding `0`, inside `3D B₂`, bounded, of Gaussian width at most `w`). -/
structure StageFrame' (S : StageParams) (φ : E → ℝ) (ψs : ℝ) (Kout : Set E) : Prop where
  dim : Module.finrank ℝ E = S.n
  convex : ConvexOn ℝ Set.univ φ
  lip : ∀ x y, |φ x - φ y| ≤ 5 / 2 * S.CL / Real.sqrt S.n * ‖x - y‖
  lower : ∀ y, ψs ≤ φ y
  kout_zero : (0 : E) ∈ Kout
  kout_ball : Kout ⊆ Metric.closedBall 0 (3 * S.D)
  kout_bdd : Bornology.IsBounded Kout
  width : gaussianWidth Kout (ProbabilityTheory.stdGaussian E) ≤ S.w

/-- The stage hypothesis at (R') for the machine `St` under every noise of the class (N3). -/
structure StageSpec' (S : StageParams) (φ : E → ℝ) (ψs : ℝ) (Kout : Set E) (St : Machine E E E) : Prop where
  plays : St.bound ≤ stagePlaysN S.toOctParams
  good : ∀ N ∈ noiseN3, ∀ (y : E) (V : Submodule ℝ E), Module.finrank ℝ V ≤ S.dS →
    freeEnergy (smoothed φ S.s) S.ν S.γ y - ψs ≤ 4 * S.G →
    St.olawN N φ y {xbar | ¬ StageGood' S Kout (gibbsMean (smoothed φ S.s) S.ν S.γ y) V xbar} ≤
      ENNReal.ofReal S.pst
  cost : ∀ N ∈ noiseN3, ∀ y w : E, St.ecostN N φ (octBill φ ψs) y ≤
    (stagePlaysN S.toOctParams : ℝ≥0∞) *
      ENNReal.ofReal (smoothed φ S.s (y + w) - ψs + 3 / 10 * ‖w‖ ^ 2 / S.γ + S.G / (3 * S.C0))

end

/-- The stage lemma at (R'): one stage, chosen from the parameters alone, serves every frame under every noise of the
class (N3), with the shares and the failure `p_st` of the shares lemma. -/
def LemmaStage' : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (S : StageParams), S.Regime' →
    ∃ St : Machine E E E, ∀ (φ : E → ℝ) (ψs : ℝ) (Kout : Set E),
      StageFrame' S φ ψs Kout → StageSpec' S φ ψs Kout St

end BcoDim.Stage
