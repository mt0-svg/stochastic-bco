/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Centre.Spec
public import BcoDim.Lib.Bandit.Field.Class

@[expose] public section

/-!
# Interface: the stage for random losses (Lemma "The sampler for random losses" of the paper)

The field form of `StageSpecAt` (BcoDim/Stage/Centre/Spec.lean): the plays, the good event `StageGoodAt S Λ` at every
level `Λ` of the centre and the bill, under every random oracle of a class (`StageOracleF`) in place of every noise of
the class (N3), with the failure `p^F_st = (Λ_q ι/b₃)^p + 7δ'` (`StageParams.pstF`) in place of `p_st`.

* `StageOracleF O φ ℓ`: the oracles of a stage on the frame `E` around the frame loss `φ`. The observation at every
  point has mean `φ x` and a `1/4`-subgaussian centred part (`ROracle.Centred`); two observations at one point differ
  by at most `1` (the centred observation lies in an interval of length `1`); every realisation `x ↦ O.ev θ x` is
  `ℓ`-Lipschitz. In the run `O.ev θ y = ext (L θ) (m₀ + L₁ y)` with `ext` the radial extension, `5/2`-Lipschitz for
  every loss of the class (`radialExtFacts`), so `ℓ = (5/2) ‖L₁‖ ≤ (5/2) C_L n^{-1/2}`, the constant of
  `StageFrame'.lip`. The centred observation is then `ℓ_ξ`-Lipschitz with `ℓ_ξ = 5 C_L n^{-1/2}` (`StageParams.lξ`),
  which is what the calibration reads.
* The calibration (the Gaussian Poincaré inequality and Hoeffding's inequality over the blocks): the variance factor
  `X̄` of a step has `1 - c_b ≤ E X̄ ≤ 1` with the bias `c_b = (ℓ_ξ s)²/2` (`calBias`), `E (X̄ - 1)² ≤ μ_Y`
  (`muY = 1/(32 B₀) + c_b²`) and deviations above `t = (log(4b/δ')/(16 B₀))^{1/2}` (`calDev`) with probability at
  most `δ'/(2b)` a step, `b` the burn-in steps; `τ = t + c_b` (`calTau`).
* Item 4 pathwise (Lemma "Item 4 for random losses"): off `4δ'`, `(D/(γG)) ‖x̄̃ - x̄̂‖ ≤ ratio₄ b₄` with
  `ratio₄² = (B₀/(8n)) (24 n μ_Y + (3/8) n L/b + 16 τ² L/b + 32 T_B τ² L/b)`, `L = log(1/δ')` (`ratio4sq`). The
  constants are those of the proof with `1 - (1 - a')² ≥ a'` and `e^x ≤ 1 + 2x` on `[0, 1]` (Lemma "Item 4 for random losses" of the
  paper has `10.575, 0.1923, 8.205, 4.208` with `1.95 a'` and `e - 1`). At the PS point `ratio₄ → (3/32)^{1/2} ≤ 0.31`.
* `RegimeF S`: the regime additions of a field stage, `ratio₄² ≤ 1` (so item 4 enters `b_ng` at `b₄`); the rest of
  (R') is `StageParams.Regime'`. Item 3 reads the record's constants (`item3Fail`, the moment bound of one pair
  through the Lipschitz realisations), and the bill's measurement factor `1 + 2^{1/2}/(8 n^{1/2}) ≤ 7/6` holds at
  `n ≥ 4`, so neither adds a condition.
* `StageSpecAtF`: the plays, the good event off `p^F_st` at every level, and the bill of `StageSpecAt`, against every
  oracle of `StageOracleF O φ ((5/2) C_L n^{-1/2})`. A calibration play at `c + x + s W'` is billed
  `φ(c + x + s W') - ψ⋆`, of mean `f̂(c + x) - ψ⋆` over `W'`, the mean bill of a stage play; so the bill has the form of
  `StageSpecAt`.
* `LemmaStageAtF`: in the regime (R') with `RegimeF`, one stage, chosen from the parameters alone, serves every frame
  at every level against every oracle of the class.

The count reads the stage only through `good` and `cost` (BcoDim/PMain/BridgeStage.lean), so the sampler's other
conclusions are not stated.

Junk values: `√n` and `log` read `n ≥ 4`, `0 < δ' < 1` and `b ≥ 1` under (R'); at `n = 0` the Lipschitz constant
`(5/2) C_L/√n` reads `0`, and the divisions by `b`, `B₀`, `n` read `0` at `0`.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit Real

namespace BcoDim.StageParams

variable (S : StageParams)

/-- The failure of a field stage, `p^F_st = (Λ_q ι/b₃)^p + 7δ'`: item 3 by Markov at the moment `p`, the four events
of Lemma "Item 4 for random losses" and the three tails of Lemma "Item 6". -/
noncomputable def pstF : ℝ := S.item3Fail + 7 * S.δ'

/-- The Lipschitz constant of every realisation of the centred observation, `ℓ_ξ = 5 C_L n^{-1/2}`: that of the
observation plus that of the frame loss. -/
noncomputable def lξ : ℝ := 5 * S.CL / √(S.n : ℝ)

/-- The bias of the calibration, `c_b = (ℓ_ξ s)²/2`: `1 - c_b ≤ E X̄ ≤ 1` (the Gaussian Poincaré inequality). -/
noncomputable def calBias : ℝ := (S.lξ * S.s) ^ 2 / 2

/-- The bound on `E (X̄ - 1)²`, `μ_Y = 1/(32 B₀) + c_b²`. -/
noncomputable def muY : ℝ := 1 / (32 * S.B0) + S.calBias ^ 2

/-- `L = log(1/δ')`. -/
noncomputable def logInvδ : ℝ := log (1 / S.δ')

/-- The deviation threshold of the calibration, `t = (log(4b/δ')/(16 B₀))^{1/2}`, `b` the burn-in steps: the `2b`
steps deviate by more than `t` with probability at most `4b e^{-16 B₀ t²} = δ'`. -/
noncomputable def calDev : ℝ := √(log (4 * S.burn / S.δ') / (16 * S.B0))

/-- `τ = t + c_b`: off the deviation event, `|X̄ - 1| ≤ τ` at every step. -/
noncomputable def calTau : ℝ := S.calDev + S.calBias

/-- The square of the ratio of item 4 to `b₄` (Lemma "Item 4 for random losses"):
`(B₀/(8n)) (24 n μ_Y + (3/8) n L/b + 16 τ² L/b + 32 T_B τ² L/b)`. -/
noncomputable def ratio4sq : ℝ :=
  S.B0 / (8 * S.n) * (24 * S.n * S.muY + 3 / 8 * S.n * S.logInvδ / S.burn +
    16 * S.calTau ^ 2 * S.logInvδ / S.burn + 32 * S.TB * S.calTau ^ 2 * S.logInvδ / S.burn)

/-- The regime additions of a field stage: item 4 pathwise at most `b₄`. -/
structure RegimeF : Prop where
  ratio4 : S.ratio4sq ≤ 1

end BcoDim.StageParams

namespace BcoDim.Stage

open BcoDim.Count

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The oracles of a field stage around the frame loss `φ`: centred at `φ` with proxy `1/4`, two observations at one
point within `1` of each other, every realisation `ℓ`-Lipschitz. -/
structure StageOracleF (O : ROracle E) (φ : E → ℝ) (ℓ : ℝ) : Prop where
  centred : O.Centred φ (1 / 4)
  range : ∀ (x : E) (θ θ' : O.Θ), |O.ev θ x - O.ev θ' x| ≤ 1
  lip : ∀ (θ : O.Θ) (x x' : E), |O.ev θ x - O.ev θ x'| ≤ ℓ * ‖x - x'‖

/-- The field stage hypothesis at (R') at every level of the centre, for the machine `St` against every oracle of
`StageOracleF` at `ℓ = (5/2) C_L n^{-1/2}`: the plays and the bill of `StageSpecAt`, and the good event at the shares
of the level `Λ` off `p^F_st` for every span of dimension at most `d_S` and every centre with `Φ(y) - ψs ≤ ΛG`. -/
structure StageSpecAtF (S : StageParams) (φ : E → ℝ) (ψs : ℝ) (Kout : Set E) (St : Machine E E E) : Prop where
  plays : St.bound ≤ stagePlaysN S.toOctParams
  good : ∀ O : ROracle E, StageOracleF O φ (5 / 2 * S.CL / √(S.n : ℝ)) → ∀ (Λ : ℝ) (y : E) (V : Submodule ℝ E),
    Module.finrank ℝ V ≤ S.dS → freeEnergy (smoothed φ S.s) S.ν S.γ y - ψs ≤ Λ * S.G →
    St.olawF O y {xbar | ¬ StageGoodAt S Λ Kout (gibbsMean (smoothed φ S.s) S.ν S.γ y) V xbar} ≤
      ENNReal.ofReal S.pstF
  cost : ∀ O : ROracle E, StageOracleF O φ (5 / 2 * S.CL / √(S.n : ℝ)) → ∀ y w : E,
    St.ecostF O (octBill φ ψs) y ≤ (stagePlaysN S.toOctParams : ℝ≥0∞) *
      ENNReal.ofReal (smoothed φ S.s (y + w) - ψs + 3 / 10 * ‖w‖ ^ 2 / S.γ + S.G / (3 * S.C0))

end

/-- The field stage lemma at (R') at every level of the centre: in the regime (R') with the field additions, one
stage, chosen from the parameters alone, serves every frame against every oracle of the field class, with the shares of
the level `Λ` and the failure `p^F_st`. -/
def LemmaStageAtF : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (S : StageParams), S.Regime' → S.RegimeF →
    ∃ St : Machine E E E, ∀ (φ : E → ℝ) (ψs : ℝ) (Kout : Set E),
      StageFrame' S φ ψs Kout → StageSpecAtF S φ ψs Kout St

end BcoDim.Stage
