/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Spec.Lift

@[expose] public section

/-!
# Interface: the stage at (R') with the centre at a general level

The stage of `StageSpec'` (BcoDim/Stage/Spec/Lift.lean) asks the centre `y` for `Φ(y) - ψs ≤ 4G`, with
`Φ = freeEnergy (smoothed φ s) ν γ`. Here the level `4` is a parameter `Λ`: at `Φ(y) - ψs ≤ ΛG` the Gibbs mean has
`‖m‖² ≤ 2γ(Φ(y) - ψs) ≤ 2ΛR²` (as `γG = R²`), and the level enters the good event only through the burn-in of item 5,
whose initial distance `E_μ ‖x‖ ≤ (R²/(2C₀))^{1/2} + ‖m‖ + W₂` becomes `(R²/(2C₀))^{1/2} + (2Λ)^{1/2} R + W₂`.

* `StageParams.bbuAt Λ`: the burn-in share at the level `Λ`,
  `(D/(γG)) e^{-M} ((R²/(2C₀))^{1/2} + (2Λ)^{1/2} R + W₂)`; `bngAt`, `bFAt`, `bSAt`, `eNormAt` are `bng`, `bF`, `bS`,
  `eNorm` with `bbuAt Λ` in place of `bbu`. Items 3, 4, 5 (its stationary part) and 6 do not read the centre's level,
  and `p_st` does not change.
* `StageGoodAt S Λ`: the good event at these shares: (S3) on the far body and on the span, and the error's norm
  (S2) with (S4). The third bullet of (S3), `‖x̄‖ ≤ 12 R`, is left out: its proof reads `‖m‖ ≤ 3R` with
  `3 + b_ng + b_norm ≤ 12`, which fails at a large level; at a level `Λ` the error's norm gives
  `‖x̄‖ ≤ ‖m‖ + γ e_N(Λ) ≤ (2Λ)^{1/2} R + γ e_N(Λ)`.
* `StageSpecAt`: the plays and the bill of `StageSpec'`, and the good event off `p_st` at every level `Λ`, for every
  centre with `Φ(y) - ψs ≤ ΛG`.
* `LemmaStageAt`: in the regime (R'), one stage, chosen from the parameters alone, serves every frame at every level.

Junk values: at `Λ < 0` the hypothesis `Φ(y) - ψs ≤ ΛG` is void (`Φ ≥ ψs`), and `√(2Λ)` reads `0`.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit Real

namespace BcoDim.StageParams

variable (S : StageParams)

/-- The share of the burn-in at the level `Λ` of the centre, `(D/(γG)) e^{-M} ((R²/(2C₀))^{1/2} + (2Λ)^{1/2} R + W₂)`.
-/
noncomputable def bbuAt (Λ : ℝ) : ℝ :=
  S.unitInv * (exp (-(S.M : ℝ)) * (√(S.R ^ 2 / (2 * S.C0)) + √(2 * Λ) * S.R + √S.W2sq))

/-- The part of the error that is not Gaussian at the level `Λ`, `b₃ + b₄ + b₅ + b_bu(Λ)`. -/
noncomputable def bngAt (Λ : ℝ) : ℝ := S.b3 + S.b4 + S.b5 + S.bbuAt Λ

/-- The share on the far body at the level `Λ`, `b_Lip + 3 b_ng(Λ)`. -/
noncomputable def bFAt (Λ : ℝ) : ℝ := S.bLip + 3 * S.bngAt Λ

/-- The share on the span at the level `Λ`, `D L₀ ((π/2) d_S^{1/2} + t)/G + b_ng(Λ)`. -/
noncomputable def bSAt (Λ : ℝ) : ℝ := S.D * S.L0 * (π / 2 * √(S.dS : ℝ) + S.tail) / S.G + S.bngAt Λ

/-- The bound of the error in norm at the level `Λ`, `L₀ ((π/2) n^{1/2} + t) + b_ng(Λ) G/D`. -/
noncomputable def eNormAt (Λ : ℝ) : ℝ := S.L0 * (π / 2 * √(S.n : ℝ) + S.tail) + S.bngAt Λ * S.G / S.D

end BcoDim.StageParams

namespace BcoDim.Stage

open BcoDim.Count

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The good event of a stage at (R') at the level `Λ` of the centre, for `e = (m - x̄)/γ`: `|⟪e, p⟫| ≤ b_F(Λ) G` on
`K_out`, `D ‖Π_V e‖ ≤ b_S(Λ) G` and `‖e‖ ≤ e_N(Λ)`. No bound on `‖x̄‖`. -/
def StageGoodAt (S : StageParams) (Λ : ℝ) (Kout : Set E) (my : E) (V : Submodule ℝ E) (xbar : E) : Prop :=
  (∀ p ∈ Kout, |⟪S.γ⁻¹ • (my - xbar), p⟫| ≤ S.bFAt Λ * S.G) ∧
    S.D * ‖V.starProjection (S.γ⁻¹ • (my - xbar))‖ ≤ S.bSAt Λ * S.G ∧
    ‖S.γ⁻¹ • (my - xbar)‖ ≤ S.eNormAt Λ

/-- The stage hypothesis at (R') at every level of the centre, for the machine `St` under every noise of the class
(N3): the plays and the bill of `StageSpec'`, and the good event at the shares of the level `Λ` off `p_st` for every
span of dimension at most `d_S` and every centre with `Φ(y) - ψs ≤ ΛG`. -/
structure StageSpecAt (S : StageParams) (φ : E → ℝ) (ψs : ℝ) (Kout : Set E) (St : Machine E E E) : Prop where
  plays : St.bound ≤ stagePlaysN S.toOctParams
  good : ∀ N ∈ noiseN3, ∀ (Λ : ℝ) (y : E) (V : Submodule ℝ E), Module.finrank ℝ V ≤ S.dS →
    freeEnergy (smoothed φ S.s) S.ν S.γ y - ψs ≤ Λ * S.G →
    St.olawN N φ y {xbar | ¬ StageGoodAt S Λ Kout (gibbsMean (smoothed φ S.s) S.ν S.γ y) V xbar} ≤
      ENNReal.ofReal S.pst
  cost : ∀ N ∈ noiseN3, ∀ y w : E, St.ecostN N φ (octBill φ ψs) y ≤
    (stagePlaysN S.toOctParams : ℝ≥0∞) *
      ENNReal.ofReal (smoothed φ S.s (y + w) - ψs + 3 / 10 * ‖w‖ ^ 2 / S.γ + S.G / (3 * S.C0))

end

/-- The stage lemma at (R') at every level of the centre: one stage, chosen from the parameters alone, serves every
frame under every noise of the class (N3), with the shares of the level `Λ` and the failure `p_st`. -/
def LemmaStageAt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (S : StageParams), S.Regime' →
    ∃ St : Machine E E E, ∀ (φ : E → ℝ) (ψs : ℝ) (Kout : Set E),
      StageFrame' S φ ψs Kout → StageSpecAt S φ ψs Kout St

end BcoDim.Stage
