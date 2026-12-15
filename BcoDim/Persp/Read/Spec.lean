/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Read

/-!
# Sub-statements of Lemma "One read" (the screened read)

The pieces of `PSReadSpec` (BcoDim/Persp/Spec/Read.lean; Lemma F.6 of the paper), each a closed `Prop`:

* `ChiTailSpec`: Laurent and Massart's chi-square tail, `P(|W|² ≥ d + 2(dt)^{1/2} + 2t) ≤ e^{-t}` (Ann. Statist. 28
  (2000), Lemma 1), one Chernoff step from the chi-square moment generating function.
* `DirTailSpec`: the Gaussian tail along a vector of norm at most one, `P(|⟪W, u⟫| ≥ (2t)^{1/2}) ≤ 2 e^{-t}`.
* `NoiseTailSpec`: the tails of the difference and of the mean of two independent `1`-subgaussian noises,
  `P(|ζ₊ - ζ₋| ≥ 2 t^{1/2}) ≤ 2 e^{-t}` and `P(|ζ₊ + ζ₋|/2 ≥ t^{1/2}) ≤ 2 e^{-t}`.
* `RawValueSpec`, `RawGradSpec`: the raw read at a frame point `y` of an `L`-Lipschitz oracle under the step's law: the
  mean read `½(Y₊ + Y₋)` has mean `F_{1/2}(y)` and second moment about it at most `L²/4 + 1/2` (the variance of the
  `L/2`-Lipschitz mean of the antithetic pair, by the sub-Gaussian concentration of a Lipschitz function, and the
  noise's); the weighted difference `(Y₊ - Y₋) W` has mean `steinGrad φ (1/2) y` (the symmetry `W ↦ -W`), and every
  direction `u` has `E[((Y₊ - Y₋) ⟪W, u⟫)²] ≤ (3 e L² + 2) |u|²` (the centred `L`-Lipschitz antithetic difference
  against the Gaussian fourth moment, and the noise difference of second moment at most `2`).
* `LevelSpec`: under (S1) to (S7) at a point of the cut, `|M(w) - B| ≤ H_M` and `|B| ≤ (1 + γ_max h)/h + β_B`.
* `PointSpec`: the almost sure bounds of the screened read (Lemma "One read" (d)), from `|B| ≤ (1 + γ_max h)/h + β_B`.
* `ScreenSpec`: the screen of a read at a point of the cut is measurable and fails with probability at most `δ_tr`
  (Lemma "One read" (c); the count is `1 + 2 + 2 + 2 + 2 = 9 ≤ 17` tails `e^{-t}`).

The observations of a read at the frame point `y` from the step's input `ξ = (W, ζ₊, ζ₋)` are `obsP φ y ξ =
φ(y + W/2) + ζ₊` and `obsM φ y ξ = φ(y - W/2) + ζ₋`, so that `psRead P φ f s w ξ = psReadObs P f s w ξ.1
(obsP φ (R w) ξ) (obsM φ (R w) ξ)`.

Junk values: `√` of a negative number is `0`, read only at `t ≥ 0`; `psReadObs` divides by `h > 0` under `Valid`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp.ReadAux

section Defs

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The observation of the play `y + W/2`: `φ(y + W/2) + ζ₊`. -/
noncomputable def obsP (φ : E → ℝ) (y : E) (ξ : E × ℝ × ℝ) : ℝ := φ (y + (1 / 2 : ℝ) • ξ.1) + ξ.2.1

/-- The observation of the play `y - W/2`: `φ(y - W/2) + ζ₋`. -/
noncomputable def obsM (φ : E → ℝ) (y : E) (ξ : E × ℝ × ℝ) : ℝ := φ (y - (1 / 2 : ℝ) • ξ.1) + ξ.2.2

end Defs

/-- Laurent and Massart's chi-square tail: `P(|W|² ≥ n + 2(nt)^{1/2} + 2t) ≤ e^{-t}` for `t ≥ 0`, `n = dim E ≥ 1`. -/
def ChiTailSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (t : ℝ), 0 ≤ t → 0 < Module.finrank ℝ E →
    (stdGaussian E).real {W : E | (Module.finrank ℝ E : ℝ) + 2 * √((Module.finrank ℝ E : ℝ) * t) + 2 * t ≤
      ‖W‖ ^ 2} ≤ Real.exp (-t)

/-- The Gaussian tail along a vector of norm at most one: `P(|⟪W, u⟫| ≥ (2t)^{1/2}) ≤ 2 e^{-t}`. -/
def DirTailSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (u : E) (t : ℝ), ‖u‖ ≤ 1 → 0 ≤ t →
    (stdGaussian E).real {W : E | √(2 * t) ≤ |⟪W, u⟫|} ≤ 2 * Real.exp (-t)

/-- The tails of the difference and of the mean of two independent `1`-subgaussian noises. -/
def NoiseTailSpec : Prop :=
  ∀ (ν ν' : ProbabilityMeasure ℝ) (t : ℝ), ν ∈ subG1Laws → ν' ∈ subG1Laws → 0 ≤ t →
    ((ν : Measure ℝ).prod (ν' : Measure ℝ)).real {z : ℝ × ℝ | 2 * √t ≤ |z.1 - z.2|} ≤ 2 * Real.exp (-t) ∧
    ((ν : Measure ℝ).prod (ν' : Measure ℝ)).real {z : ℝ × ℝ | √t ≤ |(z.1 + z.2) / 2|} ≤ 2 * Real.exp (-t)

/-- The raw value read at the frame point `y` of an `L`-Lipschitz oracle: the mean read `½(Y₊ + Y₋)` is integrable,
of mean `F_{1/2}(y)` and of second moment about it at most `L²/4 + 1/2`. -/
def RawValueSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (φ : E → ℝ) (L : ℝ) (y : E) (ν ν' : ProbabilityMeasure ℝ),
    0 ≤ L → (∀ x x', |φ x - φ x'| ≤ L * ‖x - x'‖) → ν ∈ subG1Laws → ν' ∈ subG1Laws →
    Integrable (fun ξ => (obsP φ y ξ + obsM φ y ξ) / 2) (psStepLaw ν ν') ∧
    ∫ ξ, (obsP φ y ξ + obsM φ y ξ) / 2 ∂(psStepLaw ν ν') = Count.smoothed φ (1 / 2) y ∧
    Integrable (fun ξ => ((obsP φ y ξ + obsM φ y ξ) / 2 - Count.smoothed φ (1 / 2) y) ^ 2) (psStepLaw ν ν') ∧
    ∫ ξ, ((obsP φ y ξ + obsM φ y ξ) / 2 - Count.smoothed φ (1 / 2) y) ^ 2 ∂(psStepLaw ν ν') ≤ L ^ 2 / 4 + 1 / 2

/-- The raw gradient read at the frame point `y` of an `L`-Lipschitz oracle: `(Y₊ - Y₋) W` is integrable, of mean
`steinGrad φ (1/2) y`, and along every `u`, `E[((Y₊ - Y₋) ⟪W, u⟫)²] ≤ (3 e L² + 2) |u|²`. -/
def RawGradSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (φ : E → ℝ) (L : ℝ) (y : E) (ν ν' : ProbabilityMeasure ℝ),
    0 ≤ L → (∀ x x', |φ x - φ x'| ≤ L * ‖x - x'‖) → ν ∈ subG1Laws → ν' ∈ subG1Laws →
    Integrable (fun ξ => (obsP φ y ξ - obsM φ y ξ) • ξ.1) (psStepLaw ν ν') ∧
    ∫ ξ, (obsP φ y ξ - obsM φ y ξ) • ξ.1 ∂(psStepLaw ν ν') = Stage.steinGrad φ (1 / 2) y ∧
    ∀ u : E, Integrable (fun ξ => ((obsP φ y ξ - obsM φ y ξ) * ⟪ξ.1, u⟫) ^ 2) (psStepLaw ν ν') ∧
      ∫ ξ, ((obsP φ y ξ - obsM φ y ξ) * ⟪ξ.1, u⟫) ^ 2 ∂(psStepLaw ν ν') ≤ (3 * Real.exp 1 * L ^ 2 + 2) * ‖u‖ ^ 2

/-- (S4), (S5), (S6) at a point of the cut: `|M(w) - B| ≤ H_M`, and `|B| ≤ (1 + γ_max h)/h + β_B`. -/
def LevelSpec : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams) (φ : E → ℝ) (b : E → ℝ≥0∞)
    (fs : ℝ) (i : PSIn E F) (w : E),
    P.Valid → PSHyp P φ b fs i → w ∈ psCut P i.1 i.2.1 →
    |psM P φ i.2.2.1 w - P.B| ≤ P.HM ∧ |P.B| ≤ (1 + P.γmax * P.h) / P.h + P.βB

/-- The almost sure bounds of the screened read (Lemma "One read" (d)) from any direction and observations, given
`|B| ≤ (1 + γ_max h)/h + β_B`. -/
def PointSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (P : PSParams) (fref : ℝ) (s w W : E) (Yp Ym : ℝ),
    P.Valid → |P.B| ≤ (1 + P.γmax * P.h) / P.h + P.βB →
    |(psReadObs P fref s w W Yp Ym).1 - P.B| ≤ P.H1 ∧
    ‖(psReadObs P fref s w W Yp Ym).2‖ ≤ P.R / P.h * P.B1 * (√(P.d : ℝ) + √(2 * P.t)) ∧
    |⟪(psReadObs P fref s w W Yp Ym).2, ‖s‖⁻¹ • s⟫| ≤ P.R / P.h * P.B1 * √(2 * P.t) ∧
    |⟪(psReadObs P fref s w W Yp Ym).2, w⟫| ≤ P.R / P.h * P.B1 * √(2 * P.t) * ‖w‖

/-- Lemma "One read" (c): at a point of the cut, the screen of a read is measurable and fails with probability at most
`δ_tr` under the step's law. -/
def ScreenSpec : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams) (φ : E → ℝ) (b : E → ℝ≥0∞)
    (fs : ℝ) (i : PSIn E F) (w : E) (ν ν' : ProbabilityMeasure ℝ),
    P.Valid → Module.finrank ℝ E = P.d → PSHyp P φ b fs i → w ∈ psCut P i.1 i.2.1 → ν ∈ subG1Laws →
    ν' ∈ subG1Laws →
    MeasurableSet {ξ : E × ℝ × ℝ | psScreenObs P i.2.2.1 i.2.2.2.2 w ξ.1 (obsP φ (P.R • w) ξ)
      (obsM φ (P.R • w) ξ)} ∧
    (psStepLaw ν ν').real {ξ : E × ℝ × ℝ | ¬ psScreenObs P i.2.2.1 i.2.2.2.2 w ξ.1 (obsP φ (P.R • w) ξ)
      (obsM φ (P.R • w) ξ)} ≤ P.δtr

end BcoDim.Persp.ReadAux
