/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Origin.Spec.Gauss
public import Mathlib.Probability.Moments.Variance

/-!
# The value test's difference: statement

A difference of the value test of the origin procedure, in the frame: a read of `φ` at `o + W/2` minus an
independent read at `W'/2` (the frame's origin), each with its own noise, on the law `estLaw E ν₀ ν₁` of
`((W, W'), (z₀, z₁))`. It is square integrable, of mean `M(o) - M(0)` with `M = F_{1/2}`, and of variance at most
`2 + L²/2`: each read of the loss is an `L/2`-Lipschitz function of a standard Gaussian vector (variance at most
`L²/4`, the Gaussian concentration of a Lipschitz function), each noise has second moment at most one, and the four
parts are independent.

Junk values: none; the variance is of a function proved square integrable in the same statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open BcoDim.Count

namespace BcoDim.Origin

/-- A difference of the value test: `φ(o + W/2) + z₀ - (φ(W'/2) + z₁)`. -/
noncomputable def valDiff {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ : E → ℝ) (o : E)
    (p : (E × E) × (ℝ × ℝ)) : ℝ :=
  φ (o + (1 / 2 : ℝ) • p.1.1) + p.2.1 - (φ ((1 / 2 : ℝ) • p.1.2) + p.2.2)

/-- The value test's difference has the mean `F_{1/2}(o) - F_{1/2}(0)` and variance at most `2 + L²/2`. -/
def ValueDiffSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (φ : E → ℝ) (L : ℝ) (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (o : E), 0 ≤ L → (∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) →
    Integrable (fun z : ℝ => z ^ 2) ν₀ → Integrable (fun z : ℝ => z ^ 2) ν₁ →
    ∫ z, z ∂ν₀ = 0 → ∫ z, z ∂ν₁ = 0 → ∫ z, z ^ 2 ∂ν₀ ≤ 1 → ∫ z, z ^ 2 ∂ν₁ ≤ 1 →
    MemLp (valDiff φ o) 2 (estLaw E ν₀ ν₁) ∧
      ∫ p, valDiff φ o p ∂(estLaw E ν₀ ν₁) = smoothed φ (1 / 2) o - smoothed φ (1 / 2) 0 ∧
      variance (valDiff φ o) (estLaw E ν₀ ν₁) ≤ 2 + L ^ 2 / 2

end BcoDim.Origin
