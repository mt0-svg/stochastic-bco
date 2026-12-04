/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Second moments of a square integrable random vector: statements

For `f ∈ L²` with values in a real inner product space and a probability measure:
`‖E f‖² ≤ E ‖f‖²` (Jensen's inequality for the square of the norm, or the expansion of `E ‖f - E f‖² ≥ 0`); the
mean is within the root mean square distance of any point, `‖E f - Y‖ ≤ (E ‖f - Y‖²)^{1/2}`; and the second moment
about the mean is at most the second moment about any point, `E ‖f - E f‖² = E ‖f - Y‖² - ‖E f - Y‖²`.

Junk values: `MemLp f 2 μ` makes every integral a true one.
-/

@[expose] public section

open MeasureTheory

namespace BcoDim.Lib

/-- Jensen's inequality for the square of the norm. -/
def NormIntegralSqLeSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : Ω → E), MemLp f 2 μ →
    ‖∫ ω, f ω ∂μ‖ ^ 2 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ

/-- The mean is within the root mean square distance of any point. -/
def NormIntegralSubLeSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : Ω → E) (Y : E), MemLp f 2 μ →
    ‖(∫ ω, f ω ∂μ) - Y‖ ≤ Real.sqrt (∫ ω, ‖f ω - Y‖ ^ 2 ∂μ)

/-- The second moment about the mean is at most the second moment about any point. -/
def IntegralNormSqSubMeanLeSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : Ω → E) (Y : E), MemLp f 2 μ →
    ∫ ω, ‖f ω - ∫ ω', f ω' ∂μ‖ ^ 2 ∂μ ≤ ∫ ω, ‖f ω - Y‖ ^ 2 ∂μ

end BcoDim.Lib
