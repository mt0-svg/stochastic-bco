/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The mean of a bounded function small off a rare event: statement

If `0 ≤ f ≤ B` everywhere and `f ≤ A` off a measurable set `S`, then `E f ≤ A + B Pr (S)` (`f ≤ A + B 1_S`). This is
the step of part (b) of the solve proposition that bounds the vote's mean square error: `36 t₀` on the vote's
event, `4ρ²` off it.

Junk values: `f` is measurable and bounded, so its integral is a true one; `0 ≤ A` is needed (with `A < 0` the set `S`
is everything and `f = B` breaks the bound).
-/

@[expose] public section

open MeasureTheory

namespace BcoDim.Lib

/-- The mean of a bounded nonnegative function that is small off a rare event. -/
def IntegralLeSplitSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (S : Set Ω) (A B : ℝ),
    Measurable f → MeasurableSet S → 0 ≤ A → (∀ ω, 0 ≤ f ω) → (∀ ω, f ω ≤ B) → (∀ ω, ω ∉ S → f ω ≤ A) →
    ∫ ω, f ω ∂μ ≤ A + B * μ.real S

end BcoDim.Lib
