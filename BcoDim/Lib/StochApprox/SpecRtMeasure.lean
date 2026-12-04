/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Spec
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The law of the level of the randomised telescoping sum as a measure: statements

`rtMeasure L = ∑_{l ≤ L} rtLaw L l δ_l` on `ℕ`, the law of the level `Λ` with `Pr (Λ ≥ l) = 2^{-l}` for `l ≤ L`.
Its weights are nonnegative and sum to one (`RtUnbiasedSpec` at the constant sequence `1`), so it is a probability
measure, and an integral against it is the weighted sum of the values at `0, ..., L`.

Junk values: `rtLaw L l = 0` for `l > L`, and the sums stop at `L`; the vector clause takes `[CompleteSpace E]`, since
the Bochner integral is `0` on a space that is not complete.
-/

@[expose] public section

open MeasureTheory

namespace BcoDim.Lib

/-- The law of the level `Λ` as a measure on `ℕ`. -/
noncomputable def rtMeasure (L : ℕ) : Measure ℕ :=
  ∑ l ∈ Finset.range (L + 1), ENNReal.ofReal (rtLaw L l) • Measure.dirac l

/-- The weights are nonnegative and sum to one, `rtMeasure L` is a probability measure, and integrals against it are
the weighted sums. -/
def RtMeasureSpec : Prop :=
  ∀ L : ℕ, (∀ l, 0 ≤ rtLaw L l) ∧ (∑ l ∈ Finset.range (L + 1), rtLaw L l = 1) ∧
    IsProbabilityMeasure (rtMeasure L) ∧
    (∀ F : ℕ → ENNReal, ∫⁻ l, F l ∂(rtMeasure L) = ∑ l ∈ Finset.range (L + 1), ENNReal.ofReal (rtLaw L l) * F l) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (F : ℕ → E),
      ∫ l, F l ∂(rtMeasure L) = ∑ l ∈ Finset.range (L + 1), rtLaw L l • F l

end BcoDim.Lib
