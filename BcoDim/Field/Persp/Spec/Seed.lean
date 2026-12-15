/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Tele

/-!
# Interface: means under the seed of the interleaved schedule, any noise factor

BcoDim/Persp/Spec/Seed.lean with the noise law `noiseOf N` replaced by any probability measure `ν` on any measurable
space; the field schedule uses `ν = O.seqLaw`. A mean under the seed and `ν` is the `π`- and shift-weighted sum of the
means over the directions and `ν` at a fixed level and shift.

* `PSSeedLintegralSpecF`: for a measurable nonnegative function.
* `PSSeedIntegralSpecF`: for a function whose sections at each level of `{j₀ + 1, ..., j₁}` and each shift are
  integrable; then the function is integrable and its integral is the weighted sum.

Junk values: `π_j` is read at `j₀ < j ≤ j₁`, where it is positive under `Regime` (`j₀ < j₁`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

/-- The mean of a nonnegative function under the seed and a probability measure `ν`. -/
def PSSeedLintegralSpecF : Prop :=
  ∀ (E Z : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace Z] (P : PSParams) (ν : Measure Z) [IsProbabilityMeasure ν]
    (f : (ℕ × Fin 3 × (ℕ → E)) × Z → ℝ≥0∞), Measurable f →
    ∫⁻ p, f p ∂(psSeedLaw P).prod ν =
      ∑ j ∈ Finset.Ioc P.j0 P.j1, ENNReal.ofReal (P.πJ j) * ∑ u : Fin 3, (3 : ℝ≥0∞)⁻¹ *
        ∫⁻ q, f ((j, u, q.1), q.2) ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod ν

/-- The mean of a function with integrable sections under the seed and a probability measure `ν`. -/
def PSSeedIntegralSpecF : Prop :=
  ∀ (E Z V : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace Z] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (P : PSParams)
    (ν : Measure Z) [IsProbabilityMeasure ν] (f : (ℕ × Fin 3 × (ℕ → E)) × Z → V),
    P.Valid → P.Regime → StronglyMeasurable f →
    (∀ j ∈ Finset.Ioc P.j0 P.j1, ∀ u : Fin 3,
      Integrable (fun q : (ℕ → E) × Z => f ((j, u, q.1), q.2))
        ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod ν)) →
    Integrable f ((psSeedLaw P).prod ν) ∧
      ∫ p, f p ∂(psSeedLaw P).prod ν =
        ∑ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j • ∑ u : Fin 3, (3 : ℝ)⁻¹ •
          ∫ q, f ((j, u, q.1), q.2) ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod ν

end BcoDim.Persp
