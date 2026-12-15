/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Tele

/-!
# Interface: means under the seed of the interleaved schedule

The seed law `psSeedLaw` is `π ⊗ (uniform on Fin 3) ⊗ N(0, I)^ℕ`, with `π` a finite sum of point masses on
`{j₀ + 1, ..., j₁}`. A mean under the seed and the noise is the `π`- and shift-weighted sum of the means over the
directions and the noise at a fixed level and shift.

* `PSSeedLintegralSpec`: for a measurable nonnegative function.
* `PSSeedIntegralSpec`: for a function whose sections at each level of `{j₀ + 1, ..., j₁}` and each shift are
  integrable; then the function is integrable and its integral is the weighted sum.

Junk values: `π_j` is read at `j₀ < j ≤ j₁`, where it is positive under `Regime` (`j₀ < j₁`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

/-- The mean of a nonnegative function under the seed and the noise. -/
def PSSeedLintegralSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (P : PSParams) (N : NoiseSeq) (f : (ℕ × Fin 3 × (ℕ → E)) × (ℕ → ℝ) → ℝ≥0∞), Measurable f →
    ∫⁻ p, f p ∂(psSeedLaw P).prod (noiseOf N) =
      ∑ j ∈ Finset.Ioc P.j0 P.j1, ENNReal.ofReal (P.πJ j) * ∑ u : Fin 3, (3 : ℝ≥0∞)⁻¹ *
        ∫⁻ q, f ((j, u, q.1), q.2) ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)

/-- The mean of a function with integrable sections under the seed and the noise. -/
def PSSeedIntegralSpec : Prop :=
  ∀ (E V : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (P : PSParams) (N : NoiseSeq)
    (f : (ℕ × Fin 3 × (ℕ → E)) × (ℕ → ℝ) → V),
    P.Valid → P.Regime → StronglyMeasurable f →
    (∀ j ∈ Finset.Ioc P.j0 P.j1, ∀ u : Fin 3,
      Integrable (fun q : (ℕ → E) × (ℕ → ℝ) => f ((j, u, q.1), q.2))
        ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N))) →
    Integrable f ((psSeedLaw P).prod (noiseOf N)) ∧
      ∫ p, f p ∂(psSeedLaw P).prod (noiseOf N) =
        ∑ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j • ∑ u : Fin 3, (3 : ℝ)⁻¹ •
          ∫ q, f ((j, u, q.1), q.2) ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)

end BcoDim.Persp
