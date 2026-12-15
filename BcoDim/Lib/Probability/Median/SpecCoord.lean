/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Median.Spec
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Medians coordinate by coordinate: statements

For each of `r` coordinates, `J` independent real estimates, each within `ε` of the
coordinate's value `aᵢ` with probability at least `3/4`. The vector of the `r` medians is within
`ε r^{1/2}` of `a` in Euclidean norm off an event of probability `r exp (-J/8)`
(`CoordMedianSpec`: the median trick on each coordinate and a union bound). Along an orthonormal
family `v₁, ..., v_r` with `aᵢ = ⟪vᵢ, g⟫`, the vector `∑ᵢ medᵢ vᵢ` is within `ε r^{1/2}` of the
projection `∑ᵢ ⟪vᵢ, g⟫ vᵢ` of `g` on their span (`CoordMedianOrthonormalSpec`). The estimates
of different coordinates may depend on each other.

Junk values: `med` of the empty family is `0`, and at `J = 0` the bound is `r ≥ 1` unless `r = 0`,
where the event is empty; `0 ≤ ε`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- Medians coordinate by coordinate: the vector of the medians is within `ε r^{1/2}` of `a`
off an event of probability `r exp (-J/8)`. -/
def CoordMedianSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r J : ℕ) (Z : Fin r → Fin J → Ω → ℝ) (a : Fin r → ℝ) (ε : ℝ), 0 ≤ ε →
    (∀ i j, Measurable (Z i j)) → (∀ i, iIndepFun (Z i) μ) →
    (∀ i j, μ.real {ω | ε < |Z i j ω - a i|} ≤ 1 / 4) →
    μ.real {ω | ε * Real.sqrt r < Real.sqrt (∑ i, (med (fun j => Z i j ω) - a i) ^ 2)} ≤
      r * Real.exp (-(J : ℝ) / 8)

/-- Medians along an orthonormal family: `∑ᵢ medᵢ vᵢ` is within `ε r^{1/2}` of the projection
`∑ᵢ ⟪vᵢ, g⟫ vᵢ` off an event of probability `r exp (-J/8)`. -/
def CoordMedianOrthonormalSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r J : ℕ) (v : Fin r → E) (Z : Fin r → Fin J → Ω → ℝ) (g : E) (ε : ℝ), 0 ≤ ε →
    Orthonormal ℝ v → (∀ i j, Measurable (Z i j)) → (∀ i, iIndepFun (Z i) μ) →
    (∀ i j, μ.real {ω | ε < |Z i j ω - ⟪v i, g⟫|} ≤ 1 / 4) →
    μ.real {ω | ε * Real.sqrt r <
        ‖∑ i, med (fun j => Z i j ω) • v i - ∑ i, ⟪v i, g⟫ • v i‖} ≤
      r * Real.exp (-(J : ℝ) / 8)

end BcoDim.Lib
