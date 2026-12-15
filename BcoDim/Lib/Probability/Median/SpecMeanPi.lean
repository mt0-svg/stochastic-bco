/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Median.Spec
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Medians of means on a finite product of laws: statements

The tests of the origin and the tilt read groups of independent estimates. Here every estimate is a fixed function
`f` of its own coordinate of a finite product `Measure.pi μ`, the coordinates indexed by the group `j`, the mean `k`
in the group (and for the product test the factor `a ∈ Fin 2`); the laws `μ p` may differ, with the same mean and
the same second moment bound for `f`.

* `MedianOfMeansPiSpec`: the median of the `J` group means of a real `f` is within `2 (v/N)^{1/2}` of the mean `a`
  off `exp (-J/8)` (Chebyshev for each group mean, `MeanChebyshevSpec`; the median trick, `MedianTailSpec`; the
  groups read disjoint blocks of coordinates, `IndepBlocksSpec`).
* `ProductTestPiSpec`: the median of the `J` inner products of two group means of an `E`-valued `f` of mean `g`,
  with directional second moments at most `c`, is within `2 (2 (c/N) ‖g‖² + (c/N)(n c/N))^{1/2}` of `‖g‖²` off
  `exp (-J/8)`, `n = dim E` (`ProductTestSpec` with `MeanDirectionalSpec` and `TraceMomentSpec`).
* `CoordMedianPiSpec`: along `r` pairwise orthogonal directions of norm at most one, the vector of the medians of the
  group means of `⟪v i, f⟫` is within `2 (r c/N)^{1/2}` of `∑ ⟪v i, g⟫ v i` off `r exp (-J/8)` (`CoordMedianSpec`).

Junk values: the means divide by `N > 0`; `med` of the empty family is `0`, and at `J = 0` the bounds are at least
`1`; `c > 0`, `v > 0`, so the radii are positive.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The median of means of a real function of the coordinates of a finite product: off `exp (-J/8)` within
`2 (v/N)^{1/2}` of the common mean `a`. -/
def MedianOfMeansPiSpec : Prop :=
  ∀ (Ξ : Type) [MeasurableSpace Ξ] (J N : ℕ) (μ : Fin J × Fin N → Measure Ξ) [∀ p, IsProbabilityMeasure (μ p)]
    (f : Ξ → ℝ) (a v : ℝ), 0 < N → 0 < v → Measurable f → (∀ p, MemLp f 2 (μ p)) →
    (∀ p, ∫ x, f x ∂(μ p) = a) → (∀ p, variance f (μ p) ≤ v) →
    (Measure.pi μ).real {ω | 2 * Real.sqrt (v / N) < |med (fun j => (∑ k, f (ω (j, k))) / N) - a|} ≤
      Real.exp (-(J : ℝ) / 8)

/-- The product test on a finite product: the median of the inner products of two group means is within
`2 (2 (c/N) ‖g‖² + (c/N)(n c/N))^{1/2}` of `‖g‖²` off `exp (-J/8)`. -/
def ProductTestPiSpec : Prop :=
  ∀ (Ξ : Type) [MeasurableSpace Ξ] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (J N n : ℕ) (μ : Fin J × Fin 2 × Fin N → Measure Ξ)
    [∀ p, IsProbabilityMeasure (μ p)] (f : Ξ → E) (g : E) (c : ℝ), 0 < N → 0 < c →
    Module.finrank ℝ E = n → 1 ≤ n → Measurable f → (∀ p, MemLp f 2 (μ p)) → (∀ p, ∫ x, f x ∂(μ p) = g) →
    (∀ p (u : E), ∫ x, ⟪u, f x - g⟫ ^ 2 ∂(μ p) ≤ c * ‖u‖ ^ 2) →
    (Measure.pi μ).real {ω | 2 * Real.sqrt (2 * (c / N) * ‖g‖ ^ 2 + c / N * (n * c / N)) <
        |med (fun j => ⟪(N : ℝ)⁻¹ • ∑ k, f (ω (j, 0, k)), (N : ℝ)⁻¹ • ∑ k, f (ω (j, 1, k))⟫) - ‖g‖ ^ 2|} ≤
      Real.exp (-(J : ℝ) / 8)

/-- Medians of group means along pairwise orthogonal directions of norm at most one: the vector of the medians is
within `2 (r c/N)^{1/2}` of `∑ ⟪v i, g⟫ v i` off `r exp (-J/8)`. -/
def CoordMedianPiSpec : Prop :=
  ∀ (Ξ : Type) [MeasurableSpace Ξ] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (J N r : ℕ) (μ : Fin J × Fin N → Measure Ξ)
    [∀ p, IsProbabilityMeasure (μ p)] (f : Ξ → E) (g : E) (c : ℝ) (v : Fin r → E), 0 < N → 0 < c →
    Measurable f → (∀ p, MemLp f 2 (μ p)) → (∀ p, ∫ x, f x ∂(μ p) = g) →
    (∀ p (u : E), ∫ x, ⟪u, f x - g⟫ ^ 2 ∂(μ p) ≤ c * ‖u‖ ^ 2) →
    (Pairwise fun i k => ⟪v i, v k⟫ = 0) → (∀ i, ‖v i‖ ≤ 1) →
    (Measure.pi μ).real {ω | 2 * Real.sqrt (r * c / N) <
        ‖∑ i, med (fun j => (∑ k, ⟪v i, f (ω (j, k))⟫) / N) • v i - ∑ i, ⟪v i, g⟫ • v i‖} ≤
      r * Real.exp (-(J : ℝ) / 8)

end BcoDim.Lib
