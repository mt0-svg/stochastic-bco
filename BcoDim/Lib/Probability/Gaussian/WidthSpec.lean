/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Gaussian.GaussianWidth
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Gaussian width of a hull with a point, and at a wider cut: statements

On a finite-dimensional real inner product space with its standard Gaussian measure:

* adding a point `p` to a bounded set `K` holding `o` raises the Gaussian width of the convex
  hull by at most `|p - o|/(2π)^{1/2}` (the support function of the hull is
  `max (h_K, ⟪p, ·⟫) ≤ h_K + (⟪p - o, ·⟫)₊`, and `E (⟪v, W⟫)₊ = |v|/(2π)^{1/2}`);
* the width of a set inside the sublevel set `{e ≤ ℓ₀}` cut at radius `R'` about `m₀` is at most
  `R'/D₁` times a bound of the width of a sublevel set cut at radius `D₁ ≤ R'`, by the dilation
  of ratio `D₁/R'` about `m₀` (a convex `e` with `e ≥ f⋆` and `e m₀ ≤ f⋆ + Δ`).

Each `...Spec` is a closed statement, every variable bound; a proof file proves
`theorem foo : FooSpec`.

Junk values: `gaussianWidth K μ` is `0` when the support function of `K` is not integrable and
`supportFn K` is `0` where `K` is empty or the supremum is unbounded; both statements are about
bounded sets (`K` bounded with `o ∈ K`; `K` inside a closed ball), and `D₁ > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- Adding a point `p` to a bounded set `K` holding `o` raises the Gaussian width of the convex
hull by at most `|p - o|/(2π)^{1/2}`. -/
def HullWidthSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : Set E) (o p : E), o ∈ K → Bornology.IsBounded K →
    gaussianWidth (convexHull ℝ (insert p K)) (stdGaussian E) ≤
      gaussianWidth K (stdGaussian E) + ‖p - o‖ / Real.sqrt (2 * Real.pi)

/-- The width at a wider cut, by the dilation of ratio `D₁/R'` about `m₀`: if `e ≥ f⋆` is convex
with `e m₀ ≤ f⋆ + Δ`, and `wbar ℓ` bounds the width of the sublevel set `{e ≤ ℓ}` cut at radius
`D₁` about `m₀`, then a set inside `{e ≤ ℓ₀}` cut at radius `R' ≥ D₁` has width at most
`(R'/D₁) wbar (f⋆ + Δ + (D₁/R')(ℓ₀ - f⋆))`. -/
def DilateWidthSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : E → ℝ) (m₀ : E) (D₁ R' ℓ₀ fstar Δ : ℝ)
    (wbar : ℝ → ℝ) (K : Set E),
    ConvexOn ℝ Set.univ e → 0 < D₁ → D₁ ≤ R' → (∀ x, fstar ≤ e x) → e m₀ ≤ fstar + Δ →
    (∀ ℓ, gaussianWidth ({x | e x ≤ ℓ} ∩ Metric.closedBall m₀ D₁) (stdGaussian E) ≤ wbar ℓ) →
    K ⊆ {x | e x ≤ ℓ₀} ∩ Metric.closedBall m₀ R' →
    gaussianWidth K (stdGaussian E) ≤ R' / D₁ * wbar (fstar + Δ + D₁ / R' * (ℓ₀ - fstar))

end BcoDim.Lib
