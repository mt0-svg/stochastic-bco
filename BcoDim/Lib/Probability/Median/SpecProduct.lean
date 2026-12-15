/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Median.Spec
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The product test: statements

Two independent centred random vectors `ξ₁, ξ₂` in a finite-dimensional real inner product
space, with directional second moments `E ⟪u, ξᵢ⟫² ≤ s ‖u‖²` and `E ‖ξ₁‖² ≤ t`. The product
`⟪g + ξ₁, g + ξ₂⟫` estimates `‖g‖²` with mean square error at most `2 s ‖g‖² + s t`
(`ProductVarianceSpec`), so the median of `J` independent such products is within
`2 (2 s ‖g‖² + s t)^{1/2}` of `‖g‖²` off an event of probability `exp (-J/8)`
(`ProductTestSpec`, by Chebyshev and `MedianTailSpec`). The mean of `N` independent centred
vectors with directional second moments at most `c` has them at most `c/N`
(`MeanDirectionalSpec`), and directional second moments at most `s` give `E ‖ξ‖² ≤ (dim E) s`
(`TraceMomentSpec`): with estimates of covariance at most `c₀ I` in dimension `n`, means of `N`
of them give `s = c₀/N`, `t = n c₀/N`.

Junk values: every integral is of a function shown or assumed integrable (`MemLp _ 2`); the
conclusions of `ProductVarianceSpec` and `MeanDirectionalSpec` carry the integrability of what
they bound; `med` of the empty family is `0` and the bound at `J = 0` is `1`; `N > 0` where the
mean divides by `N`; `0 ≤ s`, `0 < s`, `0 < t` where the statement would fail or the radius
vanish without them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The product of two independent centred perturbations of `g`: `⟪g + ξ₁, g + ξ₂⟫ - ‖g‖²` is
square integrable with mean square at most `2 s ‖g‖² + s t`, when every direction `u` has
`E ⟪u, ξᵢ⟫² ≤ s ‖u‖²` and `E ‖ξ₁‖² ≤ t`. -/
def ProductVarianceSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (ξ₁ ξ₂ : Ω → E) (g : E) (s t : ℝ), 0 ≤ s →
    Measurable ξ₁ → Measurable ξ₂ → IndepFun ξ₁ ξ₂ μ →
    MemLp ξ₁ 2 μ → MemLp ξ₂ 2 μ → μ[ξ₁] = 0 → μ[ξ₂] = 0 →
    (∀ u : E, ∫ ω, ⟪u, ξ₁ ω⟫ ^ 2 ∂μ ≤ s * ‖u‖ ^ 2) →
    (∀ u : E, ∫ ω, ⟪u, ξ₂ ω⟫ ^ 2 ∂μ ≤ s * ‖u‖ ^ 2) →
    ∫ ω, ‖ξ₁ ω‖ ^ 2 ∂μ ≤ t →
    Integrable (fun ω => (⟪g + ξ₁ ω, g + ξ₂ ω⟫ - ‖g‖ ^ 2) ^ 2) μ ∧
      ∫ ω, (⟪g + ξ₁ ω, g + ξ₂ ω⟫ - ‖g‖ ^ 2) ^ 2 ∂μ ≤ 2 * s * ‖g‖ ^ 2 + s * t

/-- The product test: the median of `J` independent products `⟪g + ξ₁ⱼ, g + ξ₂ⱼ⟫` is within
`2 (2 s ‖g‖² + s t)^{1/2}` of `‖g‖²` off an event of probability `exp (-J/8)`. -/
def ProductTestSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (J : ℕ) (ξ₁ ξ₂ : Fin J → Ω → E) (g : E) (s t : ℝ), 0 < s → 0 < t →
    (∀ j, Measurable (ξ₁ j)) → (∀ j, Measurable (ξ₂ j)) →
    iIndepFun (fun j ω => (ξ₁ j ω, ξ₂ j ω)) μ → (∀ j, IndepFun (ξ₁ j) (ξ₂ j) μ) →
    (∀ j, MemLp (ξ₁ j) 2 μ) → (∀ j, MemLp (ξ₂ j) 2 μ) →
    (∀ j, μ[ξ₁ j] = 0) → (∀ j, μ[ξ₂ j] = 0) →
    (∀ j (u : E), ∫ ω, ⟪u, ξ₁ j ω⟫ ^ 2 ∂μ ≤ s * ‖u‖ ^ 2) →
    (∀ j (u : E), ∫ ω, ⟪u, ξ₂ j ω⟫ ^ 2 ∂μ ≤ s * ‖u‖ ^ 2) →
    (∀ j, ∫ ω, ‖ξ₁ j ω‖ ^ 2 ∂μ ≤ t) →
    μ.real {ω | 2 * Real.sqrt (2 * s * ‖g‖ ^ 2 + s * t) <
        |med (fun j => ⟪g + ξ₁ j ω, g + ξ₂ j ω⟫) - ‖g‖ ^ 2|} ≤
      Real.exp (-(J : ℝ) / 8)

/-- The mean of `N` independent centred vectors, each with directional second moments at most
`c`, is centred, square integrable, with directional second moments at most `c/N`. -/
def MeanDirectionalSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (N : ℕ) (η : Fin N → Ω → E) (c : ℝ), 0 < N →
    (∀ i, Measurable (η i)) → iIndepFun η μ → (∀ i, MemLp (η i) 2 μ) → (∀ i, μ[η i] = 0) →
    (∀ i (u : E), ∫ ω, ⟪u, η i ω⟫ ^ 2 ∂μ ≤ c * ‖u‖ ^ 2) →
    μ[fun ω => (N : ℝ)⁻¹ • ∑ i, η i ω] = 0 ∧ MemLp (fun ω => (N : ℝ)⁻¹ • ∑ i, η i ω) 2 μ ∧
      ∀ u : E, ∫ ω, ⟪u, (N : ℝ)⁻¹ • ∑ i, η i ω⟫ ^ 2 ∂μ ≤ c / N * ‖u‖ ^ 2

/-- Directional second moments at most `s` bound the mean square norm by `(dim E) s`. -/
def TraceMomentSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (ξ : Ω → E) (s : ℝ), MemLp ξ 2 μ → (∀ u : E, ∫ ω, ⟪u, ξ ω⟫ ^ 2 ∂μ ≤ s * ‖u‖ ^ 2) →
    ∫ ω, ‖ξ ω‖ ^ 2 ∂μ ≤ (Module.finrank ℝ E : ℝ) * s

end BcoDim.Lib
