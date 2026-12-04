/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Tactic.Positivity.Finset

/-!
# Strongly convex stochastic gradient descent in expectation: statements

The iteration of `DualAveragingSpec`, `X 1 = 0`,
`X (t+1) = X t - (X t - a + γ t)/(t + ts)`, on `Ψ x = ‖x - a‖²/2 + ψ x` with `ψ` convex, where
`γ t` estimates a subgradient `G (X t)` of `ψ`: `E ‖γ t‖² ≤ ν²` and `E ⟪γ t - G (X t), X t - x⟫ = 0`
for every `x` (which a conditionally unbiased estimate satisfies, `CondUnbiasedInnerSpec`).

* `L2MinkowskiSpec`: Minkowski's inequality in `L²` for a finite sum.
* `SgdMomentSpec`: by dual averaging, `‖X t - a‖_{L²} ≤ max (‖a‖, ν)`, hence the step
  `X t - a + γ t` has mean square at most `G₂² = (2 max (‖a‖, ν))²`.
* `SgdStepSpec`: one step in expectation, from the subgradient inequality and the
  orthogonality of the noise to `X t - x`.
* `SgdSpec`: the rate `E ‖X (t+1) - Y‖² ≤ Q/(t + ts)`, `Q = max (G₂², ts ‖Y‖²)`, at the
  minimiser `Y` of `Ψ` (that is, `a - Y` is a subgradient of `ψ` at `Y`), and the regret
  `∑_{t ≤ N} E (Ψ (X t) - Ψ x) ≤ ts ‖x‖²/2 + G₂² (1 + log N)/2`, by `SgdRateSpec` and
  `SgdRegretSpec`.

Junk values: every integral is of a function assumed or concluded integrable (`MemLp _ 2`, and
the integrability of `ψ ∘ X t` is a conclusion); `t ≥ 1` wherever `t + ts` divides; at `N = 0`
the regret sum is empty and `Real.log 0 = 0`; `0 ≤ ν`; convexity of `ψ` is given by a
subgradient field `G`, so no differentiability is assumed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- Minkowski's inequality in `L²`: the `L²` norm of a finite sum is at most the sum of the
`L²` norms. -/
def L2MinkowskiSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (E : Type) [NormedAddCommGroup E]
    (ι : Type) (s : Finset ι) (Y : ι → Ω → E), (∀ i ∈ s, MemLp (Y i) 2 μ) →
    Real.sqrt (∫ ω, ‖∑ i ∈ s, Y i ω‖ ^ 2 ∂μ) ≤ ∑ i ∈ s, Real.sqrt (∫ ω, ‖Y i ω‖ ^ 2 ∂μ)

/-- The moments of the dual-averaging iteration: `X t` is square integrable,
`E ‖X t - a‖² ≤ max (‖a‖, ν)²` and `E ‖X t - a + γ t‖² ≤ (2 max (‖a‖, ν))²`. -/
def SgdMomentSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (ν : ℝ) (ts : ℕ) (X γ : ℕ → Ω → E), 0 ≤ ν →
    (∀ ω, X 1 ω = 0) →
    (∀ t, 1 ≤ t → ∀ ω, X (t + 1) ω = X t ω - (((t + ts : ℕ) : ℝ))⁻¹ • (X t ω - a + γ t ω)) →
    (∀ t, MemLp (γ t) 2 μ) → (∀ t, ∫ ω, ‖γ t ω‖ ^ 2 ∂μ ≤ ν ^ 2) →
    ∀ t, 1 ≤ t → MemLp (X t) 2 μ ∧ ∫ ω, ‖X t ω - a‖ ^ 2 ∂μ ≤ max ‖a‖ ν ^ 2 ∧
      ∫ ω, ‖X t ω - a + γ t ω‖ ^ 2 ∂μ ≤ (2 * max ‖a‖ ν) ^ 2

/-- One step of stochastic gradient descent on `Ψ = ‖· - a‖²/2 + ψ` in expectation:
`E ‖X' - x‖² ≤ E ‖X - x‖² - (2/τ) (E Ψ (X) - Ψ x + E ‖X - x‖²/2) + E ‖X - a + γ‖²/τ²`, and
`ψ ∘ X` is integrable. -/
def SgdStepSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (G : E → E) (a x : E) (τ : ℝ) (X X' γ : Ω → E), 0 < τ →
    (∀ y z, ψ y + ⟪G y, z - y⟫ ≤ ψ z) →
    (∀ ω, X' ω = X ω - τ⁻¹ • (X ω - a + γ ω)) →
    MemLp X 2 μ → MemLp γ 2 μ → MemLp (fun ω => G (X ω)) 2 μ →
    AEStronglyMeasurable (fun ω => ψ (X ω)) μ →
    ∫ ω, ⟪γ ω - G (X ω), X ω - x⟫ ∂μ = 0 →
    Integrable (fun ω => ψ (X ω)) μ ∧
      ∫ ω, ‖X' ω - x‖ ^ 2 ∂μ ≤ ∫ ω, ‖X ω - x‖ ^ 2 ∂μ
        - 2 / τ * (∫ ω, ((1 / 2) * ‖X ω - a‖ ^ 2 + ψ (X ω)) ∂μ
            - ((1 / 2) * ‖x - a‖ ^ 2 + ψ x) + (1 / 2) * ∫ ω, ‖X ω - x‖ ^ 2 ∂μ)
        + 1 / τ ^ 2 * ∫ ω, ‖X ω - a + γ ω‖ ^ 2 ∂μ

/-- Strongly convex stochastic gradient descent in expectation: the rate at the minimiser `Y`
of `Ψ` and the regret against every `x`. -/
def SgdSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (G : E → E) (a Y : E) (ν : ℝ) (ts : ℕ) (X γ : ℕ → Ω → E), 0 ≤ ν →
    (∀ y z, ψ y + ⟪G y, z - y⟫ ≤ ψ z) → (∀ z, ψ Y + ⟪a - Y, z - Y⟫ ≤ ψ z) →
    (∀ ω, X 1 ω = 0) →
    (∀ t, 1 ≤ t → ∀ ω, X (t + 1) ω = X t ω - (((t + ts : ℕ) : ℝ))⁻¹ • (X t ω - a + γ t ω)) →
    (∀ t, MemLp (γ t) 2 μ) → (∀ t, ∫ ω, ‖γ t ω‖ ^ 2 ∂μ ≤ ν ^ 2) →
    (∀ t, 1 ≤ t → MemLp (fun ω => G (X t ω)) 2 μ) →
    (∀ t, 1 ≤ t → AEStronglyMeasurable (fun ω => ψ (X t ω)) μ) →
    (∀ t, 1 ≤ t → ∀ x : E, ∫ ω, ⟪γ t ω - G (X t ω), X t ω - x⟫ ∂μ = 0) →
    (∀ t, 1 ≤ t → ∫ ω, ‖X (t + 1) ω - Y‖ ^ 2 ∂μ ≤
        max ((2 * max ‖a‖ ν) ^ 2) ((ts : ℝ) * ‖Y‖ ^ 2) / ((t + ts : ℕ) : ℝ)) ∧
    (∀ t, 1 ≤ t → Integrable (fun ω => ψ (X t ω)) μ) ∧
    ∀ (N : ℕ) (x : E), ∑ t ∈ Finset.Icc 1 N,
        (∫ ω, ((1 / 2) * ‖X t ω - a‖ ^ 2 + ψ (X t ω)) ∂μ - ((1 / 2) * ‖x - a‖ ^ 2 + ψ x)) ≤
      (ts : ℝ) / 2 * ‖x‖ ^ 2 + (2 * max ‖a‖ ν) ^ 2 / 2 * (1 + Real.log N)

/-- A conditionally unbiased estimate is orthogonal to the past: if `X` and `g` are
`m`-measurable and `μ[γ | m] = g` almost everywhere, then `E ⟪γ - g, X⟫ = 0`. -/
def CondUnbiasedInnerSpec : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure[mΩ] Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (γ g X : Ω → E), m ≤ mΩ →
    StronglyMeasurable[m] X → StronglyMeasurable[m] g →
    MemLp γ 2 μ → MemLp g 2 μ → MemLp X 2 μ → μ[γ | m] =ᵐ[μ] g →
    ∫ ω, ⟪γ ω - g ω, X ω⟫ ∂μ = 0

end BcoDim.Lib
