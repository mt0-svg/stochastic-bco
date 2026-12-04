/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Spec
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The levels of the plays and the randomised telescoping sum: statements

* `LevelSumSpec` (the level sum in expectation): from the rate
  `E ‖X (t+1) - Y‖² ≤ Q/(t + ts)` and a regret bound `C` at `Y` for `Ψ = ‖· - a‖²/2 + ψ`, the
  levels satisfy `∑_{t ≤ N} E (ψ (X t) - ψ Y) ≤ C + ‖a - Y‖ (‖Y‖ + 2 (Q N)^{1/2})`, by the level
  identity (`LevelIdentitySpec`), Cauchy-Schwarz and `SqrtSumSpec`.
* `RtSecondMomentSpec` (the second moment of the telescoping of the solve): for a path `ξ` with
  `E ‖ξ l - Y‖² ≤ t₀ 2^{-l}` and a level `Λ` independent of its increments with
  `P (Λ ≥ l) ≤ 2^{-l}`, the truncated telescoping sum
  `ξ 0 + ∑_{1 ≤ l ≤ min (Λ, L)} 2^l (ξ l - ξ (l-1))` is within `(1 + (1 + 2^{1/2}) L) t₀^{1/2}` of
  `Y` in `L²`.
* `RandomIndexSpec`: for a level `Λ ≤ L` independent of each `F k`,
  `E F Λ = ∑_{k ≤ L} P (Λ = k) E F k`.
* `RtAverageSpec` (the average over the level): if `f (N₀ 2^k)` is at most
  `A + B (1 + log (N₀ 2^k)) + C (N₀ 2^k)^{1/2}`, its average under `rtLaw` is at most
  `A + B (1 + log (2 N₀)) + 2.71 C N₀^{1/2}`, by `E Λ ≤ 1` and `RtLevelSpec`.

Junk values: every integral is of a function assumed or shown integrable; `Real.log` and
`Real.sqrt` are applied to nonnegative quantities, at `N = 0` the sum of `LevelSumSpec` is
empty; `0 ≤ Q`, `0 ≤ t₀`, `0 ≤ B`, `0 ≤ C`, `1 ≤ N₀`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The level sum in expectation: the levels of the plays exceed the level of the minimiser by at
most the regret bound plus `‖a - Y‖ (‖Y‖ + 2 (Q N)^{1/2})`. -/
def LevelSumSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (a Y : E) (X : ℕ → Ω → E) (ts N : ℕ) (Q C : ℝ), 0 ≤ Q →
    (∀ ω, X 1 ω = 0) → (∀ t, 1 ≤ t → MemLp (X t) 2 μ) →
    (∀ t, 1 ≤ t → Integrable (fun ω => ψ (X t ω)) μ) →
    (∀ t, 1 ≤ t → ∫ ω, ‖X (t + 1) ω - Y‖ ^ 2 ∂μ ≤ Q / ((t + ts : ℕ) : ℝ)) →
    ∑ t ∈ Finset.Icc 1 N,
        (∫ ω, ((1 / 2) * ‖X t ω - a‖ ^ 2 + ψ (X t ω)) ∂μ - ((1 / 2) * ‖Y - a‖ ^ 2 + ψ Y)) ≤ C →
    ∑ t ∈ Finset.Icc 1 N, (∫ ω, ψ (X t ω) ∂μ - ψ Y) ≤
      C + ‖a - Y‖ * (‖Y‖ + 2 * Real.sqrt (Q * N))

/-- The truncated randomised telescoping sum is within
`(1 + (1 + 2^{1/2}) L) t₀^{1/2}` of `Y` in `L²`. -/
def RtSecondMomentSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : ℕ) (ξ : ℕ → Ω → E) (Λ : Ω → ℕ) (Y : E) (t₀ : ℝ), 0 ≤ t₀ →
    Measurable Λ → (∀ l, MemLp (ξ l) 2 μ) →
    (∀ l, 1 ≤ l → l ≤ L → IndepFun Λ (fun ω => ξ l ω - ξ (l - 1) ω) μ) →
    (∀ l, 1 ≤ l → l ≤ L → μ.real {ω | l ≤ Λ ω} ≤ (2 : ℝ)⁻¹ ^ l) →
    (∀ l, l ≤ L → ∫ ω, ‖ξ l ω - Y‖ ^ 2 ∂μ ≤ t₀ * (2 : ℝ)⁻¹ ^ l) →
    Real.sqrt (∫ ω, ‖ξ 0 ω + ∑ l ∈ Finset.Icc 1 L,
        (if l ≤ Λ ω then (2 : ℝ) ^ l • (ξ l ω - ξ (l - 1) ω) else 0) - Y‖ ^ 2 ∂μ) ≤
      (1 + (1 + Real.sqrt 2) * L) * Real.sqrt t₀

/-- The mean at an independent random index: `E F Λ = ∑_{k ≤ L} P (Λ = k) E F k`. -/
def RandomIndexSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : ℕ) (Λ : Ω → ℕ) (F : ℕ → Ω → ℝ), Measurable Λ → (∀ ω, Λ ω ≤ L) →
    (∀ k, k ≤ L → Integrable (F k) μ) → (∀ k, k ≤ L → IndepFun Λ (F k) μ) →
    Integrable (fun ω => F (Λ ω) ω) μ ∧
      ∫ ω, F (Λ ω) ω ∂μ = ∑ k ∈ Finset.range (L + 1), μ.real {ω | Λ ω = k} * ∫ ω, F k ω ∂μ

/-- The average over the level: a bound
`A + B (1 + log N) + C N^{1/2}` at `N = N₀ 2^k` averages under `rtLaw` to at most
`A + B (1 + log (2 N₀)) + 2.71 C N₀^{1/2}`. -/
def RtAverageSpec : Prop :=
  ∀ (L N₀ : ℕ) (f : ℕ → ℝ) (A B C : ℝ), 1 ≤ N₀ → 0 ≤ B → 0 ≤ C →
    (∀ k, k ≤ L → f (N₀ * 2 ^ k) ≤
      A + B * (1 + Real.log ((N₀ * 2 ^ k : ℕ) : ℝ)) + C * Real.sqrt ((N₀ * 2 ^ k : ℕ) : ℝ)) →
    ∑ k ∈ Finset.range (L + 1), rtLaw L k * f (N₀ * 2 ^ k) ≤
      A + B * (1 + Real.log (2 * N₀)) + 2.71 * C * Real.sqrt N₀

end BcoDim.Lib
