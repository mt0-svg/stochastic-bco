/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The one-step moment inequality and the moment recursions: statements

For an integer `q ≥ 1` the coefficients
`c*_{q,k} = q [k = 2] + ∑_{2 ≤ j ≤ q} ∑_{i ≤ j} C(q,j) C(j,i) 2^i [2j - i = k]` (`cStar`).

* `OneStepPathwiseSpec`: `‖Φ - h ξ‖^{2q} ≤ ‖Φ‖^{2q} - 2 q h ‖Φ‖^{2q-2} ⟪Φ, ξ⟫
  + ∑_{2 ≤ k ≤ 2q} c*_{q,k} ‖Φ‖^{2q-k} (h ‖ξ‖)^k` for vectors `Φ, ξ` and `h ≥ 0` (the binomial
  expansion of `(A + B)^q`, `A = ‖Φ‖²`, `B = -2h⟪Φ, ξ⟫ + h²‖ξ‖²`, with `B^j ≤ |B|^j` for `j ≥ 2`).
* `OneStepMomentSpec`: for `Φ` measurable for a sub-σ-algebra `m`, `E[ξ | m] = 0` and
  `E[‖ξ‖^k | m] ≤ σ^k` for `2 ≤ k ≤ 2q`,
  `E ‖Φ - h ξ‖^{2q} ≤ E ‖Φ‖^{2q} + ∑_k c*_{q,k} E ‖Φ‖^{2q-k} (h σ)^k`.
* `CondLyapunovSpec`: `E[‖ξ‖^{2q} | m] ≤ σ^{2q}` gives `E[‖ξ‖^k | m] ≤ σ^k` for `k ≤ 2q`
  (conditional Jensen).
* `LyapunovSpec`: `E ‖Φ‖^{2q} ≤ π^{2q}` gives `E ‖Φ‖^j ≤ π^j` for `j ≤ 2q`.
* `LpFdRecursionSpec` (the contraction recursion on real sequences, with `D_m = δ_m^{2q}`, `P_m = π_m^{2q}`,
  `Γ = γ^{2q}`): if `π_m ≤ (1 - a) δ_m`,
  `δ_{m+1}^{2q} ≤ π_m^{2q} + ∑_k c*_{q,k} π_m^{2q-k} u^k`, `δ_0 = 0`, `0 < a ≤ a⋆ ≤ 1` and
  `∑_k c*_{q,k} γ^{-k} a⋆^{k/2-1} ≤ 2q - q(2q-1) a⋆`, then `δ_m ≤ γ u / a^{1/2}` for every `m`.
* `BatchMomRecursionSpec` (the batch moment bound on real sequences, `m_j = M_j^{2q}`): if `M_1 ≤ μ`,
  `M_{j+1}^{2q} ≤ M_j^{2q} + ∑_k c*_{q,k} M_j^{2q-k} μ^k` and `∑_k c*_{q,k} γ^{-k} ≤ q` with
  `γ ≥ 1`, then `M_j ≤ γ (j)^{1/2} μ` for `j ≥ 1`.

The recursions are stated on the `2q`-th roots so that every power is a natural power; the
constant `Γ` of `LpFdRecursionSpec` is `γ^{2q}`, a parameter fixed by its inequality, never a literal.

Junk values: the truncated subtractions `2q - 2`, `2q - k`, `2j - i` are read at `q ≥ 1`,
`k ≤ 2q`, `i ≤ j`; every integral is of a function in `L^{2q}` or a product of such; `0 < a`,
`0 < γ`, `0 ≤ h`, `0 ≤ σ`, `0 ≤ u`, `0 ≤ μ`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The coefficients of the one-step moment inequality:
`c*_{q,k} = q [k = 2] + ∑_{2 ≤ j ≤ q} ∑_{i ≤ j} C(q,j) C(j,i) 2^i [2j - i = k]`. -/
noncomputable def cStar (q k : ℕ) : ℝ :=
  (if k = 2 then (q : ℝ) else 0) +
    ∑ j ∈ Finset.Icc 2 q, ∑ i ∈ Finset.range (j + 1),
      if 2 * j - i = k then (q.choose j : ℝ) * (j.choose i : ℝ) * 2 ^ i else 0

/-- The one-step inequality, pathwise. -/
def OneStepPathwiseSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : ℕ) (Φ ξ : E) (h : ℝ),
    1 ≤ q → 0 ≤ h →
    ‖Φ - h • ξ‖ ^ (2 * q) ≤ ‖Φ‖ ^ (2 * q) - 2 * q * h * ‖Φ‖ ^ (2 * q - 2) * ⟪Φ, ξ⟫
      + ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k * ‖Φ‖ ^ (2 * q - k) * (h * ‖ξ‖) ^ k

/-- The one-step moment inequality in expectation. -/
def OneStepMomentSpec : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure[mΩ] Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (q : ℕ) (Φ ξ : Ω → E) (h σ : ℝ), 1 ≤ q → 0 ≤ h → 0 ≤ σ →
    m ≤ mΩ → StronglyMeasurable[m] Φ →
    MemLp Φ ((2 * q : ℕ) : ENNReal) μ → MemLp ξ ((2 * q : ℕ) : ENNReal) μ →
    μ[ξ | m] =ᵐ[μ] 0 →
    (∀ k ∈ Finset.Icc 2 (2 * q), μ[fun ω => ‖ξ ω‖ ^ k | m] ≤ᵐ[μ] fun _ => σ ^ k) →
    ∫ ω, ‖Φ ω - h • ξ ω‖ ^ (2 * q) ∂μ ≤ ∫ ω, ‖Φ ω‖ ^ (2 * q) ∂μ
      + ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k * (∫ ω, ‖Φ ω‖ ^ (2 * q - k) ∂μ) * (h * σ) ^ k

/-- The conditional Lyapunov inequality: a conditional moment of order `2q` at most `σ^{2q}`
bounds the conditional moments of the orders `k ≤ 2q` by `σ^k`. -/
def CondLyapunovSpec : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure[mΩ] Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (E : Type) [NormedAddCommGroup E] (q : ℕ) (ξ : Ω → E) (σ : ℝ),
    1 ≤ q → 0 ≤ σ → m ≤ mΩ → MemLp ξ ((2 * q : ℕ) : ENNReal) μ →
    μ[fun ω => ‖ξ ω‖ ^ (2 * q) | m] ≤ᵐ[μ] (fun _ => σ ^ (2 * q)) →
    ∀ k ≤ 2 * q, μ[fun ω => ‖ξ ω‖ ^ k | m] ≤ᵐ[μ] fun _ => σ ^ k

/-- Lyapunov's inequality: a moment of order `2q` at most `π^{2q}` bounds the moments of the
orders `j ≤ 2q` by `π^j`. -/
def LyapunovSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Type) [NormedAddCommGroup E] (q : ℕ) (Φ : Ω → E) (π : ℝ), 1 ≤ q → 0 ≤ π →
    MemLp Φ ((2 * q : ℕ) : ENNReal) μ → ∫ ω, ‖Φ ω‖ ^ (2 * q) ∂μ ≤ π ^ (2 * q) →
    ∀ j ≤ 2 * q, ∫ ω, ‖Φ ω‖ ^ j ∂μ ≤ π ^ j

/-- The contraction recursion on real sequences: the factor `1 - a` and the one-step inequality keep
`δ_m ≤ γ u / a^{1/2}` when `γ` satisfies the inequality of the constant. -/
def LpFdRecursionSpec : Prop :=
  ∀ (q : ℕ) (a aₛ u γ : ℝ) (δ π : ℕ → ℝ), 1 ≤ q → 0 < a → a ≤ aₛ → aₛ ≤ 1 → 0 ≤ u → 0 < γ →
    ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k * γ⁻¹ ^ k * Real.sqrt aₛ ^ (k - 2) ≤
      2 * q - q * (2 * q - 1) * aₛ →
    δ 0 = 0 → (∀ i, 0 ≤ δ i) → (∀ i, 0 ≤ π i) → (∀ i, π i ≤ (1 - a) * δ i) →
    (∀ i, δ (i + 1) ^ (2 * q) ≤
      π i ^ (2 * q) + ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k * π i ^ (2 * q - k) * u ^ k) →
    ∀ i, δ i ≤ γ * u / Real.sqrt a

/-- The batch moment bound on real sequences: `M_j ≤ γ j^{1/2} μ` for `j ≥ 1`. -/
def BatchMomRecursionSpec : Prop :=
  ∀ (q : ℕ) (μ γ : ℝ) (M : ℕ → ℝ), 1 ≤ q → 0 ≤ μ → 1 ≤ γ →
    ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k * γ⁻¹ ^ k ≤ q →
    (∀ j, 0 ≤ M j) → M 1 ≤ μ →
    (∀ j, 1 ≤ j → M (j + 1) ^ (2 * q) ≤
      M j ^ (2 * q) + ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k * M j ^ (2 * q - k) * μ ^ k) →
    ∀ j, 1 ≤ j → M j ≤ γ * Real.sqrt j * μ

end BcoDim.Lib
