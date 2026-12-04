/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Run

/-!
# The descent theorem as a machine: statement

The descent on an oracle machine. The objective is a family `F i` of
convex `β`-smooth functions on a finite-dimensional space `E` (two-sided bounds of a field `g i`, the form of
`BcoDim.Lib.RecurSpec`), indexed by the input `i`, with a lower bound `Flow i`. The oracle `Or` answers a query `(i, z)`
with an estimate of `g i z`: square integrable, of mean `g i z`, of variance at most `σ²`, and of mean bill at most
`κ (F i z - Flow i)`, under every noise of a class `C` closed under the shift.

The descent from `(i, x₀)` runs `S + 1` rounds of `T` steps: round `t` is stochastic gradient on
`F^{(t-1)} = F + ∑_{k < t} (λ 2^k/2) ‖· - x̂ k‖²` from `x̂ (t-1)` with steps `1/(Λ_{t-1} (k + t₀))`,
`Λ_{t-1} = λ (2^t - 1)`, `t₀ = ⌈2 (β + Λ_{t-1})/Λ_{t-1}⌉`, each step one call of the oracle at the iterate, and
`x̂ t` is the mean of its iterates; the output is `x̂ (S + 1)`. Its parameters `λ`, `β`, `S`, `T` are fixed before the
loss, so the machine is (`∃ D` before `∀ φ`).

`DescentSpecN` (the descent theorem, items 1 to 3, with the parameter inequalities of
`BcoDim.OriginParams.Valid` with `Δ` in place of `C₁ h`): from every `x₀` with `F i x₀ - Flow i ≤ Δ`, the output
`x̂` has `E ‖g i x̂‖ ≤ (7/8) η`, `E (F i x̂ - Flow i) ≤ (103/100) Δ`, `E ‖x̂ - x₀‖ ≤ 6Δ/η`, and the mean bill is at most
`κ (103/100) (S + 1) T Δ`. The machine makes `(S + 1) T` calls of the oracle and nothing else.

Junk values: the means are lower integrals of `ENNReal.ofReal` of real quantities, which would count a negative
value as `0`; here `‖·‖ ≥ 0` and `F i x̂ - Flow i ≥ 0` by hypothesis, so nothing is lost; the divisions are by `η > 0`,
`Δ > 0` and `λ = η²/(8Δ) > 0`; `log (1 + T)` at `T ≥ 0`; the oracle's integrals are of a law assumed square
integrable, and the laws `olawN` are probability measures.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib.Bandit

namespace BcoDim.Lib

/-- The descent theorem as a machine: for an oracle `Or` and the parameters `λ`, `β`, `S`, `T`, a descent machine of
`(S + 1) T` oracle calls with the three output bounds and the bill of the descent theorem, for every loss and every
objective `F` for which the oracle is unbiased with variance at most `σ²` and bill at most `κ (F - Flow)`. -/
def DescentSpecN : Prop :=
  ∀ (X ι E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Or : Machine X (ι × E) E) (lam β : ℝ) (S T : ℕ), 0 < lam → 1 ≤ T →
    ∃ D : Machine X (ι × E) E, D.bound ≤ (S + 1) * T * Or.bound ∧
      ∀ (φ : X → ℝ) (b : X → ℝ≥0∞) (C : Set NoiseSeq) (adm : Set ι) (F : ι → E → ℝ) (g : ι → E → E)
        (Flow : ι → ℝ) (η Δ σ2 κ : ℝ), Measurable φ → Measurable b → ShiftClosed C →
        0 < η → 0 < Δ → lam = η ^ 2 / (8 * Δ) → lam ≤ β → β / lam ≤ 2 ^ S → 1 ≤ S → 0 ≤ σ2 → 0 ≤ κ →
        2304 * (S : ℝ) ^ 2 * (σ2 / η ^ 2) * Real.log (1 + T) + 23168 * (S : ℝ) ^ 2 * (β * Δ / η ^ 2) + 2560 ≤ T →
        (∀ i ∈ adm, ∀ x y, F i x + ⟪g i x, y - x⟫ ≤ F i y) →
        (∀ i ∈ adm, ∀ x y, F i y ≤ F i x + ⟪g i x, y - x⟫ + β / 2 * ‖y - x‖ ^ 2) →
        (∀ i ∈ adm, ∀ x, Flow i ≤ F i x) →
        (∀ N ∈ C, ∀ i ∈ adm, ∀ z, MemLp id 2 (Or.olawN N φ (i, z))) →
        (∀ N ∈ C, ∀ i ∈ adm, ∀ z, ∫ γ, γ ∂(Or.olawN N φ (i, z)) = g i z) →
        (∀ N ∈ C, ∀ i ∈ adm, ∀ z, ∫ γ, ‖γ - g i z‖ ^ 2 ∂(Or.olawN N φ (i, z)) ≤ σ2) →
        (∀ N ∈ C, ∀ i ∈ adm, ∀ z, Or.ecostN N φ b (i, z) ≤ ENNReal.ofReal (κ * (F i z - Flow i))) →
        ∀ N ∈ C, ∀ i ∈ adm, ∀ x0 : E, F i x0 - Flow i ≤ Δ →
          ∫⁻ y, ENNReal.ofReal ‖g i y‖ ∂(D.olawN N φ (i, x0)) ≤ ENNReal.ofReal (7 / 8 * η) ∧
          ∫⁻ y, ENNReal.ofReal (F i y - Flow i) ∂(D.olawN N φ (i, x0)) ≤ ENNReal.ofReal (103 / 100 * Δ) ∧
          ∫⁻ y, ENNReal.ofReal ‖y - x0‖ ∂(D.olawN N φ (i, x0)) ≤ ENNReal.ofReal (6 * Δ / η) ∧
          D.ecostN N φ b (i, x0) ≤ ENNReal.ofReal (κ * (103 / 100 * (S + 1) * T * Δ))

end BcoDim.Lib
