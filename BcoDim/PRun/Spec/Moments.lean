/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Interface: the solve's moments in the count

The count reads a solve's output `v` through its law `μ` (a probability measure on `E`, square integrable) and two
bounds about the exact output `v₀`: the mean `‖𝔼 v - v₀‖ ≤ β` and the second moment `𝔼 ‖v - v₀‖² ≤ β`. With `ε = v - v₀`:

* `DriftMomSpec` (the solve's part of Lemma "Drift"): if `0 ≤ F(v) ≤ Ψ + 1{‖v‖ ≤ C_v} (D + ⟪ε, c⟫ + q ‖ε‖²)` for every `v`,
  with `D, q ≥ 0`, `δ > 0` and `‖v₀‖ + δ ≤ C_v`, then `∫⁻ F ≤ Ψ + D + ‖c‖ β (1 + 1/δ) + q β`. The truncated mean of
  `⟪ε, c⟫` is the mean less the part on `{‖v‖ > C_v} ⊆ {‖ε‖ > δ}`, where `‖ε‖ ≤ ‖ε‖²/δ`.
* `FailMomSpec` (the solve's part of the failure potential): if `F(v) ≤ R + 1{‖ε‖ > δ} + (max(Y + ⟪ε, c⟫ - m, 0))²/a²
  + q ‖ε‖²/a'` for every `v`, with `‖c‖ β ≤ m`, `‖c‖² β + 3 m² ≤ w`, `q ≥ 0`, `δ, a, a' > 0`, then
  `∫⁻ F ≤ R + β/δ² + (max(Y, 0)² + w)/a² + q β/a'`. Chebyshev for the first term; for the second,
  `(max(y + d, 0))² ≤ (max(y, 0) + d)²` and `𝔼 (max(Y, 0) + L - m)² ≤ max(Y, 0)² + 𝔼 (L - m)²` with `𝔼 L ≤ m`
  (the step of Kolmogorov's inequality as a potential); Markov for the third.

`F` need not be measurable: the lower integral is bounded through the integrable majorant.

Junk values: `1/δ`, `β/δ²`, `/a²` and `/a'` read with positive `δ`, `a`, `a'` (hypotheses).
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.PRun

/-- The solve's part of Lemma "Drift": the mean of a function bounded by the potential plus, without the abort, a constant,
a linear term in the error and its square. -/
def DriftMomSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (v0 c : E) (β δ Cv Ψ D q : ℝ) (F : E → ℝ),
    MemLp id 2 μ → ‖∫ v, v ∂μ - v0‖ ≤ β → ∫ v, ‖v - v0‖ ^ 2 ∂μ ≤ β → 0 < δ → ‖v0‖ + δ ≤ Cv → 0 ≤ D → 0 ≤ q →
    (∀ v, 0 ≤ F v) →
    (∀ v, F v ≤ Ψ + if ‖v‖ ≤ Cv then D + ⟪v - v0, c⟫ + q * ‖v - v0‖ ^ 2 else 0) →
    ∫⁻ v, ENNReal.ofReal (F v) ∂μ ≤ ENNReal.ofReal (Ψ + D + ‖c‖ * β * (1 + 1 / δ) + q * β)

/-- The solve's part of the failure potential: Chebyshev on the abort, the step of Kolmogorov's inequality on the
linear term, Markov on the square. -/
def FailMomSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (v0 c : E) (β δ Y m w q a a' : ℝ) (R : ℝ≥0∞)
    (F : E → ℝ≥0∞),
    MemLp id 2 μ → ‖∫ v, v ∂μ - v0‖ ≤ β → ∫ v, ‖v - v0‖ ^ 2 ∂μ ≤ β → 0 < δ → 0 < a → 0 < a' →
    ‖c‖ * β ≤ m → ‖c‖ ^ 2 * β + 3 * m ^ 2 ≤ w → 0 ≤ q →
    (∀ v, F v ≤ R + (if δ < ‖v - v0‖ then 1 else 0) +
      ENNReal.ofReal (max (Y + ⟪v - v0, c⟫ - m) 0 ^ 2 / a ^ 2) + ENNReal.ofReal (q * ‖v - v0‖ ^ 2 / a')) →
    ∫⁻ v, F v ∂μ ≤ R + ENNReal.ofReal (β / δ ^ 2) + ENNReal.ofReal ((max Y 0 ^ 2 + w) / a ^ 2) +
      ENNReal.ofReal (q * β / a')

end BcoDim.PRun
