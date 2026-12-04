/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecRtMeasure

/-!
# The level as the first coordinate of a product space: statements

The level `Λ` of the randomised telescoping sum (law `rtMeasure L`) drawn independently of a run `ω ~ μ`, on the
product `rtMeasure L ⊗ μ`: its tail is `Pr (Λ ≥ l) = 2^{-l}` for `l ≤ L` (`∑_{l ≤ k < L} 2^{-(k+1)} + 2^{-L}`), the
integral of a function of `(Λ, ω)` is the `rtLaw`-weighted sum of the integrals at the levels `0, ..., L`, and the image
of the product by a measurable map is the `rtLaw`-weighted mixture of the images of `μ` at the levels.

Junk values: the levels above `L` have weight `0`; the vector clause takes `[CompleteSpace E]` (the Bochner integral
is `0` otherwise) and the integrability of the slices `k ≤ L` plus the joint measurability, from which the
integrability on the product is concluded, so the integrals are true ones.
-/

@[expose] public section

open MeasureTheory

namespace BcoDim.Lib

/-- The tail of the level: `∑_{l ≤ k ≤ L} rtLaw L k = 2^{-l}` for `l ≤ L`. -/
def RtTailSpec : Prop :=
  ∀ L l : ℕ, l ≤ L → ∑ k ∈ Finset.range (L + 1), (if l ≤ k then rtLaw L k else 0) = (2 : ℝ)⁻¹ ^ l

/-- The level as the first coordinate of the product `rtMeasure L ⊗ μ`: its tail, the integrals, the images. -/
def RtProdSpec : Prop :=
  ∀ (L : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    (∀ l, l ≤ L → ((rtMeasure L).prod μ).real {p | l ≤ p.1} = (2 : ℝ)⁻¹ ^ l) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (F : ℕ × Ω → E),
      AEStronglyMeasurable F ((rtMeasure L).prod μ) → (∀ k, k ≤ L → Integrable (fun ω => F (k, ω)) μ) →
      Integrable F ((rtMeasure L).prod μ) ∧
        ∫ p, F p ∂((rtMeasure L).prod μ) = ∑ k ∈ Finset.range (L + 1), rtLaw L k • ∫ ω, F (k, ω) ∂μ) ∧
    ∀ (β : Type) [MeasurableSpace β] (F : ℕ × Ω → β), Measurable F →
      ((rtMeasure L).prod μ).map F =
        ∑ k ∈ Finset.range (L + 1), ENNReal.ofReal (rtLaw L k) • μ.map fun ω => F (k, ω)

end BcoDim.Lib
