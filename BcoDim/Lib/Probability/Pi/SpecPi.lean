/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Finite products of probability measures: statements

The laws of a procedure that reads independent blocks of randomness in sequence are finite products
`Measure.pi μ`. Three facts on them.

* `IntegralPiUpdateSpec`: integrating first over the coordinate `t`: for an integrable `F`,
  `∫ F d(pi μ) = ∫ (∫ F (update ω t p) dμ_t(p)) d(pi μ)(ω)`, the inner integrals integrable for almost every `ω`
  (the map `(ω, p) ↦ update ω t p` carries `pi μ ⊗ μ_t` to `pi μ`).
* `LintegralPiUpdateSpec`: the same for a measurable function with values in `[0, ∞]`, with no integrability.
* `IndepBlocksSpec`: functions of disjoint blocks of coordinates are independent: if `f j` reads only the coordinates
  `k` with `blk k = j`, the family `f` is independent under `pi μ`.
* `PiPrefixSpec`: the first `m` coordinates of `pi μ` on `Fin M`, `m ≤ M`, have the law `pi (μ ∘ castLE)`.

Junk values: none; every measure is a probability measure and every function measurable or integrable as stated.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib

/-- Integrating first over one coordinate of a finite product of probability measures. -/
def IntegralPiUpdateSpec : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Ξ : Type) [MeasurableSpace Ξ] (μ : ι → Measure Ξ)
    [∀ k, IsProbabilityMeasure (μ k)] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (ι → Ξ) → E) (t : ι), Integrable F (Measure.pi μ) →
    (∀ᵐ ω ∂(Measure.pi μ), Integrable (fun p => F (Function.update ω t p)) (μ t)) ∧
      ∫ ω, F ω ∂(Measure.pi μ) = ∫ ω, (∫ p, F (Function.update ω t p) ∂(μ t)) ∂(Measure.pi μ)

/-- Integrating first over one coordinate of a finite product of probability measures, for a measurable function
with values in `[0, ∞]`. -/
def LintegralPiUpdateSpec : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Ξ : Type) [MeasurableSpace Ξ] (μ : ι → Measure Ξ)
    [∀ k, IsProbabilityMeasure (μ k)] (F : (ι → Ξ) → ENNReal) (t : ι), Measurable F →
    ∫⁻ ω, F ω ∂(Measure.pi μ) = ∫⁻ ω, (∫⁻ p, F (Function.update ω t p) ∂(μ t)) ∂(Measure.pi μ)

/-- Functions of disjoint blocks of coordinates of a finite product of probability measures are independent. -/
def IndepBlocksSpec : Prop :=
  ∀ (ι : Type) [Fintype ι] (Ξ : Type) [MeasurableSpace Ξ] (μ : ι → Measure Ξ)
    [∀ k, IsProbabilityMeasure (μ k)] (κ : Type) (blk : ι → κ) (β : Type) [MeasurableSpace β]
    (f : κ → (ι → Ξ) → β), (∀ j, Measurable (f j)) →
    (∀ j (ω ω' : ι → Ξ), (∀ k, blk k = j → ω k = ω' k) → f j ω = f j ω') →
    iIndepFun f (Measure.pi μ)

/-- The first `m` coordinates of a product over `Fin M`, `m ≤ M`. -/
def PiPrefixSpec : Prop :=
  ∀ (Ξ : Type) [MeasurableSpace Ξ] (m M : ℕ) (h : m ≤ M) (μ : Fin M → Measure Ξ)
    [∀ k, IsProbabilityMeasure (μ k)],
    (Measure.pi μ).map (fun ω : Fin M → Ξ => fun k : Fin m => ω (Fin.castLE h k)) =
      Measure.pi fun k : Fin m => μ (Fin.castLE h k)

end BcoDim.Lib
