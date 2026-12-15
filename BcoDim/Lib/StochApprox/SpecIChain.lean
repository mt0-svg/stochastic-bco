/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# A chain driven by independent inputs: statements

The state of a stochastic approximation run evolves as `x₀ = x`, `x_{n+1} = G x_n ξ_n`, where the inputs `ξ_n` are
independent with laws `Q n` that may differ from step to step (the noise laws of the class N3 vary by round). The
inputs live on `ℕ → Ξ` with the product law `iLaw Q = ⊗_n Q n`.

* `iChain G x ξ n`: the state after `n` steps.
* `IChainMeasSpec`: the state after `n` steps is jointly measurable in the start and the inputs.
* `IChainStepLintegralSpec`, `IChainStepIntegralSpec`: the state `x_n` reads only `ξ_0, ..., ξ_{n-1}`, so a function
  of `(x_n, ξ_n)` has the mean of its partial mean in `ξ_n ∼ Q n`: `E H(x_n, ξ_n) = E ∫ H(x_n, a) dQ_n(a)`, for `H`
  measurable and nonnegative (lower integrals) or measurable and bounded (integrals). Every conditional mean "given
  the past of step `n`" of the run's analysis is read through these.
* `IChainPotSpec`: a potential `Φ` with `∫ Φ(G x a) dQ_n(a) ≤ α Φ(x) + c` at every state and step satisfies
  `E Φ(x_n) ≤ αⁿ Φ(x) + c Σ_{k < n} α^k`.

Each `...Spec` is a closed statement, every variable bound; a proof file proves `theorem foo : FooSpec`.

Junk values: none; the laws are probability measures and the bounded integrands are integrable.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace BcoDim.Lib

/-- The chain driven by the inputs `ξ`: `x₀ = x`, `x_{n+1} = G x_n ξ_n`. -/
def iChain {S Ξ : Type*} (G : S → Ξ → S) (x : S) (ξ : ℕ → Ξ) : ℕ → S
  | 0 => x
  | n + 1 => G (iChain G x ξ n) (ξ n)

/-- The law of independent inputs, `ξ_n ∼ Q n`. -/
noncomputable def iLaw {Ξ : Type*} [MeasurableSpace Ξ] (Q : ℕ → ProbabilityMeasure Ξ) : Measure (ℕ → Ξ) :=
  Measure.infinitePi fun n => (Q n : Measure Ξ)

/-- The state after `n` steps is measurable in the start and the inputs. -/
def IChainMeasSpec : Prop :=
  ∀ (S Ξ : Type) [MeasurableSpace S] [MeasurableSpace Ξ] (G : S → Ξ → S),
    Measurable (fun p : S × Ξ => G p.1 p.2) → ∀ n, Measurable fun p : S × (ℕ → Ξ) => iChain G p.1 p.2 n

/-- A nonnegative function of `(x_n, ξ_n)` has the mean of its partial mean in `ξ_n`. -/
def IChainStepLintegralSpec : Prop :=
  ∀ (S Ξ : Type) [MeasurableSpace S] [MeasurableSpace Ξ] (G : S → Ξ → S) (Q : ℕ → ProbabilityMeasure Ξ)
    (H : S × Ξ → ℝ≥0∞), Measurable (fun p : S × Ξ => G p.1 p.2) → Measurable H → ∀ (x : S) (n : ℕ),
    ∫⁻ ξ, H (iChain G x ξ n, ξ n) ∂iLaw Q = ∫⁻ ξ, ∫⁻ a, H (iChain G x ξ n, a) ∂(Q n : Measure Ξ) ∂iLaw Q

/-- A bounded function of `(x_n, ξ_n)` has the mean of its partial mean in `ξ_n`. -/
def IChainStepIntegralSpec : Prop :=
  ∀ (S Ξ : Type) [MeasurableSpace S] [MeasurableSpace Ξ] (G : S → Ξ → S) (Q : ℕ → ProbabilityMeasure Ξ)
    (H : S × Ξ → ℝ) (C : ℝ), Measurable (fun p : S × Ξ => G p.1 p.2) → Measurable H → (∀ y, |H y| ≤ C) →
    ∀ (x : S) (n : ℕ),
    ∫ ξ, H (iChain G x ξ n, ξ n) ∂iLaw Q = ∫ ξ, ∫ a, H (iChain G x ξ n, a) ∂(Q n : Measure Ξ) ∂iLaw Q

/-- The potential bound: one step raises `Φ` to at most `α Φ + c` in mean, at every state and step. -/
def IChainPotSpec : Prop :=
  ∀ (S Ξ : Type) [MeasurableSpace S] [MeasurableSpace Ξ] (G : S → Ξ → S) (Q : ℕ → ProbabilityMeasure Ξ)
    (Φ : S → ℝ≥0∞) (α c : ℝ≥0∞), Measurable (fun p : S × Ξ => G p.1 p.2) → Measurable Φ →
    (∀ n x, ∫⁻ a, Φ (G x a) ∂(Q n : Measure Ξ) ≤ α * Φ x + c) →
    ∀ (x : S) (n : ℕ), ∫⁻ ξ, Φ (iChain G x ξ n) ∂iLaw Q ≤ α ^ n * Φ x + c * ∑ k ∈ Finset.range n, α ^ k

end BcoDim.Lib
