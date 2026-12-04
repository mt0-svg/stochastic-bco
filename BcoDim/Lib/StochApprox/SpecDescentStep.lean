/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecRecur
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# One step of a round of the descent theorem: statements

The pieces of the per-step potential of the descent machine (round `t` is
stochastic gradient on `recurReg F λ c (t - 1)` with steps `τ_k = 1/(μ (k + t₀))`):

* `RecurRegBoundsSpec`: the objective of round `r` is `λ (2^{r+1} - 1)`-strongly convex and
  `(β + λ (2^{r+1} - 1))`-smooth with the field `recurGrad` (an exact polarization of the squared distances);
* `AvgStepSpec`: the running mean of the iterates under a convex objective (Jensen at weights `(k-1)/k`, `1/k`);
* `ContinuousOfBoundsSpec`, `RecurRegContinuousSpec`, `MinContinuousSpec`: continuity of the objective, of `recurReg`
  in the centres and the point, and of a minimiser Lipschitz in the first `r + 1` centres (which reads only those);
* `StepRealSpec`, `StartRealSpec`, `StepSumSpec`: the arithmetic of the steps, `1/τ_k - μ = 1/τ_{k-1}`,
  `2 (1 - β_Φ τ_k) ≥ 1`, `μ t₀ ≤ 2β + 3μ` and `∑_{l ≤ T} τ_l ≤ log(1 + T)/μ`;
* `StrongMinSpec`: the growth away from the minimiser of a strongly convex smooth function;
* `GateSpec`, `SqrtJensenSpec`: lower integrals of functions that need not be measurable: a function equal to a
  measurable `f` or to `⊤` at each point has, when its integral is finite, at most the integral of `f`; and Jensen for
  the square root under a probability measure.

Junk values: `1/((k : ℝ) - 1)` at `k = 1` multiplies `0`, and `s = 0` there; the divisions by `μ (k + t₀)` are by a
positive number under the hypotheses; `x ^ (1/2 : ℝ)` on `ℝ≥0∞` is `⊤` at `⊤`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Lib

/-- The field of `recurReg F λ c r`: `g y + ∑_{k ≤ r} λ 2^k (y - c k)`. -/
noncomputable def recurGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : E → E) (lam : ℝ)
    (c : ℕ → E) (r : ℕ) (y : E) : E :=
  g y + ∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (y - c k)

/-- The objective of round `r` is `λ (2^{r+1} - 1)`-strongly convex and `(β + λ (2^{r+1} - 1))`-smooth with the field
`recurGrad`. -/
def RecurRegBoundsSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : E → ℝ) (g : E → E) (β lam : ℝ) (c : ℕ → E)
    (r : ℕ),
    (∀ x y, F x + ⟪g x, y - x⟫ ≤ F y) →
    (∀ x y, F y ≤ F x + ⟪g x, y - x⟫ + β / 2 * ‖y - x‖ ^ 2) →
    (∀ y z, recurReg F lam c r y + ⟪recurGrad g lam c r y, z - y⟫ + lam * (2 ^ (r + 1) - 1) / 2 * ‖z - y‖ ^ 2 ≤
        recurReg F lam c r z) ∧
      ∀ y z, recurReg F lam c r z ≤
        recurReg F lam c r y + ⟪recurGrad g lam c r y, z - y⟫ + (β + lam * (2 ^ (r + 1) - 1)) / 2 * ‖z - y‖ ^ 2

/-- The running mean under a function above its tangents: `k (Φ((s + x)/k) - v) ≤ (k - 1)(Φ(s/(k-1)) - v) + (Φ x - v)`,
with `s = 0` at `k = 1`. -/
def AvgStepSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : E → ℝ) (G : E → E),
    (∀ y z, Φ y + ⟪G y, z - y⟫ ≤ Φ z) →
    ∀ (k : ℕ) (s x : E) (v : ℝ), 1 ≤ k → (k = 1 → s = 0) →
      (k : ℝ) * (Φ ((1 / (k : ℝ)) • (s + x)) - v) ≤
        ((k : ℝ) - 1) * (Φ ((1 / ((k : ℝ) - 1)) • s) - v) + (Φ x - v)

/-- A function with the two-sided bounds of a convex smooth function is continuous. -/
def ContinuousOfBoundsSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : E → ℝ) (g : E → E) (β : ℝ),
    (∀ x y, F x + ⟪g x, y - x⟫ ≤ F y) →
    (∀ x y, F y ≤ F x + ⟪g x, y - x⟫ + β / 2 * ‖y - x‖ ^ 2) → Continuous F

/-- `recurReg` is continuous in the centres (product topology) and the point, and reads only the first `r + 1`
centres. -/
def RecurRegContinuousSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : E → ℝ) (lam : ℝ) (r : ℕ), Continuous F →
    (Continuous fun p : (ℕ → E) × E => recurReg F lam p.1 r p.2) ∧
      ∀ c c' : ℕ → E, (∀ k ≤ r, c k = c' k) → recurReg F lam c r = recurReg F lam c' r

/-- A map of the centres Lipschitz in the first `r + 1` of them is continuous for the product topology and reads only
those. -/
def MinContinuousSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] (m : (ℕ → E) → E) (r : ℕ) (A : ℝ) (w : ℕ → ℝ), 0 < A →
    (∀ c c', A * ‖m c - m c'‖ ≤ ∑ k ∈ Finset.range (r + 1), w k * ‖c k - c' k‖) →
    Continuous m ∧ ∀ c c', (∀ k ≤ r, c k = c' k) → m c = m c'

/-- One step of a round on reals: with `τ_k = 1/(μ (k + t₀))` and `t₀ ≥ 2 β_Φ/μ`, the one-step bound of a round
`Q ≤ (1 - μ τ_k) D - 2 τ_k (1 - β_Φ τ_k) P + τ_k² σ²` with `P ≥ 0` gives `Q/τ_k + P ≤ D/τ_{k-1} + τ_k σ²`. -/
def StepRealSpec : Prop :=
  ∀ (μ βΦ σ2 D P Q : ℝ) (t0 k : ℕ), 0 < μ → 0 < βΦ → 2 * βΦ / μ ≤ t0 → 1 ≤ k → 0 ≤ P →
    Q ≤ (1 - μ * (1 / (μ * (k + t0)))) * D - 2 * (1 / (μ * (k + t0))) * (1 - βΦ * (1 / (μ * (k + t0)))) * P +
      (1 / (μ * (k + t0))) ^ 2 * σ2 →
    Q * (μ * (k + t0)) + P ≤ D * (μ * ((k : ℝ) - 1 + t0)) + 1 / (μ * (k + t0)) * σ2

/-- The start of a round: `t₀ = ⌈2 (β + μ)/μ⌉` is at least `2 (β + μ)/μ` and `1`, and `μ t₀ ≤ 2β + 3μ`. -/
def StartRealSpec : Prop :=
  ∀ β μ : ℝ, 0 ≤ β → 0 < μ →
    2 * (β + μ) / μ ≤ (⌈2 * (β + μ) / μ⌉₊ : ℝ) ∧ 1 ≤ ⌈2 * (β + μ) / μ⌉₊ ∧
      μ * (⌈2 * (β + μ) / μ⌉₊ : ℝ) ≤ 2 * β + 3 * μ

/-- The steps of a round summed: `∑_{l=1}^{T} 1/(μ (l + t₀)) ≤ log(1 + T)/μ` for `t₀ ≥ 1`. -/
def StepSumSpec : Prop :=
  ∀ (μ : ℝ) (t0 T : ℕ), 0 < μ → 1 ≤ t0 →
    ∑ l ∈ Finset.Icc 1 T, 1 / (μ * ((l : ℝ) + t0)) ≤ Real.log (1 + T) / μ

/-- A function equal at each point to a measurable `f` or to `⊤` has, when its lower integral is finite, at most the
integral of `f`. -/
def GateSpec : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) (f g : α → ℝ≥0∞), Measurable f →
    (∀ x, g x = f x ∨ g x = ⊤) → ∫⁻ x, g x ∂μ ≠ ⊤ → ∫⁻ x, g x ∂μ ≤ ∫⁻ x, f x ∂μ

/-- Jensen for the square root under a probability measure, for every function: `∫⁻ f^{1/2} ≤ (∫⁻ f)^{1/2}`. -/
def SqrtJensenSpec : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ≥0∞),
    ∫⁻ x, f x ^ (1 / 2 : ℝ) ∂μ ≤ (∫⁻ x, f x ∂μ) ^ (1 / 2 : ℝ)

/-- The growth of a strongly convex smooth function away from a minimiser: `μ/2 ‖z - y‖² ≤ Φ z - Φ y` (the field
vanishes at the minimiser by the smoothness bound). -/
def StrongMinSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : E → ℝ) (G : E → E) (μ βΦ : ℝ) (y : E),
    (∀ u z, Φ u + ⟪G u, z - u⟫ + μ / 2 * ‖z - u‖ ^ 2 ≤ Φ z) →
    (∀ u z, Φ z ≤ Φ u + ⟪G u, z - u⟫ + βΦ / 2 * ‖z - u‖ ^ 2) →
    (∀ z, Φ y ≤ Φ z) → ∀ z, μ / 2 * ‖z - y‖ ^ 2 ≤ Φ z - Φ y

end BcoDim.Lib
