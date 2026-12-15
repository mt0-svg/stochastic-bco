/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.AntiConc.Gradient

@[expose] public section

/-!
# The Gaussian smoothing at a scale: its smoothness, its growth in the scale, the two-read estimate

Statements for the origin's descent (Lemma "Smoothness" of version 1.2 and Lemma "Two-point estimate" of version 1.2 of the paper, at every scale `s > 0`). The smoothing is
`smoothed φ s y = E φ(y + sW)` with `W` standard Gaussian, its gradient in Stein form is
`steinGrad φ s y = s⁻¹ E[φ(y + sW) W]` (`hasGradientAt_smoothed`).

* `SteinGradLipSpec` (HESS, its global part): for `φ` `L`-Lipschitz the gradient is `L (2/π)^{1/2}/s`-Lipschitz, since
  `⟪∇F_s x - ∇F_s y, u⟫ = s⁻¹ E[(φ(x + sW) - φ(y + sW)) ⟪W, u⟫]` and `E|⟪W, u⟫| = (2/π)^{1/2} ‖u‖`.
* `SmoothUpperSpec`: hence the upper quadratic bound with `β = L (2/π)^{1/2}/s`.
* `SmoothMonoSpec`: for `φ` convex the smoothing grows with the scale (`tW` has the law of `sW₁ + (t² - s²)^{1/2} W₂`,
  then Jensen in `W₂`); at `s = 0` it reads `φ ≤ F_t`.
* `EstMeanSpec`, `EstDirSpec` (EST): two reads at `x + sW₁` and `x + sW₂` with independent noises `z₀ ~ ν₀`,
  `z₁ ~ ν₁`, all four independent, give the estimate `s⁻¹ (φ(x + sW₁) + z₀ - φ(x + sW₂) - z₁) W₁` (`estVal`), square
  integrable and unbiased for `∇F_s x`; when the noises are centred with second moment at most one, its directional
  second moments about the mean are at most `(2 + 10 s² L²)/s²` (the record's `6 s² L²` uses the Poincaré inequality
  for `φ(x + sW)⟪W, u⟫`; here `1 + 3e ≤ 10` comes from the fourth moment `3e² K⁴` of a centred `K`-Lipschitz
  function of `W` with Cauchy and Schwarz).

Junk values: every division is by `s > 0` or by the positive `√(2/π)`; `L ≥ 0`; the noises' moments are hypotheses
on true integrals (`Integrable (z²)`), and `EstMeanSpec` concludes the square integrability that makes the integrals of
`EstDirSpec` true ones.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Origin

open BcoDim.Count BcoDim.Stage

section Est

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

variable (E) in
/-- The law of the two directions and the two noises of an estimate: `(W₁, W₂) ~ N(0, I)²`, `(z₀, z₁) ~ ν₀ ⊗ ν₁`. -/
noncomputable def estLaw (ν₀ ν₁ : Measure ℝ) : Measure ((E × E) × (ℝ × ℝ)) :=
  ((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)

end Est

/-- The estimate of `∇F_s x` from the reads `φ(x + sW₁) + z₀` and `φ(x + sW₂) + z₁`:
`s⁻¹ (φ(x + sW₁) + z₀ - (φ(x + sW₂) + z₁)) W₁`. -/
noncomputable def estVal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ : E → ℝ) (s : ℝ) (x : E)
    (p : (E × E) × (ℝ × ℝ)) : E :=
  (s⁻¹ * (φ (x + s • p.1.1) + p.2.1 - (φ (x + s • p.1.2) + p.2.2))) • p.1.1

/-- HESS: the gradient of the smoothing of an `L`-Lipschitz function at the scale `s > 0` is
`L (2/π)^{1/2}/s`-Lipschitz. -/
def SteinGradLipSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (φ : E → ℝ) (L s : ℝ), 0 ≤ L → 0 < s → (∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) →
    ∀ x y, ‖steinGrad φ s x - steinGrad φ s y‖ ≤ L * Real.sqrt (2 / Real.pi) / s * ‖x - y‖

/-- The smoothing of an `L`-Lipschitz function at the scale `s > 0` lies below its tangent plus
`(β/2) ‖y - x‖²`, `β = L (2/π)^{1/2}/s`. -/
def SmoothUpperSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (φ : E → ℝ) (L s : ℝ), 0 ≤ L → 0 < s → (∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) →
    ∀ x y, smoothed φ s y ≤
      smoothed φ s x + ⟪steinGrad φ s x, y - x⟫ + L * Real.sqrt (2 / Real.pi) / s / 2 * ‖y - x‖ ^ 2

/-- The smoothing of a convex Lipschitz function grows with the scale. -/
def SmoothMonoSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (φ : E → ℝ) (L s t : ℝ), 0 ≤ L → (∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) →
    ConvexOn ℝ Set.univ φ → 0 ≤ s → s ≤ t → ∀ x, smoothed φ s x ≤ smoothed φ t x

/-- EST, the mean: the two-read estimate is square integrable and unbiased for the gradient of the smoothing. -/
def EstMeanSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (φ : E → ℝ) (L s : ℝ) (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (x : E), 0 ≤ L → 0 < s → (∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) →
    Integrable (fun z : ℝ => z ^ 2) ν₀ → Integrable (fun z : ℝ => z ^ 2) ν₁ →
    MemLp (estVal φ s x) 2 (estLaw E ν₀ ν₁) ∧ ∫ p, estVal φ s x p ∂(estLaw E ν₀ ν₁) = steinGrad φ s x

/-- EST, the directional second moments: with centred noises of second moment at most one, every direction `u` has
`E ⟪u, g - ∇F_s x⟫² ≤ (2 + 10 s² L²)/s² ‖u‖²`. -/
def EstDirSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (φ : E → ℝ) (L s : ℝ) (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (x : E), 0 ≤ L → 0 < s → (∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) →
    Integrable (fun z : ℝ => z ^ 2) ν₀ → Integrable (fun z : ℝ => z ^ 2) ν₁ →
    ∫ z, z ∂ν₀ = 0 → ∫ z, z ∂ν₁ = 0 → ∫ z, z ^ 2 ∂ν₀ ≤ 1 → ∫ z, z ^ 2 ∂ν₁ ≤ 1 →
    ∀ u : E, ∫ p, ⟪u, estVal φ s x p - steinGrad φ s x⟫ ^ 2 ∂(estLaw E ν₀ ν₁) ≤
      (2 + 10 * s ^ 2 * L ^ 2) / s ^ 2 * ‖u‖ ^ 2

end BcoDim.Origin
