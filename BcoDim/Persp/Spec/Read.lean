/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Solve
public import BcoDim.Stage.AntiConc.Gradient
public import BcoDim.Lib.Bandit.N3.Noise

/-!
# Interface: the screened read of the perspective solve (Lemma "One read")

The read of Section 6 of the paper at a point `w` of the cut, in the frame's coordinates, as a function of the
step's input `ξ = (W, ζ₊, ζ₋)`: the plays `R w ± W/2` return `Y± = φ(R w ± W/2) + ζ±`, the raw estimates are
`M̂ = (½(Y₊ + Y₋) - f_ref)/h` and `m̂ = (R/h)(Y₊ - Y₋) W`, and the screen `𝒢` is the observable event
`|W|² ≤ d + 2(dt)^{1/2} + 2t`, `|⟪W, u⟫| ≤ (2t)^{1/2}` for the unit vectors `u` of `s` and of `w` (the vector `0` when
`s = 0` or `w = 0`, whose condition holds), `|Y₊ - Y₋| ≤ B₁`, `|½(Y₊ + Y₋) - f_ref| ≤ B₂`. The screened read is
`(M̂, m̂)` on `𝒢` and `(B, 0)` off it (`psRead`). The input of a step has the law `N(0, I) ⊗ ν ⊗ ν'` for the two
rounds' noise laws (`psStepLaw`).

* `psGM P φ w = (R/h) ∇F_{1/2}(R w)`, with `∇F_{1/2} = steinGrad φ (1/2)` (the gradient of the kernel `psM`).
* `PSReadSpec` (Lemma "One read" (a) to (e), as Lemma "Moments of the estimate" uses it): at a point `w` of the cut, under (S1) to (S7) and
  for two `1`-subgaussian noise laws, with `δ_tr = (ω c/(3 K Q_β))²` and `t = log(17/δ_tr)`:
  the value read's bias is at most `β_M = (H_M + 1/h) δ_tr^{1/2}` and its second moment about `B` at most
  `(H_M + 1/h)²`; the gradient read's bias along every `u` is at most `15^{1/2} R |u| δ_tr^{1/2}/h`, its second
  moment at most `15 d R²/h²` and along every `u` at most `15 R² |u|²/h²`; and always `|M̃ - B| ≤ H₁`,
  `|m̃| ≤ (R/h) B₁ (d^{1/2} + (2t)^{1/2})`, `|⟪m̃, u_s⟫| ≤ (R/h) B₁ (2t)^{1/2}` for the unit vector `u_s` of `s`, and
  `|⟪m̃, w⟫| ≤ (R/h) B₁ (2t)^{1/2} |w|`.
* `psReadObs`: the same read from the direction and the two observations, what the machine computes; `PSReadMeasSpec`:
  it is measurable.

The proof: the mean by the symmetry `W ↦ -W` (Stein's identity is not needed for the mean, only for `psGM` being the
gradient, `oracleAnti_grad`); the second moments with `E|W|⁴ = d(d + 2)`, `E|W|²⟪W, u⟫² = (d + 2)|u|²` and the
variance bound of the sub-Gaussian concentration of a Lipschitz function in place of Gaussian Poincaré; the screen's
probability by Laurent and Massart's chi-square tail (port of TauCeti's `measureReal_ge_le_exp_of_mgf_le`, credit
TauCeti), the Gaussian tail along a unit vector and the sub-Gaussian tails of the noises; the biases by Cauchy and
Schwarz with the screen's probability.

Junk values: `‖v‖⁻¹ • v` is `0` at `v = 0`, which makes the screen's condition along it trivial; `psRead` divides by
`h > 0` under `Valid`; `Real.log (17/δ_tr)` at `δ_tr > 0` under `Valid`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

section Defs

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The gradient of the kernel, `(R/h) ∇F_{1/2}(R w)`. -/
noncomputable def psGM (P : PSParams) (φ : E → ℝ) (w : E) : E := (P.R / P.h) • Stage.steinGrad φ (1 / 2) (P.R • w)

/-- The screen `𝒢` of a read at `w` with the held vector `s`, from the direction `W` and the two observations. -/
def psScreenObs (P : PSParams) (fref : ℝ) (s w W : E) (Yp Ym : ℝ) : Prop :=
  ‖W‖ ^ 2 ≤ P.d + 2 * √(P.d * P.t) + 2 * P.t ∧ |⟪W, ‖s‖⁻¹ • s⟫| ≤ √(2 * P.t) ∧ |⟪W, ‖w‖⁻¹ • w⟫| ≤ √(2 * P.t) ∧
    |Yp - Ym| ≤ P.B1 ∧ |(Yp + Ym) / 2 - fref| ≤ P.B2

/-- The screened read `(M̃, m̃)` from the direction `W` and the two observations: the raw estimates
`((½(Y₊ + Y₋) - f_ref)/h, (R/h)(Y₊ - Y₋) W)` on the screen, `(B, 0)` off it. This is what the machine computes. -/
noncomputable def psReadObs (P : PSParams) (fref : ℝ) (s w W : E) (Yp Ym : ℝ) : ℝ × E := by
  classical
  exact if psScreenObs P fref s w W Yp Ym then (((Yp + Ym) / 2 - fref) / P.h, (P.R / P.h * (Yp - Ym)) • W)
    else (P.B, 0)

/-- The screened read at `w` from the step's input `ξ = (W, ζ₊, ζ₋)` against the oracle `φ`: the observations are
`Y± = φ(R w ± W/2) + ζ±`. -/
noncomputable def psRead (P : PSParams) (φ : E → ℝ) (fref : ℝ) (s w : E) (ξ : E × ℝ × ℝ) : ℝ × E :=
  psReadObs P fref s w ξ.1 (φ (P.R • w + (1 / 2 : ℝ) • ξ.1) + ξ.2.1) (φ (P.R • w - (1 / 2 : ℝ) • ξ.1) + ξ.2.2)

/-- The law of a step's input: a standard Gaussian direction and the two rounds' noises. -/
noncomputable def psStepLaw (ν ν' : ProbabilityMeasure ℝ) : Measure (E × ℝ × ℝ) :=
  (stdGaussian E).prod ((ν : Measure ℝ).prod (ν' : Measure ℝ))

end Defs

/-- Lemma "One read", as Lemma "Moments of the estimate" uses it: biases, second moments and almost sure bounds of the screened read at a
point of the cut, for two `1`-subgaussian noise laws. -/
def PSReadSpec : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F) (w : E)
    (ν ν' : ProbabilityMeasure ℝ),
    P.Valid → Module.finrank ℝ E = P.d → PSHyp P φ b fs i → w ∈ psCut P i.1 i.2.1 → ν ∈ subG1Laws →
    ν' ∈ subG1Laws →
    (|∫ ξ, (psRead P φ i.2.2.1 i.2.2.2.2 w ξ).1 ∂psStepLaw ν ν' - psM P φ i.2.2.1 w| ≤ P.βM) ∧
    (∫ ξ, ((psRead P φ i.2.2.1 i.2.2.2.2 w ξ).1 - P.B) ^ 2 ∂psStepLaw ν ν' ≤ (P.HM + 1 / P.h) ^ 2) ∧
    (∀ u : E, |∫ ξ, ⟪(psRead P φ i.2.2.1 i.2.2.2.2 w ξ).2, u⟫ ∂psStepLaw ν ν' - ⟪psGM P φ w, u⟫| ≤
      √15 * P.R * ‖u‖ * √P.δtr / P.h) ∧
    (∫ ξ, ‖(psRead P φ i.2.2.1 i.2.2.2.2 w ξ).2‖ ^ 2 ∂psStepLaw ν ν' ≤ 15 * P.d * P.R ^ 2 / P.h ^ 2) ∧
    (∀ u : E, ∫ ξ, ⟪(psRead P φ i.2.2.1 i.2.2.2.2 w ξ).2, u⟫ ^ 2 ∂psStepLaw ν ν' ≤
      15 * P.R ^ 2 * ‖u‖ ^ 2 / P.h ^ 2) ∧
    (∀ ξ, |(psRead P φ i.2.2.1 i.2.2.2.2 w ξ).1 - P.B| ≤ P.H1) ∧
    (∀ ξ, ‖(psRead P φ i.2.2.1 i.2.2.2.2 w ξ).2‖ ≤ P.R / P.h * P.B1 * (√(P.d : ℝ) + √(2 * P.t))) ∧
    (∀ ξ, |⟪(psRead P φ i.2.2.1 i.2.2.2.2 w ξ).2, ‖i.2.2.2.2‖⁻¹ • i.2.2.2.2⟫| ≤ P.R / P.h * P.B1 * √(2 * P.t)) ∧
    (∀ ξ, |⟪(psRead P φ i.2.2.1 i.2.2.2.2 w ξ).2, w⟫| ≤ P.R / P.h * P.B1 * √(2 * P.t) * ‖w‖)

/-- The read from the observations is measurable in the reference value, the held vector, the point, the direction
and the two observations. -/
def PSReadMeasSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (P : PSParams),
    Measurable fun p : (ℝ × E × E) × (E × ℝ × ℝ) => psReadObs P p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2

end BcoDim.Persp
