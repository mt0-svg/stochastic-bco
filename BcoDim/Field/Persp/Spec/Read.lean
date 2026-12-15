/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Read
public import BcoDim.Field.Persp.Spec.Solve

/-!
# Interface: the screened read of the perspective solve against a random oracle (Lemma "Reads of random losses")

The field form of BcoDim/Persp/Spec/Read.lean (Lemma "Reads of random losses" (d) of the paper). The step's input is
`ξ = (W, θ₊, θ₋)`: a standard Gaussian direction and the parameters of the step's two rounds. The plays `R w ± W/2`
return `Y± = O.ev θ± (R w ± W/2)`, and the read is the N3 read `psReadObs` of these observations (`psReadF`). The
input has the law `N(0, I) ⊗ O.P ⊗ O.P` (`psStepLawF`).

* `PSReadSpecF`: the nine conclusions of `PSReadSpec`, with the same constants, at a point of the cut, against every
  oracle of `PSOracleF` at the input.

The proof (Lemma "Reads of random losses") integrates the parameters first at a fixed direction: the centred observations
`ξ± = O.ev θ± (R w ± W/2) - φ(R w ± W/2)` are centred, uncorrelated, of second moment at most `1/4` given `W`, and
`|ξ±| ≤ 1`, so the screen's noise conditions hold on every path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

section Defs

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The screened read at `w` from the step's input `ξ = (W, θ₊, θ₋)` against the oracle `O`: the observations are
`Y± = O.ev θ± (R w ± W/2)`. -/
noncomputable def psReadF (P : PSParams) (O : ROracle E) (fref : ℝ) (s w : E) (ξ : E × O.Θ × O.Θ) : ℝ × E :=
  psReadObs P fref s w ξ.1 (O.ev ξ.2.1 (P.R • w + (1 / 2 : ℝ) • ξ.1)) (O.ev ξ.2.2 (P.R • w - (1 / 2 : ℝ) • ξ.1))

/-- The law of a step's input: a standard Gaussian direction and the parameters of the two rounds. -/
noncomputable def psStepLawF (O : ROracle E) : Measure (E × O.Θ × O.Θ) :=
  (stdGaussian E).prod (O.P.prod O.P)

instance psStepLawF.isProb (O : ROracle E) : IsProbabilityMeasure (psStepLawF O) := by
  unfold psStepLawF; infer_instance

end Defs

/-- **Lemma "Reads of random losses"**: biases, second moments and almost sure bounds of the screened read at a point of the cut,
against every oracle of `PSOracleF` at the input, with the constants of `PSReadSpec`. -/
def PSReadSpecF : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams) (O : ROracle E) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F) (w : E),
    P.Valid → Module.finrank ℝ E = P.d → PSHyp P φ b fs i → PSOracleF O φ i → w ∈ psCut P i.1 i.2.1 →
    (|∫ ξ, (psReadF P O i.2.2.1 i.2.2.2.2 w ξ).1 ∂psStepLawF O - psM P φ i.2.2.1 w| ≤ P.βM) ∧
    (∫ ξ, ((psReadF P O i.2.2.1 i.2.2.2.2 w ξ).1 - P.B) ^ 2 ∂psStepLawF O ≤ (P.HM + 1 / P.h) ^ 2) ∧
    (∀ u : E, |∫ ξ, ⟪(psReadF P O i.2.2.1 i.2.2.2.2 w ξ).2, u⟫ ∂psStepLawF O - ⟪psGM P φ w, u⟫| ≤
      √15 * P.R * ‖u‖ * √P.δtr / P.h) ∧
    (∫ ξ, ‖(psReadF P O i.2.2.1 i.2.2.2.2 w ξ).2‖ ^ 2 ∂psStepLawF O ≤ 15 * P.d * P.R ^ 2 / P.h ^ 2) ∧
    (∀ u : E, ∫ ξ, ⟪(psReadF P O i.2.2.1 i.2.2.2.2 w ξ).2, u⟫ ^ 2 ∂psStepLawF O ≤
      15 * P.R ^ 2 * ‖u‖ ^ 2 / P.h ^ 2) ∧
    (∀ ξ, |(psReadF P O i.2.2.1 i.2.2.2.2 w ξ).1 - P.B| ≤ P.H1) ∧
    (∀ ξ, ‖(psReadF P O i.2.2.1 i.2.2.2.2 w ξ).2‖ ≤ P.R / P.h * P.B1 * (√(P.d : ℝ) + √(2 * P.t))) ∧
    (∀ ξ, |⟪(psReadF P O i.2.2.1 i.2.2.2.2 w ξ).2, ‖i.2.2.2.2‖⁻¹ • i.2.2.2.2⟫| ≤ P.R / P.h * P.B1 * √(2 * P.t)) ∧
    (∀ ξ, |⟪(psReadF P O i.2.2.1 i.2.2.2.2 w ξ).2, w⟫| ≤ P.R / P.h * P.B1 * √(2 * P.t) * ‖w‖)

end BcoDim.Persp
