/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.TheoremField

@[expose] public section

/-!
# Interface: Lemma "Regret and bill"

The realised regret of the field game (`regretL`, BcoDim/TheoremField.lean) and the bill of the plays differ, in
expectation, by the gap `n f⋆ - 𝔼 min_{x ∈ B^D} Σ_{t < n} l_t(x)` (Lemma "Regret and
bill" of the paper), with `f` the mean loss and `f⋆` its minimum over the ball. The gap does not depend on the learner.

* `meanL P L x = ∫ L θ x dP`, the mean loss; `gapL D n P L` the gap at horizon `n`.
* `GapSpec`: for `D ≥ 1`, `n ≥ 1` and every random loss, `0 ≤ gapL ≤ 4 (D n log(2Dn))^{1/2}`. The Lean bounds the
  gap through a net of the ball of mesh `n^{-1/2}`, Hoeffding's lemma at each point of the net and the maximum of
  finitely many subgaussian sums, in place of the paper's gradient descent with full information (whose subgradients
  would have to be chosen measurably); the bound is weaker than `√n` and suffices for `TheoremField12`.

Junk values: `fmin` is the minimum over the compact ball of a function continuous on it; the integral is that of a
bounded measurable function (`0 ≤ fmin ≤ n` when the losses take values in `[0, 1]`); `log (2 D n) ≥ log 2 > 0`.
-/

namespace BcoDim.Field

open MeasureTheory ProbabilityTheory Real

/-- The mean loss of a random loss. -/
noncomputable def meanL {D : ℕ} {Θ : Type} [MeasurableSpace Θ] (P : ProbabilityMeasure Θ)
    (L : Θ → (Fin D → ℝ) → ℝ) (x : Fin D → ℝ) : ℝ :=
  ∫ θ, L θ x ∂(P : Measure Θ)

/-- The gap between the realised regret and the bill: `n f⋆ - 𝔼 min_{x ∈ B^D} Σ_{t < n} l_t(x)`. -/
noncomputable def gapL (D n : ℕ) {Θ : Type} [MeasurableSpace Θ] (P : ProbabilityMeasure Θ)
    (L : Θ → (Fin D → ℝ) → ℝ) : ℝ :=
  n * fmin D (meanL P L) -
    ∫ θ : Fin n → Θ, fmin D (fun x => ∑ t : Fin n, L (θ t) x) ∂(Measure.pi fun _ : Fin n => (P : Measure Θ))

/-- Lemma "Regret and bill": the gap lies in `[0, 4 (D n log(2Dn))^{1/2}]`. -/
def GapSpec : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 1 ≤ n → ∀ (Θ : Type) (_ : MeasurableSpace Θ) (P : ProbabilityMeasure Θ)
    (L : Θ → (Fin D → ℝ) → ℝ), FieldLoss D L →
      0 ≤ gapL D n P L ∧ gapL D n P L ≤ 4 * √((D : ℝ) * n * log (2 * D * n))

end BcoDim.Field
