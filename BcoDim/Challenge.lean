/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
-- Comparator challenge of config.json: the two theorems and the witnesses that their hypotheses can be met, proved
-- by `sorry`, over copies of the four statement files (BcoDim/Challenge/, written by code/formal-proof/challenge.sh).
-- Nothing imports this module; the warnings `declaration uses sorry` are expected.
module

public import BcoDim.Challenge.TheoremOct12
public import BcoDim.Challenge.TheoremField

@[expose] public section

namespace BcoDim

/-- Theorem 1.1 of the paper: the theorem that the solution module `BcoDim.Solution` proves. -/
theorem theoremOct12 : TheoremOct12 := by
  sorry

/-- The hypotheses of `TheoremOct12` can be met together at every `D ≥ 1` and `n ≥ 2`: the solution proves it in
`BcoDim/Sanity.lean`. -/
theorem Sanity.hyps_satisfiable : ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 2 ≤ n →
    (Flip D).Nonempty ∧ ∃ ν : ℕ → MeasureTheory.ProbabilityMeasure ℝ, ∀ t, SubG1 (ν t) := by
  sorry

/-- Theorem 10.1 of the paper, for losses drawn at random: the theorem that the solution module proves. -/
theorem theoremField12 : TheoremField12 := by
  sorry

/-- The hypotheses of `TheoremField12` can be met at every `D ≥ 1` and `n ≥ 2` by a loss that is random indeed: the
solution proves it in `BcoDim/SanityField.lean`. -/
theorem SanityField.fieldHyps_satisfiable : ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 2 ≤ n →
    ∃ (Θ : Type) (_ : MeasurableSpace Θ) (P : MeasureTheory.ProbabilityMeasure Θ) (L : Θ → (Fin D → ℝ) → ℝ),
      FieldLoss D L ∧ ∃ x ∈ ball D, ∃ θ₁ θ₂ : Θ, L θ₁ x ≠ L θ₂ x ∧ 0 < P {θ₁} ∧ 0 < P {θ₂} := by
  sorry

end BcoDim
