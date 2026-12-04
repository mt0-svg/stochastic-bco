/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
-- Comparator challenge of config.json: the theorem and the witness that its hypotheses can be met, proved by `sorry`,
-- over copies of the two statement files (BcoDim/Challenge/, written by code/formal-proof/challenge.sh). Nothing
-- imports this module; the warnings `declaration uses sorry` are expected.
module

public import BcoDim.Challenge.Theorem

@[expose] public section

namespace BcoDim

/-- Theorem 1.1 of the paper: the theorem that the solution module `BcoDim.Solution` proves. -/
theorem theoremOct18 : TheoremOct18 := by
  sorry

/-- The hypotheses of `TheoremOct18` can be met together at every `D ≥ 1` and `n ≥ 2`: the solution proves it in
`BcoDim/Sanity.lean`. -/
theorem Sanity.hyps_satisfiable : ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 2 ≤ n →
    (Flip D).Nonempty ∧ ∃ ν : ℕ → MeasureTheory.ProbabilityMeasure ℝ, ∀ t, SubG1 (ν t) := by
  sorry

end BcoDim
