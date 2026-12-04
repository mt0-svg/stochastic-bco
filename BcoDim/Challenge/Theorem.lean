/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Challenge.Statement

@[expose] public section

/-!
# The regret bound at a general exponent, and the theorem the tree proves

Frozen after its statement referee (2026-12-03). The game, the class of losses `Flip`, the noise class `SubG1`, the
learners `IsLearner`, the regret and the expected regret `expRegN` are those of `BcoDim.Statement` (the statement file
of stochastic-bco v1.0.1), unchanged; only the exponent of the dimension is a parameter.

* `RegretBound b`: there are constants `C` and `s` such that for every dimension `D ≥ 1` and horizon `n ≥ 2` some
  learner has, for every `f ∈ Flip D` and every sequence `ν` of laws in `SubG1`, an integrable regret of expectation
  at most `C D^b √n log^s(2Dn)`. So the dimension exponent of the game is at most `b`.
* `TheoremOct18 = RegretBound (13 / 9)`, with `13/9 = 3/2 - 1/18`. A raise of the exponent changes this literal.

`TheoremOct30` of `BcoDim.Statement` is `RegretBound (22 / 15)` by `rfl`.

Junk values: those of `BcoDim.Statement`. The integrability of the regret is part of the conclusion, so the Bochner
integral in `expRegN` cannot be `0` by default; `(D : ℝ) ^ b` is a real power of a base `D ≥ 1`, positive for every
real `b`.
-/

namespace BcoDim

open MeasureTheory ProbabilityTheory Real

/-- The regret bound at exponent `b`: some learner has expected regret at most `C D^b √n log^s(2Dn)` against every
loss of `Flip D` and every sequence of noise laws in `SubG1`, for all `D ≥ 1` and `n ≥ 2`. -/
def RegretBound (b : ℝ) : Prop :=
  ∃ (C : ℝ) (s : ℕ), ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 2 ≤ n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (pol : (t : ℕ) → Ω → (Fin t → ℝ) → (Fin D → ℝ)), IsLearner pol ∧
      ∀ f ∈ Flip D, ∀ ν : ℕ → ProbabilityMeasure ℝ, (∀ t, SubG1 (ν t)) →
        Integrable (fun p : Ω × (Fin n → ℝ) => regret f (fun t => pol t p.1) (padNoise p.2) n)
          (μ.prod (Measure.pi fun t : Fin n => (ν t : Measure ℝ))) ∧
        expRegN μ pol f n ν ≤ C * (D : ℝ) ^ b * √(n : ℝ) * log (2 * (D : ℝ) * n) ^ s

/-- Theorem 1.1 of the paper: the regret bound at exponent `13/9 = 3/2 - 1/18`. -/
def TheoremOct18 : Prop := RegretBound (13 / 9)

end BcoDim
