/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Median.SpecVote

/-!
# The vote's rule is measurable: statement

`voteRule R` is a function of the family `ξ : Fin m → E` that takes finitely many values among `0, ξ 0, ...,
ξ (m - 1)`, on the pieces cut by the finitely many conditions `‖ξ j - ξ i‖ ≤ R`. Each piece is measurable when the
norm of a difference is, which holds on a second countable normed group with its Borel σ-algebra. A procedure that
outputs the vote is then a measurable map of its randomness.

Junk values: none; the rule is defined everywhere (`0` when no point has a majority).
-/

@[expose] public section

open MeasureTheory

namespace BcoDim.Lib

/-- The vote's rule is a measurable function of the family. -/
def MeasurableVoteRuleSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (m : ℕ)
    (R : ℝ), Measurable (voteRule (E := E) (m := m) R)

end BcoDim.Lib
