/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Play

@[expose] public section

/-!
# A descent through octaves: the chain of stages and the bill of its first plays

`chain m S` runs the stages `S 0, ..., S (m - 1)`, each from the output of the previous one, then plays the last
output for ever (`andThen`, `pure`). The accounting of Proposition 2.6 of the paper:
with every bill at most `2`, if from every valid entry `c ∈ V j` the stage `S j`
has expected bill at most `B j` and leaves `V (j + 1)` with probability at most `η`, and the last valid entries cost at
most `E` over the horizon `T`, then from a valid start the first `T` plays cost at most
`Σ_{j < m} B j + m (2 T η) + E` in expectation: an invalid entry costs at most `2` per play.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

namespace Machine

variable {X : Type} [MeasurableSpace X]

/-- Run `M₁` from `i`, then `M₂` from the output of `M₁`. -/
@[reducible] noncomputable def andThen {ι β α : Type} [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace α]
    (M₁ : Machine X ι β) (M₂ : Machine X β α) : Machine X ι α :=
  bind M₁ (M₂.comap Prod.snd measurable_snd)

variable [Inhabited X]

/-- The stages `S 0, ..., S (m - 1)` in sequence, then the last output played for ever. -/
noncomputable def chain : ℕ → (ℕ → Machine X X X) → Machine X X X
  | 0, _ => pure id measurable_id
  | m + 1, S => andThen (S 0) (chain m fun j => S (j + 1))

end Machine

end BcoDim.Lib.Bandit
