/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Chain

@[expose] public section

/-!
# The calculus of composed machines: sequence, deterministic steps, iteration

`andThen M₁ M₂` (Chain.lean) runs `M₂` from the output of `M₁`; its expected bill and the law of its output.
A deterministic first or last step (`pure`) has the same identities for its bill and output law. `iter R m` runs `R`
`m` times in sequence, each run from the output of the previous one: its bill under a set that every run keeps
almost surely and the recursion of its output law.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

namespace Machine

variable {X : Type} [MeasurableSpace X]

section Iter

variable {Y : Type} [MeasurableSpace Y] [Inhabited X] {ℓ : X → ℝ} {b : X → ENNReal}

/-- `m` runs of `R` in sequence, each from the output of the previous one. -/
noncomputable def iter (R : Machine X Y Y) : ℕ → Machine X Y Y
  | 0 => pure id measurable_id
  | m + 1 => andThen R (iter R m)

variable (R : Machine X Y Y)

end Iter

end Machine

end BcoDim.Lib.Bandit
