/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

@[expose] public section

/-!
# Learners: machines, runs and their semantics

The learner type of the proof. A `Machine X ι α` plays points of `X`, observes one real after each play, and halts
with an output in `α`; it starts from an input in `ι`. Its internal randomness is a seed `ω ∈ Ω` of law `μ`, drawn
before the first play; given the seed it is a deterministic state machine. Every component is measurable, so a
machine is jointly measurable in its input (the supplied centre), its seed and its observations, as the frozen
statement asks of a learner. Every run halts within `bound` steps, whatever the observations.

Semantics against an oracle `ℓ : X → ℝ` with i.i.d. `N(0, 1)` noise `z`: a play at `x` in round `t` returns
`ℓ x + z t`; a halted state plays no more. A bill `b : X → ℝ≥0∞` prices the plays: `cost` is the bill of a run,
the expected bill over the seed and the noise, and the law of the output. The physical game uses
`ℓ = physOracle f` and `b = physBill f` (Game.lean); the `ℝ^D` model uses `ℓ = ext f` or any convex
Lipschitz loss on `ℝ^D`.

The canonical probability space of a run is `Ω × (ℕ → ℝ)` with `μ ⊗ noise`; `traj` is the state
process on it. The calculus of composed machines (sequential composition with stopping times, independent copies,
simulation) is in `Bind.lean` and the files after it.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

/-- The state reached from `s` after the observations `y 0, ..., y (t - 1)`, frozen once it lies in `halt`. -/
noncomputable def feed {S : Type} (step : S → ℝ → S) (halt : Set S) (s : S) (y : ℕ → ℝ) : ℕ → S
  | 0 => s
  | t + 1 => by
    classical
    exact if feed step halt s y t ∈ halt then feed step halt s y t else step (feed step halt s y t) (y t)

/-- A learner: a state machine with a seed, measurable in all its arguments, that halts within `bound` steps on
every sequence of observations. -/
structure Machine (X ι α : Type) [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α] : Type 1 where
  /-- The states. -/
  S : Type
  [instS : MeasurableSpace S]
  /-- The seeds. -/
  Ω : Type
  [instΩ : MeasurableSpace Ω]
  /-- The law of the seed. -/
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  /-- The state at the start, from the input and the seed. -/
  init : ι → Ω → S
  /-- The point played in a state. -/
  act : S → X
  /-- The next state after an observation. -/
  step : S → ℝ → S
  /-- The halted states. -/
  halt : Set S
  /-- The output of a halted state. -/
  out : S → α
  /-- A bound on the number of plays of every run. -/
  bound : ℕ
  measurable_init : Measurable fun p : ι × Ω => init p.1 p.2
  measurable_act : Measurable act
  measurable_step : Measurable fun p : S × ℝ => step p.1 p.2
  measurableSet_halt : MeasurableSet halt
  measurable_out : Measurable out
  halts : ∀ i ω (y : ℕ → ℝ), feed step halt (init i ω) y bound ∈ halt

attribute [instance] Machine.instS Machine.instΩ Machine.prob

namespace Machine

variable {X ι α : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α] (M : Machine X ι α)

/-- The trajectory from the state `s` against the oracle `ℓ` and the noise `z`: in round `t` the state plays
`act`, observes `ℓ (act) + z t` and steps, unless it is halted. -/
noncomputable def traj (ℓ : X → ℝ) (s : M.S) (z : ℕ → ℝ) : ℕ → M.S
  | 0 => s
  | t + 1 => by
    classical
    exact if traj ℓ s z t ∈ M.halt then traj ℓ s z t
      else M.step (traj ℓ s z t) (ℓ (M.act (traj ℓ s z t)) + z t)

/-- The observation of round `t` (meaningful while the state is not halted). -/
noncomputable def obs (ℓ : X → ℝ) (s : M.S) (z : ℕ → ℝ) (t : ℕ) : ℝ :=
  ℓ (M.act (M.traj ℓ s z t)) + z t

/-- The bill of a run: the bill of the play of every round before the halt. -/
noncomputable def cost (ℓ : X → ℝ) (b : X → ENNReal) (s : M.S) (z : ℕ → ℝ) : ENNReal :=
  ∑ t ∈ Finset.range M.bound, M.haltᶜ.indicator (fun s' => b (M.act s')) (M.traj ℓ s z t)

/-- The halted state of a run. -/
noncomputable def final (ℓ : X → ℝ) (s : M.S) (z : ℕ → ℝ) : M.S := M.traj ℓ s z M.bound

end Machine

end BcoDim.Lib.Bandit
