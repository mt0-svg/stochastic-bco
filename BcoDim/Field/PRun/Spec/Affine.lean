/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Field.Run
public import BcoDim.Lib.Bandit.N3.PotC

/-!
# Interface: a potential with linear growth through a sequence of runs of one machine, against a random oracle

The field form of BcoDim/PRun/Spec/Affine.lean. `m` runs of one machine `R : Machine X Y Y` (`Machine.seqM (fun _ => R) m`)
and potentials `Φ j` on its states, valued in `[0, ∞]`, whose mean after run `j` grows at most linearly:
`𝔼 Φ (j + 1) ≤ ρ Φ j + c` from every state, against the one random oracle `O` (BcoDim/Lib/Bandit/Field/Run.lean), with
`1 ≤ ρ < ∞`, `c < ∞`. The loss is carried by the oracle, so no loss function appears, and no class of noises: the bound
is asked for `O` alone, as the law of the parameters is the same at every round (`Machine.valF_succ`).

* `SeqDriftSpecF` (Theorem "The count" (a)): the mean of `Φ m` after the `m` runs is at most `ρ^m (Φ 0 + m c)` at the start.
* `SeqBillSpecF` (Theorem "The count" (c)): if moreover the bill of run `j` is at most `β + γ Φ j` from every state, the expected
  bill of the `m` runs is at most `m (β + γ ρ^m (Φ 0 + m c))` at the start.

The potentials need not be measurable.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open BcoDim.Lib.Bandit

namespace BcoDim.PRun

/-- Theorem "The count" (a) on a sequence of runs against a random oracle: the mean potential at the end is at most
`ρ^m (Φ 0 + m c)`. -/
def SeqDriftSpecF : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace Y] (O : ROracle X) (R : Machine X Y Y)
    (Φ : ℕ → Y → ℝ≥0∞) (ρ c : ℝ≥0∞) (m : ℕ), 1 ≤ ρ → ρ ≠ ⊤ → c ≠ ⊤ →
    (∀ j < m, ∀ y, ∫⁻ y', Φ (j + 1) y' ∂(R.olawF O y) ≤ ρ * Φ j y + c) →
    ∀ y0 : Y, ∫⁻ y, Φ m y ∂((Machine.seqM (fun _ => R) m).olawF O y0) ≤ ρ ^ m * (Φ 0 y0 + m * c)

/-- Theorem "The count" (c) on a sequence of runs against a random oracle: the expected bill is at most
`m (β + γ ρ^m (Φ 0 + m c))`. -/
def SeqBillSpecF : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace Y] (O : ROracle X) (b : X → ℝ≥0∞)
    (R : Machine X Y Y) (Φ : ℕ → Y → ℝ≥0∞) (ρ c β γ : ℝ≥0∞) (m : ℕ), Measurable b → 1 ≤ ρ →
    ρ ≠ ⊤ → c ≠ ⊤ → β ≠ ⊤ → γ ≠ ⊤ →
    (∀ j < m, ∀ y, ∫⁻ y', Φ (j + 1) y' ∂(R.olawF O y) ≤ ρ * Φ j y + c) →
    (∀ j < m, ∀ y, R.ecostF O b y ≤ β + γ * Φ j y) →
    ∀ y0 : Y, (Machine.seqM (fun _ => R) m).ecostF O b y0 ≤ m * (β + γ * (ρ ^ m * (Φ 0 y0 + m * c)))

end BcoDim.PRun
