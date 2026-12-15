/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.PotC

/-!
# Interface: a potential with linear growth through a sequence of runs of one machine

`m` runs of one machine `R : Machine X Y Y` (`Machine.seqM (fun _ => R) m`) and potentials `Φ j` on its states, valued
in `[0, ∞]` (`⊤` marks the states the run does not reach), whose mean after run `j` grows at most linearly:
`𝔼 Φ (j + 1) ≤ ρ Φ j + c` from every state, under every noise of the class N3, with `1 ≤ ρ < ∞`, `c < ∞`.

* `SeqDriftSpec` (Theorem "The count" (a)): the mean of `Φ m` after the `m` runs is at most `ρ^m (Φ 0 + m c)` at the start
  (the potential `ρ^{m - j} (Φ j + (m - j) c)` decreases in mean run by run).
* `SeqBillSpec` (Theorem "The count" (c)): if moreover the bill of run `j` is at most `β + γ Φ j` from every state, the expected
  bill of the `m` runs is at most `m (β + γ ρ^m (Φ 0 + m c))` at the start (the potential
  `(m - j) (β + γ ρ^{m - j} (Φ j + (m - j) c))`).

The potentials need not be measurable.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open BcoDim.Lib.Bandit

namespace BcoDim.PRun

/-- Theorem "The count" (a) on a sequence of runs: the mean potential at the end is at most `ρ^m (Φ 0 + m c)`. -/
def SeqDriftSpec : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace Y] (ℓ : X → ℝ) (R : Machine X Y Y)
    (Φ : ℕ → Y → ℝ≥0∞) (ρ c : ℝ≥0∞) (m : ℕ), Measurable ℓ → 1 ≤ ρ → ρ ≠ ⊤ → c ≠ ⊤ →
    (∀ j < m, ∀ N' ∈ noiseN3, ∀ y, ∫⁻ y', Φ (j + 1) y' ∂(R.olawN N' ℓ y) ≤ ρ * Φ j y + c) →
    ∀ N ∈ noiseN3, ∀ y0 : Y,
      ∫⁻ y, Φ m y ∂((Machine.seqM (fun _ => R) m).olawN N ℓ y0) ≤ ρ ^ m * (Φ 0 y0 + m * c)

/-- Theorem "The count" (c) on a sequence of runs: the expected bill is at most `m (β + γ ρ^m (Φ 0 + m c))`. -/
def SeqBillSpec : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace Y] (ℓ : X → ℝ) (b : X → ℝ≥0∞)
    (R : Machine X Y Y) (Φ : ℕ → Y → ℝ≥0∞) (ρ c β γ : ℝ≥0∞) (m : ℕ), Measurable ℓ → Measurable b → 1 ≤ ρ →
    ρ ≠ ⊤ → c ≠ ⊤ → β ≠ ⊤ → γ ≠ ⊤ →
    (∀ j < m, ∀ N' ∈ noiseN3, ∀ y, ∫⁻ y', Φ (j + 1) y' ∂(R.olawN N' ℓ y) ≤ ρ * Φ j y + c) →
    (∀ j < m, ∀ N' ∈ noiseN3, ∀ y, R.ecostN N' ℓ b y ≤ β + γ * Φ j y) →
    ∀ N ∈ noiseN3, ∀ y0 : Y,
      (Machine.seqM (fun _ => R) m).ecostN N ℓ b y0 ≤ m * (β + γ * (ρ ^ m * (Φ 0 y0 + m * c)))

end BcoDim.PRun
