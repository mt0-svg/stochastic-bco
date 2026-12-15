/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.PRun.Spec.Affine
public import BcoDim.PRun.Affine
public import BcoDim.Lib.Bandit.Field.PotC

/-!
# Proofs of the affine bounds on a sequence of runs, against a random oracle

The field form of BcoDim/PRun/Affine.lean. The drift bound `SeqDriftSpecF` and the expected bill bound `SeqBillSpecF`
follow from `Machine.seqM_pot_leF` (BcoDim/Lib/Bandit/Field/PotC.lean) with the potentials `ρ^(m - j) (Φ j + (m - j) c)` and
`(m - j) (β + γ ρ^(m - j) (Φ j + (m - j) c))`, the runs all facing the one oracle `O`.

The noise-free lemmas of the original (`affine_dirac_le`, `affine_lintegral_const_add_le`, `affine_drift_pot`,
`affine_bill_pot`, `affine_drift_step`, `affine_bill_step`) are used by name from BcoDim/PRun/Affine.lean.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open BcoDim.Lib.Bandit

namespace BcoDim.PRun

/-- A run with the zero bill has zero expected bill, against the oracle `O`. -/
lemma affine_ecost_zeroF {X Y : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace Y] (O : ROracle X)
    (R : Machine X Y Y) (y : Y) : R.ecostF O (fun _ => (0 : ℝ≥0∞)) y = 0 := by
  simp [Machine.ecostF, Machine.costF_zero_bill]

/-- One run of the drift potential, from the run's own drift bound, against the oracle `O`. -/
lemma affine_drift_runF {X Y : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace Y] (O : ROracle X)
    (R : Machine X Y Y) (Φ : ℕ → Y → ℝ≥0∞) {ρ c : ℝ≥0∞} (m : ℕ) (hρ : 1 ≤ ρ) (hρt : ρ ≠ ⊤) (j : ℕ)
    (hj : j < m) (y : Y)
    (hd : ∫⁻ y', Φ (j + 1) y' ∂(R.olawF O y) ≤ ρ * Φ j y + c) :
    R.ecostF O (fun _ => (0 : ℝ≥0∞)) y + ∫⁻ y', affine_drift_pot ρ c m Φ (j + 1) y' ∂(R.olawF O y) ≤
      affine_drift_pot ρ c m Φ j y := by
  obtain ⟨k, rfl⟩ : ∃ k, m = j + 1 + k := ⟨m - (j + 1), by omega⟩
  have e1 : j + 1 + k - (j + 1) = k := by omega
  have e2 : j + 1 + k - j = k + 1 := by omega
  rw [affine_ecost_zeroF, zero_add]
  simp only [affine_drift_pot, e1, e2]
  exact affine_drift_step (R.olawF O y) k hρ hρt (Φ (j + 1)) hd

/-- One run of the bill potential, from the run's bill bound and its drift bound, against the oracle `O`. -/
lemma affine_bill_runF {X Y : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace Y] (O : ROracle X)
    (b : X → ℝ≥0∞) (R : Machine X Y Y) (Φ : ℕ → Y → ℝ≥0∞) {ρ c β γ : ℝ≥0∞} (m : ℕ) (hρ : 1 ≤ ρ)
    (hρt : ρ ≠ ⊤) (hγ : γ ≠ ⊤) (j : ℕ) (hj : j < m) (y : Y)
    (hd : ∫⁻ y', Φ (j + 1) y' ∂(R.olawF O y) ≤ ρ * Φ j y + c)
    (he : R.ecostF O b y ≤ β + γ * Φ j y) :
    R.ecostF O b y + ∫⁻ y', affine_bill_pot ρ c β γ m Φ (j + 1) y' ∂(R.olawF O y) ≤
      affine_bill_pot ρ c β γ m Φ j y := by
  obtain ⟨k, rfl⟩ : ∃ k, m = j + 1 + k := ⟨m - (j + 1), by omega⟩
  have e1 : j + 1 + k - (j + 1) = k := by omega
  have e2 : j + 1 + k - j = k + 1 := by omega
  simp only [affine_bill_pot, affine_drift_pot, e1, e2]
  exact affine_bill_step (R.olawF O y) k hρ hρt hγ (Φ (j + 1)) hd he

/-- Theorem "The count" (a) on a sequence of runs against a random oracle: the mean potential at the end is at most
`ρ^m (Φ 0 + m c)`. -/
theorem seqDriftF : SeqDriftSpecF := by
  intro X Y _ _ _ O R Φ ρ c m hρ hρt hct hdrift y0
  have hb : Measurable (fun _ : X => (0 : ℝ≥0∞)) := measurable_const
  have key := Machine.seqM_pot_leF (O := O) hb (fun _ => R) (Ψ := affine_drift_pot ρ c m Φ) 0 y0 m
    (fun j _ h2 y => affine_drift_runF O R Φ m hρ hρt j (by omega) y (hdrift j (by omega) y))
  have h0 : Machine.seqM (fun _ => R) 0 = Machine.pure id measurable_id := rfl
  simp only [zero_add, h0, Machine.ecostF_pure, Machine.olawF_pure, id_eq] at key
  have hΨm : ∀ y, affine_drift_pot ρ c m Φ m y = Φ m y := fun y => by simp [affine_drift_pot]
  have hmono : ∫⁻ y, Φ m y ∂((Machine.seqM (fun _ => R) m).olawF O y0) ≤
      ∫⁻ y, affine_drift_pot ρ c m Φ m y ∂((Machine.seqM (fun _ => R) m).olawF O y0) :=
    lintegral_mono fun y => (hΨm y).ge
  refine hmono.trans (le_add_self.trans (key.trans ((affine_dirac_le _ y0).trans (le_of_eq ?_))))
  simp [affine_drift_pot]

/-- Theorem "The count" (c) on a sequence of runs against a random oracle: the expected bill is at most
`m (β + γ ρ^m (Φ 0 + m c))`. -/
theorem seqBillF : SeqBillSpecF := by
  intro X Y _ _ _ O b R Φ ρ c β γ m hb hρ hρt hct hβ hγ hdrift hbill y0
  have key := Machine.seqM_pot_leF (O := O) hb (fun _ => R) (Ψ := affine_bill_pot ρ c β γ m Φ) 0 y0 m
    (fun j _ h2 y => affine_bill_runF O b R Φ m hρ hρt hγ j (by omega) y (hdrift j (by omega) y)
      (hbill j (by omega) y))
  have h0 : Machine.seqM (fun _ => R) 0 = Machine.pure id measurable_id := rfl
  simp only [zero_add, h0, Machine.ecostF_pure, Machine.olawF_pure, id_eq] at key
  have hA : (Machine.seqM (fun _ => R) m).ecostF O b y0 ≤
      ∫⁻ y, affine_bill_pot ρ c β γ m Φ 0 y ∂(Measure.dirac y0) :=
    le_self_add.trans key
  refine hA.trans ((affine_dirac_le _ y0).trans (le_of_eq ?_))
  simp [affine_bill_pot, affine_drift_pot]

end BcoDim.PRun
