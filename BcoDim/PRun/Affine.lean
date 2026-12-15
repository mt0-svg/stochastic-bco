/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.Spec.Affine

/-!
# Proofs of the affine bounds on a sequence of runs

The drift bound `SeqDriftSpec` and the expected bill bound `SeqBillSpec` follow from `Machine.seqM_pot_le`
(BcoDim/Lib/Bandit/N3/PotC.lean) with the potentials `ρ^(m - j) (Φ j + (m - j) c)` and `(m - j) (β + γ ρ^(m - j) (Φ j +
(m - j) c))`. The potentials need not be measurable: the mean of a constant plus a function is bounded through a
measurable minorant (`affine_lintegral_const_add_le`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open BcoDim.Lib.Bandit

namespace BcoDim.PRun

/-- The mean of any function under a Dirac mass is at most its value there (the function need not be measurable). -/
lemma affine_dirac_le {α : Type} [MeasurableSpace α] (f : α → ℝ≥0∞) (a : α) :
    ∫⁻ x, f x ∂(Measure.dirac a) ≤ f a := by
  obtain ⟨g, hg, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq (Measure.dirac a) f
  rw [hgeq, lintegral_dirac' a hg]
  exact hgle a

/-- The mean of a constant plus a function is at most the constant plus the mean, under a probability measure
(the function need not be measurable). -/
lemma affine_lintegral_const_add_le {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (d : ℝ≥0∞) (f : α → ℝ≥0∞) : ∫⁻ y, d + f y ∂μ ≤ d + ∫⁻ y, f y ∂μ := by
  obtain ⟨g, -, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq μ (fun y => d + f y)
  calc ∫⁻ y, d + f y ∂μ = ∫⁻ y, g y ∂μ := hgeq
    _ ≤ ∫⁻ y, (g y - d + d) ∂μ := lintegral_mono fun y => le_tsub_add
    _ = ∫⁻ y, (g y - d) ∂μ + d := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ y, f y ∂μ + d :=
        add_le_add (lintegral_mono fun y => tsub_le_iff_left.2 (hgle y)) le_rfl
    _ = d + ∫⁻ y, f y ∂μ := add_comm _ _

/-- The drift potential `ρ^(m - j) (Φ j y + (m - j) c)`. -/
noncomputable def affine_drift_pot {Y : Type} (ρ c : ℝ≥0∞) (m : ℕ) (Φ : ℕ → Y → ℝ≥0∞) (j : ℕ) (y : Y) :
    ℝ≥0∞ :=
  ρ ^ (m - j) * (Φ j y + ((m - j : ℕ) : ℝ≥0∞) * c)

/-- The bill potential `(m - j) (β + γ ρ^(m - j) (Φ j y + (m - j) c))`. -/
noncomputable def affine_bill_pot {Y : Type} (ρ c β γ : ℝ≥0∞) (m : ℕ) (Φ : ℕ → Y → ℝ≥0∞) (j : ℕ) (y : Y) :
    ℝ≥0∞ :=
  ((m - j : ℕ) : ℝ≥0∞) * (β + γ * affine_drift_pot ρ c m Φ j y)

/-- One run of linear growth: the mean of `ρ^k (f + k c)` is at most `ρ^(k+1) (p + (k+1) c)`, when the mean of `f`
is at most `ρ p + c`. -/
lemma affine_drift_step {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {ρ c p : ℝ≥0∞}
    (k : ℕ) (hρ : 1 ≤ ρ) (hρt : ρ ≠ ⊤) (f : α → ℝ≥0∞) (hf : ∫⁻ y, f y ∂μ ≤ ρ * p + c) :
    ∫⁻ y, ρ ^ k * (f y + (k : ℝ≥0∞) * c) ∂μ ≤ ρ ^ (k + 1) * (p + ((k + 1 : ℕ) : ℝ≥0∞) * c) := by
  have hpow : ρ ^ k ≠ ⊤ := ENNReal.pow_ne_top hρt
  calc ∫⁻ y, ρ ^ k * (f y + (k : ℝ≥0∞) * c) ∂μ
      = ρ ^ k * ∫⁻ y, ((k : ℝ≥0∞) * c + f y) ∂μ := by
        rw [lintegral_const_mul' _ _ hpow]
        congr 1
        exact lintegral_congr fun y => add_comm _ _
    _ ≤ ρ ^ k * ((k : ℝ≥0∞) * c + ∫⁻ y, f y ∂μ) :=
        mul_le_mul_of_nonneg_left (affine_lintegral_const_add_le μ _ f) zero_le
    _ ≤ ρ ^ k * ((k : ℝ≥0∞) * c + (ρ * p + c)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hf) zero_le
    _ ≤ ρ ^ k * (ρ * (p + ((k + 1 : ℕ) : ℝ≥0∞) * c)) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        push_cast
        calc (k : ℝ≥0∞) * c + (ρ * p + c) = ρ * p + ((k : ℝ≥0∞) + 1) * c := by ring
          _ ≤ ρ * p + ρ * (((k : ℝ≥0∞) + 1) * c) :=
              add_le_add le_rfl (le_mul_of_one_le_left' hρ)
          _ = ρ * (p + ((k : ℝ≥0∞) + 1) * c) := by ring
    _ = ρ ^ (k + 1) * (p + ((k + 1 : ℕ) : ℝ≥0∞) * c) := by
        rw [pow_succ]
        push_cast
        ring

/-- One run of the bill: the bill of the run plus the mean of the bill potential after it is at most the bill
potential before it, when the bill of the run is at most `β + γ p` and the mean of `f` at most `ρ p + c`. -/
lemma affine_bill_step {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {ρ c β γ e p : ℝ≥0∞}
    (k : ℕ) (hρ : 1 ≤ ρ) (hρt : ρ ≠ ⊤) (hγ : γ ≠ ⊤) (f : α → ℝ≥0∞) (hf : ∫⁻ y, f y ∂μ ≤ ρ * p + c)
    (he : e ≤ β + γ * p) :
    e + ∫⁻ y, (k : ℝ≥0∞) * (β + γ * (ρ ^ k * (f y + (k : ℝ≥0∞) * c))) ∂μ ≤
      ((k + 1 : ℕ) : ℝ≥0∞) * (β + γ * (ρ ^ (k + 1) * (p + ((k + 1 : ℕ) : ℝ≥0∞) * c))) := by
  have hk : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  have hpQ : p ≤ ρ ^ (k + 1) * (p + ((k + 1 : ℕ) : ℝ≥0∞) * c) :=
    le_trans le_self_add (le_mul_of_one_le_left' (one_le_pow₀ hρ))
  have hmean : ∫⁻ y, (k : ℝ≥0∞) * (β + γ * (ρ ^ k * (f y + (k : ℝ≥0∞) * c))) ∂μ ≤
      (k : ℝ≥0∞) * (β + γ * (ρ ^ (k + 1) * (p + ((k + 1 : ℕ) : ℝ≥0∞) * c))) := by
    rw [lintegral_const_mul' _ _ hk]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine (affine_lintegral_const_add_le μ β (fun y => γ * (ρ ^ k * (f y + (k : ℝ≥0∞) * c)))).trans ?_
    rw [lintegral_const_mul' _ _ hγ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (affine_drift_step μ k hρ hρt f hf) zero_le)
  have hbill : e ≤ β + γ * (ρ ^ (k + 1) * (p + ((k + 1 : ℕ) : ℝ≥0∞) * c)) :=
    he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpQ zero_le))
  calc e + ∫⁻ y, (k : ℝ≥0∞) * (β + γ * (ρ ^ k * (f y + (k : ℝ≥0∞) * c))) ∂μ
      ≤ (β + γ * (ρ ^ (k + 1) * (p + ((k + 1 : ℕ) : ℝ≥0∞) * c)))
        + (k : ℝ≥0∞) * (β + γ * (ρ ^ (k + 1) * (p + ((k + 1 : ℕ) : ℝ≥0∞) * c))) :=
        add_le_add hbill hmean
    _ = ((k + 1 : ℕ) : ℝ≥0∞) * (β + γ * (ρ ^ (k + 1) * (p + ((k + 1 : ℕ) : ℝ≥0∞) * c))) := by
        push_cast
        ring

/-- A run with the zero bill has zero expected bill. -/
lemma affine_ecost_zero {X Y : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace Y] (ℓ : X → ℝ)
    (R : Machine X Y Y) (N : NoiseSeq) (y : Y) : R.ecostN N ℓ (fun _ => (0 : ℝ≥0∞)) y = 0 := by
  simp [Machine.ecostN, Machine.cost]

/-- One run of the drift potential, from the run's own drift bound. -/
lemma affine_drift_run {X Y : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace Y] (ℓ : X → ℝ)
    (R : Machine X Y Y) (Φ : ℕ → Y → ℝ≥0∞) {ρ c : ℝ≥0∞} (m : ℕ) (hρ : 1 ≤ ρ) (hρt : ρ ≠ ⊤) (j : ℕ)
    (hj : j < m) (N : NoiseSeq) (y : Y)
    (hd : ∫⁻ y', Φ (j + 1) y' ∂(R.olawN N ℓ y) ≤ ρ * Φ j y + c) :
    R.ecostN N ℓ (fun _ => (0 : ℝ≥0∞)) y + ∫⁻ y', affine_drift_pot ρ c m Φ (j + 1) y' ∂(R.olawN N ℓ y) ≤
      affine_drift_pot ρ c m Φ j y := by
  obtain ⟨k, rfl⟩ : ∃ k, m = j + 1 + k := ⟨m - (j + 1), by omega⟩
  have e1 : j + 1 + k - (j + 1) = k := by omega
  have e2 : j + 1 + k - j = k + 1 := by omega
  rw [affine_ecost_zero, zero_add]
  simp only [affine_drift_pot, e1, e2]
  exact affine_drift_step (R.olawN N ℓ y) k hρ hρt (Φ (j + 1)) hd

/-- One run of the bill potential, from the run's bill bound and its drift bound. -/
lemma affine_bill_run {X Y : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace Y] (ℓ : X → ℝ)
    (b : X → ℝ≥0∞) (R : Machine X Y Y) (Φ : ℕ → Y → ℝ≥0∞) {ρ c β γ : ℝ≥0∞} (m : ℕ) (hρ : 1 ≤ ρ)
    (hρt : ρ ≠ ⊤) (hγ : γ ≠ ⊤) (j : ℕ) (hj : j < m) (N : NoiseSeq) (y : Y)
    (hd : ∫⁻ y', Φ (j + 1) y' ∂(R.olawN N ℓ y) ≤ ρ * Φ j y + c)
    (he : R.ecostN N ℓ b y ≤ β + γ * Φ j y) :
    R.ecostN N ℓ b y + ∫⁻ y', affine_bill_pot ρ c β γ m Φ (j + 1) y' ∂(R.olawN N ℓ y) ≤
      affine_bill_pot ρ c β γ m Φ j y := by
  obtain ⟨k, rfl⟩ : ∃ k, m = j + 1 + k := ⟨m - (j + 1), by omega⟩
  have e1 : j + 1 + k - (j + 1) = k := by omega
  have e2 : j + 1 + k - j = k + 1 := by omega
  simp only [affine_bill_pot, affine_drift_pot, e1, e2]
  exact affine_bill_step (R.olawN N ℓ y) k hρ hρt hγ (Φ (j + 1)) hd he

/-- Theorem "The count" (a) on a sequence of runs: the mean potential at the end is at most `ρ^m (Φ 0 + m c)`. -/
theorem seqDrift : SeqDriftSpec := by
  intro X Y _ _ _ ℓ R Φ ρ c m hℓ hρ hρt hct hdrift N hN y0
  have hb : Measurable (fun _ : X => (0 : ℝ≥0∞)) := measurable_const
  have key := Machine.seqM_pot_le (C := noiseN3) shiftClosed_noiseN3 hℓ hb (fun _ => R)
    (Ψ := affine_drift_pot ρ c m Φ) 0 hN y0 m
    (fun j _ h2 N' hN' y =>
      affine_drift_run ℓ R Φ m hρ hρt j (by omega) N' y (hdrift j (by omega) N' hN' y))
  have h0 : Machine.seqM (fun _ => R) 0 = Machine.pure id measurable_id := rfl
  simp only [zero_add, h0, Machine.ecostN_pure, Machine.olawN_pure, id_eq] at key
  have hΨm : ∀ y, affine_drift_pot ρ c m Φ m y = Φ m y := fun y => by simp [affine_drift_pot]
  have hmono : ∫⁻ y, Φ m y ∂((Machine.seqM (fun _ => R) m).olawN N ℓ y0) ≤
      ∫⁻ y, affine_drift_pot ρ c m Φ m y ∂((Machine.seqM (fun _ => R) m).olawN N ℓ y0) :=
    lintegral_mono fun y => (hΨm y).ge
  refine hmono.trans (le_add_self.trans (key.trans ((affine_dirac_le _ y0).trans (le_of_eq ?_))))
  simp [affine_drift_pot]

/-- Theorem "The count" (c) on a sequence of runs: the expected bill is at most `m (β + γ ρ^m (Φ 0 + m c))`. -/
theorem seqBill : SeqBillSpec := by
  intro X Y _ _ _ ℓ b R Φ ρ c β γ m hℓ hb hρ hρt hct hβ hγ hdrift hbill N hN y0
  have key := Machine.seqM_pot_le (C := noiseN3) shiftClosed_noiseN3 hℓ hb (fun _ => R)
    (Ψ := affine_bill_pot ρ c β γ m Φ) 0 hN y0 m
    (fun j _ h2 N' hN' y =>
      affine_bill_run ℓ b R Φ m hρ hρt hγ j (by omega) N' y (hdrift j (by omega) N' hN' y)
        (hbill j (by omega) N' hN' y))
  have h0 : Machine.seqM (fun _ => R) 0 = Machine.pure id measurable_id := rfl
  simp only [zero_add, h0, Machine.ecostN_pure, Machine.olawN_pure, id_eq] at key
  have hA : (Machine.seqM (fun _ => R) m).ecostN N ℓ b y0 ≤
      ∫⁻ y, affine_bill_pot ρ c β γ m Φ 0 y ∂(Measure.dirac y0) :=
    le_self_add.trans key
  refine hA.trans ((affine_dirac_le _ y0).trans (le_of_eq ?_))
  simp [affine_bill_pot, affine_drift_pot]

end BcoDim.PRun
