/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.TheoremField
public import BcoDim.Sanity
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section

/-!
# The hypotheses of the regret bound for losses drawn at random can be met

`RegretBoundField b` (BcoDim/TheoremField.lean), and with it `TheoremField12`, quantifies over the random losses
`FieldLoss D L` and the laws on their parameters. At every dimension `D ≥ 1` the class holds a loss that is random
indeed: the parameter is a fair coin `θ ∈ {true, false}` and `L θ x = 1/2 ± x_0/2`, an affine loss with values in
`[0, 1]` on the ball whose two values at the point `e_0` of the ball are `1` and `0`; `fieldHyps_satisfiable` states
that each has positive probability (each has probability `1/2`). So the theorem is not vacuous, and its losses need
not be deterministic. The Comparator configuration of `TheoremField12` names `fieldHyps_satisfiable` beside the
theorem.
-/

open MeasureTheory ProbabilityTheory Real

namespace BcoDim.SanityField

/-- The coin loss along the coordinate `i`: `1/2 + x_i/2` on heads, `1/2 - x_i/2` on tails. -/
noncomputable def coinLoss {D : ℕ} (i : Fin D) : Bool → (Fin D → ℝ) → ℝ :=
  fun b x => 1 / 2 + (if b then (1 / 2 : ℝ) else -(1 / 2)) * x i

/-- A coordinate of a point of the ball lies in `[-1, 1]`. -/
theorem abs_coord_le {D : ℕ} {x : Fin D → ℝ} (hx : x ∈ ball D) (i : Fin D) : |x i| ≤ 1 := by
  have h1 : x i ^ 2 ≤ x ⬝ᵥ x := by
    rw [dotProduct]
    have := Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i)
    simpa [sq] using this
  have h2 : x ⬝ᵥ x ≤ 1 := hx
  have : x i ^ 2 ≤ 1 := h1.trans h2
  exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)

/-- A coordinate of a difference is at most the Euclidean norm of the difference. -/
theorem abs_coord_le_sqrt {D : ℕ} (z : Fin D → ℝ) (i : Fin D) : |z i| ≤ √(z ⬝ᵥ z) := by
  apply Real.abs_le_sqrt
  rw [dotProduct]
  have := Finset.single_le_sum (f := fun j => z j * z j) (fun j _ => mul_self_nonneg (z j))
    (Finset.mem_univ i)
  simpa [sq] using this

theorem coinLoss_mem {D : ℕ} (i : Fin D) (b : Bool) :
    coinLoss i b ∈ Flip D ∧ ∀ x ∈ ball D, coinLoss i b x ∈ Set.Icc (0 : ℝ) 1 := by
  set c : ℝ := if b then (1 / 2 : ℝ) else -(1 / 2) with hc
  have hc2 : |c| = 1 / 2 := by cases b <;> simp [hc, abs_of_pos]
  refine ⟨⟨⟨Sanity.ball_convex D, fun x _ y _ a b' _ _ hab => le_of_eq ?_⟩, fun x _ y _ => ?_⟩, fun x hx => ?_⟩
  · simp only [coinLoss, ← hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(1 / 2) : ℝ) * hab
  · simp only [coinLoss, ← hc]
    have h1 : 1 / 2 + c * x i - (1 / 2 + c * y i) = c * (x - y) i := by simp [Pi.sub_apply]; ring
    rw [h1, abs_mul, hc2]
    have := abs_coord_le_sqrt (x - y) i
    have h0 : 0 ≤ |(x - y) i| := abs_nonneg _
    linarith
  · simp only [coinLoss, ← hc, Set.mem_Icc]
    have hxi := abs_coord_le hx i
    have hcx : |c * x i| ≤ 1 / 2 := by rw [abs_mul, hc2]; nlinarith [abs_nonneg (x i)]
    constructor <;> linarith [abs_le.mp hcx]

/-- The coin loss is a random loss. -/
theorem fieldLoss_coin {D : ℕ} (i : Fin D) : FieldLoss D (coinLoss i) :=
  ⟨fun _ _ => measurable_of_countable _, coinLoss_mem i⟩

/-- The fair coin. -/
noncomputable def coinPM : ProbabilityMeasure Bool :=
  ⟨(2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false), ⟨by
    rw [smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul, one_add_one_eq_two,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩⟩

theorem coinPM_singleton (b : Bool) : 0 < coinPM {b} := by
  have hpos : (0 : ENNReal) < (coinPM : Measure Bool) {b} := by
    show (0 : ENNReal) < ((2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)) {b}
    rw [smul_apply, add_apply, smul_eq_mul]
    cases b <;> simp
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hpos
  exact_mod_cast hpos

/-- The unit vector `e_i`, a point of the ball. -/
theorem single_mem_ball {D : ℕ} (i : Fin D) : Pi.single i (1 : ℝ) ∈ ball D := by
  show Pi.single i (1 : ℝ) ⬝ᵥ Pi.single i (1 : ℝ) ≤ 1
  simp

/-- The hypotheses of `RegretBoundField`, so of `TheoremField12`, can be met at every `D ≥ 1` and `n ≥ 2` by a
random loss whose value at a point of the ball takes two different values, each with positive probability. -/
theorem fieldHyps_satisfiable : ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 2 ≤ n →
    ∃ (Θ : Type) (_ : MeasurableSpace Θ) (P : ProbabilityMeasure Θ) (L : Θ → (Fin D → ℝ) → ℝ),
      FieldLoss D L ∧ ∃ x ∈ ball D, ∃ θ₁ θ₂ : Θ, L θ₁ x ≠ L θ₂ x ∧ 0 < P {θ₁} ∧ 0 < P {θ₂} := by
  intro D hD _ _
  let i : Fin D := ⟨0, hD⟩
  refine ⟨Bool, inferInstance, coinPM, coinLoss i, fieldLoss_coin i, Pi.single i 1, single_mem_ball i,
    true, false, ?_, coinPM_singleton true, coinPM_singleton false⟩
  simp [coinLoss]

end BcoDim.SanityField
