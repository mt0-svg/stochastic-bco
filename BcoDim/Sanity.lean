/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Statement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Probability.Moments.Basic

@[expose] public section

/-!
# The hypotheses of the regret bound can be met

`RegretBound b` (BcoDim/Theorem.lean), and with it `TheoremOct12 = RegretBound (17 / 12)`, quantifies over the losses
of `Flip D` and the noise laws of `SubG1`. Both classes are nonempty at every dimension and horizon: the constant
loss `0` is in `Flip D`, and the point mass at `0` is in `SubG1` (`hyps_satisfiable`), so the theorem is not vacuous.
Comparator checks `hyps_satisfiable` against the challenge.
-/

open MeasureTheory ProbabilityTheory Real

namespace BcoDim.Sanity

theorem ball_convex (D : ℕ) : Convex ℝ (ball D) := by
  intro x hx y hy a b ha hb hab
  simp only [ball, Set.mem_ofPred_eq] at hx hy ⊢
  have hcoord : ∀ i, (a * x i + b * y i) ^ 2 ≤ a * x i ^ 2 + b * y i ^ 2 := by
    intro i
    have : b = 1 - a := by linarith
    subst this
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))]
  have e1 : (a • x + b • y) ⬝ᵥ (a • x + b • y) = ∑ i, (a * x i + b * y i) ^ 2 := by
    simp [dotProduct, sq]
  have e2 : a * (x ⬝ᵥ x) + b * (y ⬝ᵥ y) = ∑ i, (a * x i ^ 2 + b * y i ^ 2) := by
    simp [dotProduct, sq, Finset.sum_add_distrib, Finset.mul_sum]
  calc (a • x + b • y) ⬝ᵥ (a • x + b • y) = ∑ i, (a * x i + b * y i) ^ 2 := e1
    _ ≤ ∑ i, (a * x i ^ 2 + b * y i ^ 2) := Finset.sum_le_sum fun i _ => hcoord i
    _ = a * (x ⬝ᵥ x) + b * (y ⬝ᵥ y) := e2.symm
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

/-- The constant loss `0` is in `Flip D`. -/
theorem const_mem_Flip (D : ℕ) : (fun _ => (0 : ℝ)) ∈ Flip D :=
  ⟨convexOn_const 0 (ball_convex D), fun x _ y _ => by simp⟩

/-- The point mass at `0`. -/
noncomputable def dirac0 : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩

/-- The point mass at `0` is in the noise class. -/
theorem subG1_dirac0 : SubG1 dirac0 := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · exact integrable_dirac (by simp)
  · show mgf id (Measure.dirac 0) t ≤ _
    simp only [mgf, id_eq, integral_dirac, mul_zero, exp_zero, NNReal.coe_one, one_mul]
    exact one_le_exp (by positivity)

/-- The hypotheses of `RegretBound`, so of `TheoremOct12`, can be met together at every `D ≥ 1` and `n ≥ 2`. -/
theorem hyps_satisfiable : ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 2 ≤ n →
    (Flip D).Nonempty ∧ ∃ ν : ℕ → MeasureTheory.ProbabilityMeasure ℝ, ∀ t, SubG1 (ν t) :=
  fun D _ _ _ => ⟨⟨_, const_mem_Flip D⟩, ⟨fun _ => dirac0, fun _ => subG1_dirac0⟩⟩

end BcoDim.Sanity
