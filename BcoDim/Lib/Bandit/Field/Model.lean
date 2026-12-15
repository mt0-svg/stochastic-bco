/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Loss
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Random losses on the ball

The model of losses drawn at random (BcoDim/TheoremField.lean) on `Euc D`. A random loss `R : RandLoss D` is a law
`R.P` on a measurable space `R.Θ` and a map `R.L : R.Θ → Euc D → ℝ` with every `R.L θ` in `LossB D` with values in
`[0, 1]` on the ball and `θ ↦ R.L θ x` measurable at every point `x` of the ball.

* `R.obs θ x = R.L θ (retr x)`: what a play at `x` observes when the round's parameter is `θ`; jointly measurable
  (`measurable_obs`, from the continuity in `x` and the measurability in `θ`, Carathéodory's lemma
  `measurable_uncurry_of_continuous_of_measurable`).
* `R.mean x = ∫ R.L θ x dP`: the mean loss, in `LossB D` with values in `[0, 1]` on the ball (`mean_mem`,
  `mean_mem_Icc`).
-/

open MeasureTheory ProbabilityTheory Metric

namespace BcoDim.Lib.Bandit

/-- A random loss on the ball of `Euc D`. -/
structure RandLoss (D : ℕ) : Type 1 where
  /-- The parameters. -/
  Θ : Type
  [mΘ : MeasurableSpace Θ]
  /-- The law of the parameter of a round. -/
  P : Measure Θ
  [prob : IsProbabilityMeasure P]
  /-- The loss of a parameter. -/
  L : Θ → Euc D → ℝ
  mem : ∀ θ, L θ ∈ LossB D
  mem_Icc : ∀ θ, ∀ x ∈ closedBall (0 : Euc D) 1, L θ x ∈ Set.Icc (0 : ℝ) 1
  measurable_L : ∀ x ∈ closedBall (0 : Euc D) 1, Measurable fun θ => L θ x

attribute [instance] RandLoss.mΘ RandLoss.prob

namespace RandLoss

variable {D : ℕ} (R : RandLoss D)

/-- The observation of a play at `x` when the round's parameter is `θ`: the loss at the played point `retr x`. -/
noncomputable def obs (θ : R.Θ) (x : Euc D) : ℝ := R.L θ (retr x)

/-- The mean loss. -/
noncomputable def mean (x : Euc D) : ℝ := ∫ θ, R.L θ x ∂R.P

lemma continuous_obs (θ : R.Θ) : Continuous (R.obs θ) :=
  (R.mem θ).2.continuousOn.comp_continuous continuous_retr retr_mem

lemma obs_mem_Icc (θ : R.Θ) (x : Euc D) : R.obs θ x ∈ Set.Icc (0 : ℝ) 1 := R.mem_Icc θ _ (retr_mem x)

/-- The observation is jointly measurable in the parameter and the point. -/
lemma measurable_obs : Measurable fun p : R.Θ × Euc D => R.obs p.1 p.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (x : Euc D) (θ : R.Θ) => R.obs θ x)
    (fun θ => R.continuous_obs θ) (fun x => R.measurable_L _ (retr_mem x))
  exact h.comp measurable_swap

lemma integrable_L {x : Euc D} (hx : x ∈ closedBall (0 : Euc D) 1) : Integrable (fun θ => R.L θ x) R.P :=
  Integrable.of_mem_Icc 0 1 (R.measurable_L x hx).aemeasurable (Filter.Eventually.of_forall fun θ => R.mem_Icc θ x hx)

lemma integrable_obs (x : Euc D) : Integrable (fun θ => R.obs θ x) R.P := R.integrable_L (retr_mem x)

lemma mean_mem_Icc {x : Euc D} (hx : x ∈ closedBall (0 : Euc D) 1) : R.mean x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact integral_nonneg fun θ => (R.mem_Icc θ x hx).1
  · calc R.mean x ≤ ∫ _θ, (1 : ℝ) ∂R.P :=
          integral_mono (R.integrable_L hx) (integrable_const 1) fun θ => (R.mem_Icc θ x hx).2
      _ = 1 := by simp

/-- The mean loss is in `LossB D`: convex and `1`-Lipschitz on the ball, as a mean of such losses. -/
lemma mean_mem : R.mean ∈ LossB D := by
  refine ⟨⟨convex_closedBall 0 1, fun x hx y hy a b ha hb hab => ?_⟩, ?_⟩
  · have hxy : a • x + b • y ∈ closedBall (0 : Euc D) 1 := convex_closedBall 0 1 hx hy ha hb hab
    simp only [mean, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
    · exact integral_mono (R.integrable_L hxy)
        (((R.integrable_L hx).const_mul a).add ((R.integrable_L hy).const_mul b))
        fun θ => (R.mem θ).1.2 hx hy ha hb hab
    · exact (R.integrable_L hx).const_mul a
    · exact (R.integrable_L hy).const_mul b
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul, mean, mean, ← integral_sub (R.integrable_L hx) (R.integrable_L hy)]
    calc |∫ θ, (R.L θ x - R.L θ y) ∂R.P| ≤ ∫ θ, |R.L θ x - R.L θ y| ∂R.P := abs_integral_le_integral_abs
      _ ≤ ∫ _θ, dist x y ∂R.P := by
          refine integral_mono ((R.integrable_L hx).sub (R.integrable_L hy)).abs (integrable_const _) fun θ => ?_
          have := (R.mem θ).2.dist_le_mul x hx y hy
          rwa [Real.dist_eq, NNReal.coe_one, one_mul] at this
      _ = dist x y := by simp

/-- The mean of the observation at `x` is the mean loss at the played point. -/
lemma integral_obs (x : Euc D) : ∫ θ, R.obs θ x ∂R.P = physOracle R.mean x := rfl

end RandLoss

end BcoDim.Lib.Bandit
