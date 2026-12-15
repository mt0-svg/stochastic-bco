/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Field.Model
public import Mathlib.Probability.Moments.SubGaussian
public import BcoDim.Lib.Bandit.N3.Class

@[expose] public section

/-!
# The noise of a random loss at a point (Lemma "The noise of random losses" (a), (c) of the paper)

For a random loss `R` and a point `x`, the noise of a play at `x` is `ξ θ x = R.obs θ x - physOracle R.mean x`, the
observation minus its mean (`noise`). Under `θ ~ R.P`:

* it is centred (`integral_noise`), lies in an interval of length `1` (`noise_mem_Icc`, so `|ξ| ≤ 1`),
  is `1/4`-subgaussian in the moment generating function sense (`hasSubgaussianMGF_noise`, Hoeffding's lemma) and has
  second moment at most `1/4` (`integral_noise_sq_le`);
* every realisation is `2`-Lipschitz in the played point on the ball (`noise_lip`).
-/

open MeasureTheory ProbabilityTheory Metric

namespace BcoDim.Lib.Bandit

namespace RandLoss

variable {D : ℕ} (R : RandLoss D)

/-- The noise of a play at `x` when the round's parameter is `θ`. -/
noncomputable def noise (θ : R.Θ) (x : Euc D) : ℝ := R.obs θ x - physOracle R.mean x

lemma physOracle_mean_mem_Icc (x : Euc D) : physOracle R.mean x ∈ Set.Icc (0 : ℝ) 1 :=
  R.mean_mem_Icc (retr_mem x)

lemma noise_mem_Icc (θ : R.Θ) (x : Euc D) :
    R.noise θ x ∈ Set.Icc (-physOracle R.mean x) (1 - physOracle R.mean x) := by
  have h := R.obs_mem_Icc θ x
  exact ⟨by unfold noise; linarith [h.1], by unfold noise; linarith [h.2]⟩

lemma abs_noise_le (θ : R.Θ) (x : Euc D) : |R.noise θ x| ≤ 1 := by
  have h := R.noise_mem_Icc θ x
  have hm := R.physOracle_mean_mem_Icc x
  rw [abs_le]
  constructor <;> linarith [h.1, h.2, hm.1, hm.2]

lemma measurable_noise : Measurable fun p : R.Θ × Euc D => R.noise p.1 p.2 :=
  R.measurable_obs.sub ((R.mean_mem.2.continuousOn.comp_continuous continuous_retr retr_mem).measurable.comp
    measurable_snd)

lemma integrable_noise (x : Euc D) : Integrable (fun θ => R.noise θ x) R.P :=
  (R.integrable_obs x).sub (integrable_const _)

/-- The noise is centred. -/
lemma integral_noise (x : Euc D) : ∫ θ, R.noise θ x ∂R.P = 0 := by
  show ∫ θ, (R.obs θ x - physOracle R.mean x) ∂R.P = 0
  rw [integral_sub (R.integrable_obs x) (integrable_const _), integral_obs]
  simp

/-- The noise is `1/4`-subgaussian (Hoeffding's lemma: a centred variable in an interval of length `1`). -/
lemma hasSubgaussianMGF_noise (x : Euc D) :
    HasSubgaussianMGF (fun θ => R.noise θ x) (1 / 4) R.P := by
  have hm : AEMeasurable (fun θ => R.obs θ x) R.P := (R.integrable_obs x).aemeasurable
  have h := hasSubgaussianMGF_of_mem_Icc (μ := R.P) (a := 0) (b := 1) hm
    (Filter.Eventually.of_forall fun θ => R.obs_mem_Icc θ x)
  have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = 1 / 4 := by
    ext; simp; norm_num
  rw [hc] at h
  have hmean : (R.P)[fun θ => R.obs θ x] = physOracle R.mean x := R.integral_obs x
  rw [hmean] at h
  exact h

/-- The second moment of the noise is at most `1/4`. -/
lemma integral_noise_sq_le (x : Euc D) : ∫ θ, R.noise θ x ^ 2 ∂R.P ≤ 1 / 4 := by
  have h := R.hasSubgaussianMGF_noise x
  have := subG_integral_sq_le h
  simpa using this

/-- Every realisation of the noise is `2`-Lipschitz on the ball. -/
lemma noise_lip (θ : R.Θ) {x y : Euc D} (hx : x ∈ closedBall (0 : Euc D) 1) (hy : y ∈ closedBall (0 : Euc D) 1) :
    |R.noise θ x - R.noise θ y| ≤ 2 * dist x y := by
  have hrx : retr x = x := by
    rw [retr, max_eq_left (mem_closedBall_zero_iff.1 hx), inv_one, one_smul]
  have hry : retr y = y := by
    rw [retr, max_eq_left (mem_closedBall_zero_iff.1 hy), inv_one, one_smul]
  have h1 := (R.mem θ).2.dist_le_mul x hx y hy
  have h2 := R.mean_mem.2.dist_le_mul x hx y hy
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h1 h2
  simp only [noise, obs, physOracle, hrx, hry]
  calc |R.L θ x - R.mean x - (R.L θ y - R.mean y)| = |(R.L θ x - R.L θ y) - (R.mean x - R.mean y)| := by ring_nf
    _ ≤ |R.L θ x - R.L θ y| + |R.mean x - R.mean y| := abs_sub _ _
    _ ≤ 2 * dist x y := by linarith

end RandLoss

end BcoDim.Lib.Bandit
