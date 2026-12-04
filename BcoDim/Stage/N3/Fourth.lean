/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Moments
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The class N3: fourth moments

For a `1`-subgaussian variable `ξ` (moment generating function at most `e^{λ²/2}`), `cosh (2ξ) ≥ 1 + 2ξ² + (2/3)ξ⁴`
and `𝔼 cosh (2ξ) ≤ e²` give `𝔼 ξ⁴ ≤ (3/2)(e² - 1) - 3 𝔼 ξ²` (`subG1_integral_pow_four_le`). For two rounds `t ≠ u`
of a noise sequence of the class N3, independence gives
`𝔼 (z_t - z_u)⁴ = 𝔼 z_t⁴ + 6 𝔼 z_t² 𝔼 z_u² + 𝔼 z_u⁴ ≤ 3(e² - 1) = D4` (`integral_noiseOf_pair_pow_four_le`), with
`D4 < 19.2` (`D4_lt`); Gaussian noise has `12`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

open BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim

/-- The bound `3(e² - 1)` on the fourth moment of the difference of two rounds of the noise. -/
noncomputable def D4 : ℝ := 3 * (exp 2 - 1)

theorem D4_pos : 0 < D4 := by
  unfold D4
  have := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
  linarith

theorem D4_lt : D4 < 19.2 := by
  unfold D4
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have e : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith

/-- `1 + x²/2 + x⁴/24 ≤ cosh x`. -/
theorem cosh_ge_quartic (x : ℝ) : 1 + x ^ 2 / 2 + x ^ 4 / 24 ≤ cosh x := by
  have h := sum_le_hasSum (Finset.range 3)
    (fun n _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity)) (Real.hasSum_cosh x)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

section Var

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

theorem subG_integrable_pow {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) (k : ℕ) :
    Integrable (fun ω => X ω ^ k) μ := by
  have h : MemLp X (k : ℝ≥0) μ := hX.memLp k
  have h' : MemLp X (k : ENNReal) μ := by simpa using h
  refine (h'.integrable_norm_pow').mono' ((hX.memLp 1).aestronglyMeasurable.pow k) ?_
  exact Filter.Eventually.of_forall fun ω => by rw [norm_pow]

/-- The fourth moment of a `1`-subgaussian variable. -/
theorem subG1_integral_pow_four_le (hX : HasSubgaussianMGF X 1 μ) :
    ∫ ω, X ω ^ 4 ∂μ ≤ 3 / 2 * (exp 2 - 1) - 3 * ∫ ω, X ω ^ 2 ∂μ := by
  have h2 := subG_integrable_pow hX 2
  have h4 := subG_integrable_pow hX 4
  have hp : Integrable (fun ω => exp (2 * X ω)) μ := hX.integrable_exp_mul 2
  have hn : Integrable (fun ω => exp (-(2 * X ω))) μ := by
    simpa only [neg_mul] using hX.integrable_exp_mul (-2)
  have hcosh : ∫ ω, cosh (2 * X ω) ∂μ ≤ exp 2 := by
    simp_rw [cosh_eq]
    rw [integral_div, integral_add hp hn]
    have h1 := hX.mgf_le 2
    have h1' := hX.mgf_le (-2)
    simp only [mgf, neg_mul, neg_sq] at h1 h1'
    have e : ((1 : ℝ≥0) : ℝ) * 2 ^ 2 / 2 = 2 := by norm_num
    rw [e] at h1 h1'
    linarith
  have hc : Integrable (fun ω => cosh (2 * X ω)) μ := by
    simp_rw [cosh_eq]
    exact (hp.add hn).div_const 2
  have hpoly : Integrable (fun ω => 1 + 2 * X ω ^ 2 + 2 / 3 * X ω ^ 4) μ :=
    ((integrable_const 1).add (h2.const_mul 2)).add (h4.const_mul (2 / 3))
  have hlow : ∫ ω, (1 + 2 * X ω ^ 2 + 2 / 3 * X ω ^ 4) ∂μ ≤ ∫ ω, cosh (2 * X ω) ∂μ := by
    refine integral_mono hpoly hc fun ω => ?_
    have := cosh_ge_quartic (2 * X ω)
    have e : 1 + (2 * X ω) ^ 2 / 2 + (2 * X ω) ^ 4 / 24 = 1 + 2 * X ω ^ 2 + 2 / 3 * X ω ^ 4 := by ring
    rw [e] at this
    exact this
  have heq : ∫ ω, (1 + 2 * X ω ^ 2 + 2 / 3 * X ω ^ 4) ∂μ =
      1 + 2 * ∫ ω, X ω ^ 2 ∂μ + 2 / 3 * ∫ ω, X ω ^ 4 ∂μ := by
    have hA : Integrable (fun ω => 1 + 2 * X ω ^ 2) μ := (integrable_const 1).add (h2.const_mul 2)
    have hB : Integrable (fun ω => 2 / 3 * X ω ^ 4) μ := h4.const_mul (2 / 3)
    have hC : Integrable (fun ω => 2 * X ω ^ 2) μ := h2.const_mul 2
    rw [integral_add hA hB, integral_add (integrable_const 1) hC, integral_const, probReal_univ, smul_eq_mul,
      mul_one, integral_const_mul, integral_const_mul]
  linarith

end Var

section Noise

variable {N : NoiseSeq}

theorem hasSubgaussianMGF_coord (hN : N ∈ noiseN3) (t : ℕ) :
    HasSubgaussianMGF (fun z : ℕ → ℝ => z t) 1 (noiseOf N) := by
  have h : HasSubgaussianMGF id 1 ((noiseOf N).map fun z : ℕ → ℝ => z t) := by
    rw [noiseOf_map_eval]
    exact hN t
  exact HasSubgaussianMGF.of_map (show Measurable fun z : ℕ → ℝ => z t from measurable_pi_apply t).aemeasurable h

theorem integrable_noiseOf_pow (hN : N ∈ noiseN3) (t k : ℕ) :
    Integrable (fun z : ℕ → ℝ => z t ^ k) (noiseOf N) :=
  subG_integrable_pow (hasSubgaussianMGF_coord hN t) k

theorem integral_noiseOf_sq_le (hN : N ∈ noiseN3) (t : ℕ) : ∫ z, z t ^ 2 ∂noiseOf N ≤ 1 := by
  have h := subG_integral_sq_le (hasSubgaussianMGF_coord hN t)
  simpa using h

theorem indepFun_noiseOf_pow (N : NoiseSeq) {t u : ℕ} (htu : t ≠ u) (j k : ℕ) :
    IndepFun (fun z : ℕ → ℝ => z t ^ j) (fun z => z u ^ k) (noiseOf N) := by
  have hind : IndepFun (fun z : ℕ → ℝ => z t) (fun z => z u) (noiseOf N) :=
    (iIndepFun_noiseOf N (Y := fun _ x => x) fun _ => measurable_id).indepFun htu
  exact hind.comp (measurable_id.pow_const j) (measurable_id.pow_const k)

theorem integral_noiseOf_pow_mul_pow (N : NoiseSeq) {t u : ℕ} (htu : t ≠ u) (j k : ℕ) :
    ∫ z, z t ^ j * z u ^ k ∂noiseOf N = (∫ z, z t ^ j ∂noiseOf N) * ∫ z, z u ^ k ∂noiseOf N :=
  (indepFun_noiseOf_pow N htu j k).integral_fun_mul_eq_mul_integral
    ((measurable_pi_apply t).pow_const j).aestronglyMeasurable
    ((measurable_pi_apply u).pow_const k).aestronglyMeasurable

theorem integrable_noiseOf_pow_mul_pow (hN : N ∈ noiseN3) {t u : ℕ} (htu : t ≠ u) (j k : ℕ) :
    Integrable (fun z : ℕ → ℝ => z t ^ j * z u ^ k) (noiseOf N) :=
  (indepFun_noiseOf_pow N htu j k).integrable_mul (integrable_noiseOf_pow hN t j)
    (integrable_noiseOf_pow hN u k)

/-- The fourth moment of the difference of two rounds: at most `D4 = 3(e² - 1)`. -/
theorem integral_noiseOf_pair_pow_four_le (hN : N ∈ noiseN3) {t u : ℕ} (htu : t ≠ u) :
    ∫ z, (z t - z u) ^ 4 ∂noiseOf N ≤ D4 := by
  have I := integrable_noiseOf_pow_mul_pow hN htu
  have e : ∀ z : ℕ → ℝ, (z t - z u) ^ 4 = (z t ^ 4 * z u ^ 0 + z t ^ 0 * z u ^ 4 + 6 * (z t ^ 2 * z u ^ 2)) -
      4 * (z t ^ 3 * z u ^ 1) - 4 * (z t ^ 1 * z u ^ 3) := fun z => by ring
  have hA : Integrable (fun z : ℕ → ℝ => z t ^ 4 * z u ^ 0 + z t ^ 0 * z u ^ 4) (noiseOf N) := (I 4 0).add (I 0 4)
  have h6 : Integrable (fun z : ℕ → ℝ => 6 * (z t ^ 2 * z u ^ 2)) (noiseOf N) := (I 2 2).const_mul 6
  have h31 : Integrable (fun z : ℕ → ℝ => 4 * (z t ^ 3 * z u ^ 1)) (noiseOf N) := (I 3 1).const_mul 4
  have h13 : Integrable (fun z : ℕ → ℝ => 4 * (z t ^ 1 * z u ^ 3)) (noiseOf N) := (I 1 3).const_mul 4
  have hB : Integrable (fun z : ℕ → ℝ => z t ^ 4 * z u ^ 0 + z t ^ 0 * z u ^ 4 + 6 * (z t ^ 2 * z u ^ 2))
      (noiseOf N) := hA.add h6
  have hC : Integrable (fun z : ℕ → ℝ => z t ^ 4 * z u ^ 0 + z t ^ 0 * z u ^ 4 + 6 * (z t ^ 2 * z u ^ 2) -
      4 * (z t ^ 3 * z u ^ 1)) (noiseOf N) := hB.sub h31
  simp_rw [e]
  rw [integral_sub hC h13, integral_sub hB h31, integral_add hA h6, integral_add (I 4 0) (I 0 4),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_noiseOf_pow_mul_pow N htu 4 0,
    integral_noiseOf_pow_mul_pow N htu 0 4, integral_noiseOf_pow_mul_pow N htu 2 2,
    integral_noiseOf_pow_mul_pow N htu 3 1, integral_noiseOf_pow_mul_pow N htu 1 3]
  simp only [pow_zero, pow_one, integral_const, probReal_univ, smul_eq_mul, integral_noiseOf_coord hN, mul_zero,
    zero_mul, mul_one, one_mul, sub_zero]
  have h4t := subG1_integral_pow_four_le (hasSubgaussianMGF_coord hN t)
  have h4u := subG1_integral_pow_four_le (hasSubgaussianMGF_coord hN u)
  have hvt := integral_noiseOf_sq_le hN t
  have hvu := integral_noiseOf_sq_le hN u
  have hvt0 : 0 ≤ ∫ z, z t ^ 2 ∂noiseOf N := integral_nonneg fun z => sq_nonneg _
  have hvu0 : 0 ≤ ∫ z, z u ^ 2 ∂noiseOf N := integral_nonneg fun z => sq_nonneg _
  unfold D4
  nlinarith [mul_nonneg hvt0 (sub_nonneg.2 hvu), mul_nonneg hvu0 (sub_nonneg.2 hvt)]

theorem integrable_noiseOf_pair_pow (hN : N ∈ noiseN3) {t u : ℕ} (htu : t ≠ u) (k : ℕ) :
    Integrable (fun z : ℕ → ℝ => (z t - z u) ^ k) (noiseOf N) := by
  have h : HasSubgaussianMGF (fun z : ℕ → ℝ => z t - z u) (1 + 1) (noiseOf N) :=
    (hasSubgaussianMGF_coord hN t).sub_of_indepFun (hasSubgaussianMGF_coord hN u)
      ((iIndepFun_noiseOf N (Y := fun _ x => x) fun _ => measurable_id).indepFun htu)
  exact subG_integrable_pow h k

end Noise

end BcoDim.Stage.N3
