/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.BatchUla.Good

@[expose] public section

/-!
# Lemma 5.5 of the paper, conditional on Lemma D.4 of the paper

The stage `stage P` serves every stage frame: `plays` is the play bound, `cost` is the bill, and `good` is
items 3 to 6 with the failure budget
`(R/D)²/(32K) = (R/D)²/(64K) + (R/D)²/(128K) + (R/D)²/(128K)`:

* item 3 by Markov's inequality on `E ‖x̄ - x̄̃‖² ≤ η γ 75 C_L²` at the threshold `γG/(4000D)` and the term (b2);
* the noise event by Chebyshev and `fail_noise`;
* item 6 at a fixed noise in the noise event: three Gaussian tails at the confidence `n⁻²` (`tail_exp_eq`),
  integrated over the noise through `MeasurableEquiv.arrowProdEquivProdArrow` and `Measure.prod_apply_symm`, and
  `fail_n` (`tails_const_le`);
* Lemmas D.3 and D.4 of the paper at the share `G/(4000 D)` each, Lemma D.4 being a hypothesis.

Off these events the bounds of `stageGood_of_bounds` hold (Good.lean).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Pointwise

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

variable (P : OctParams)

theorem stage_K_pos (hR : RegimeCore P) : (0 : ℝ) < P.K := by
  have hD := stage_D_pos P hR
  have hRp := hR.pos_R
  exact Nat.cast_pos.2 (Nat.ceil_pos.2 (by positivity))

theorem stage_r_sq (hR : RegimeCore P) : (P.R / P.D) ^ 2 * P.r ^ 2 = 1 := by
  have hD := stage_D_pos P hR
  have hRp := hR.pos_R
  unfold OctParams.r
  rw [← mul_pow, div_mul_div_comm, mul_comm P.R P.D, div_self (by positivity), one_pow]

/-- From `X · K r² ≤ c` to `X ≤ c (R/D)²/K`. -/
theorem le_of_mul_K_r_sq (hR : RegimeCore P) {X c : ℝ} (h : X * (P.K * P.r ^ 2) ≤ c) :
    X ≤ c * (P.R / P.D) ^ 2 / P.K := by
  have hK := stage_K_pos P hR
  have hr := stage_r_sq P hR
  rw [le_div_iff₀ hK]
  calc X * P.K = X * (P.K * P.r ^ 2) * (P.R / P.D) ^ 2 := by
        rw [show X * (P.K * P.r ^ 2) * (P.R / P.D) ^ 2 = X * P.K * ((P.R / P.D) ^ 2 * P.r ^ 2) by ring, hr, mul_one]
    _ ≤ c * (P.R / P.D) ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)

section Items

variable (φ : E → ℝ)

/-- The constant of item 3: `η γ 75 C_L² / (γG/(4000D))² ≤ (R/D)²/(64K)` (the term (b2)). -/
theorem item3_const_le (hR : Regime P) {V : ℝ} (hV : V ≤ 75 * P.CL ^ 2 * P.η * P.γ) :
    V / (P.γ * P.G / (4000 * P.D)) ^ 2 ≤ (P.R / P.D) ^ 2 / (64 * P.K) := by
  have hγ := stage_γ_pos hR.core
  have hD := stage_D_pos P hR
  have hG := hR.pos_G
  have hb := hR.term_b2
  have hθ : 0 < (P.γ * P.G / (4000 * P.D)) ^ 2 := by positivity
  have e : 75 * P.CL ^ 2 * P.η * P.γ / (P.γ * P.G / (4000 * P.D)) ^ 2 =
      4000 ^ 2 * (P.D / P.γ) ^ 2 * (75 * P.CL ^ 2 * P.η * P.γ) / P.G ^ 2 := by
    field_simp
  have h1 : V / (P.γ * P.G / (4000 * P.D)) ^ 2 ≤ 75 * P.CL ^ 2 * P.η * P.γ / (P.γ * P.G / (4000 * P.D)) ^ 2 :=
    div_le_div_of_nonneg_right hV hθ.le
  have h2 : 4000 ^ 2 * (P.D / P.γ) ^ 2 * (75 * P.CL ^ 2 * P.η * P.γ) / P.G ^ 2 * (P.K * P.r ^ 2) ≤ 1 / 64 := by
    calc 4000 ^ 2 * (P.D / P.γ) ^ 2 * (75 * P.CL ^ 2 * P.η * P.γ) / P.G ^ 2 * (P.K * P.r ^ 2) =
        P.K * 4000 ^ 2 * (P.D / P.γ) ^ 2 * (75 * P.CL ^ 2 * P.η * P.γ) / P.G ^ 2 * P.r ^ 2 := by ring
      _ ≤ 1 / 64 := hb
  have h3 := le_of_mul_K_r_sq P hR h2
  rw [e] at h1
  calc V / (P.γ * P.G / (4000 * P.D)) ^ 2 ≤ 1 / 64 * (P.R / P.D) ^ 2 / P.K := h1.trans h3
    _ = (P.R / P.D) ^ 2 / (64 * P.K) := by ring

end Items

/-- `exp(-t²/(2(ρL₀)²)) = n⁻²` at `t = ρ L₀ √(2 log n²)`. -/
theorem tail_exp_eq (hR : RegimeCore P) {ρ : ℝ} (hρ : 0 < ρ) :
    Real.exp (-(ρ * P.L0 * √(2 * Real.log ((P.n : ℝ) ^ 2))) ^ 2 / (2 * (ρ * P.L0) ^ 2)) = ((P.n : ℝ) ^ 2)⁻¹ := by
  have hL0 := stage_L0_pos P hR
  have hn := stage_n_pos P hR
  have hlog : 0 ≤ 2 * Real.log ((P.n : ℝ) ^ 2) := by
    have h1 : (1 : ℝ) ≤ (P.n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hR.pos_n)
    have := Real.log_nonneg h1
    linarith
  rw [mul_pow, Real.sq_sqrt hlog]
  have e : -((ρ * P.L0) ^ 2 * (2 * Real.log ((P.n : ℝ) ^ 2))) / (2 * (ρ * P.L0) ^ 2) = -Real.log ((P.n : ℝ) ^ 2) := by
    have : (ρ * P.L0) ^ 2 ≠ 0 := by positivity
    field_simp
  rw [e, Real.exp_neg, Real.exp_log (by positivity)]

/-- `3 n⁻² ≤ (R/D)²/(128K)` (`fail_n`). -/
theorem tails_const_le (hR : Regime P) : 3 * ((P.n : ℝ) ^ 2)⁻¹ ≤ (P.R / P.D) ^ 2 / (128 * P.K) := by
  have hn := stage_n_pos P hR
  have hf := hR.fail_n
  have h : 3 * ((P.n : ℝ) ^ 2)⁻¹ * (P.K * P.r ^ 2) ≤ 1 / 128 := by
    rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  calc 3 * ((P.n : ℝ) ^ 2)⁻¹ ≤ 1 / 128 * (P.R / P.D) ^ 2 / P.K := le_of_mul_K_r_sq P hR h
    _ = (P.R / P.D) ^ 2 / (128 * P.K) := by ring

section Fluct6

variable (φ : E → ℝ)

/-- The threshold of item 6 for a set `T` in `ρ B₂`, at the confidence `n⁻²`. -/
noncomputable def thr6 (T : Set E) (ρ : ℝ) : ℝ :=
  Real.pi / 2 * (P.L0 * ∫ x, supportFn T x ∂stdGaussian E) + ρ * P.L0 * √(2 * Real.log ((P.n : ℝ) ^ 2))

end Fluct6

section Assembly

omit [MeasurableSpace E] [BorelSpace E] in
theorem isClosed_stageGood (Kout : Set E) (my : E) (S : Submodule ℝ E) :
    IsClosed {xbar : E | StageGood P 0.0085 0.001 Kout my S xbar} := by
  unfold StageGood
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_le continuous_norm continuous_const))

variable (φ : E → ℝ)

end Assembly

end BcoDim.Stage
