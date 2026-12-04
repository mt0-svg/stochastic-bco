/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecDescentStep
public import BcoDim.Lib.StochApprox.Round

/-!
# The arithmetic of one descent step on reals: proofs

Proves `StepRealSpec`, `StartRealSpec` and `StepSumSpec` of `BcoDim.Lib.StochApprox.SpecDescentStep`. The step bound
multiplies the one-step bound of ROUND by `μ (k + t₀)` and uses `β_Φ / (μ (k + t₀)) ≤ 1/2`, which follows from
`t₀ ≥ 2 β_Φ / μ`; the start is the ceiling of `2 (β + μ)/μ`; the steps of a round sum to a logarithm through
`sum_inv_add_le_log`.
-/

public section

namespace BcoDim.Lib

/-- The step bound with the reciprocal `τ` of `a = μ (k + t₀)` kept as a variable: multiplied by `a`, the bound reads
`Q a ≤ μ (k - 1 + t₀) D - 2 (1 - β_Φ τ) P + τ σ²`, and `β_Φ τ ≤ 1/2` turns `-2 (1 - β_Φ τ) P` into at most `-P`. -/
private lemma step_real_abstract (μ βΦ σ2 D P Q k t0 a τ : ℝ) (ha : a = μ * (k + t0)) (hpos : 0 < a)
    (hτa : a * τ = 1) (hτ : βΦ * τ ≤ 1 / 2) (hP : 0 ≤ P)
    (h : Q ≤ (1 - μ * τ) * D - 2 * τ * (1 - βΦ * τ) * P + τ ^ 2 * σ2) :
    Q * a + P ≤ D * (μ * (k - 1 + t0)) + τ * σ2 := by
  have key : a * Q ≤ a * ((1 - μ * τ) * D - 2 * τ * (1 - βΦ * τ) * P + τ ^ 2 * σ2) :=
    mul_le_mul_of_nonneg_left h hpos.le
  have e : a * ((1 - μ * τ) * D - 2 * τ * (1 - βΦ * τ) * P + τ ^ 2 * σ2)
      = D * (μ * (k - 1 + t0)) - 2 * (1 - βΦ * τ) * P + τ * σ2 := by
    linear_combination D * ha + (-μ * D - 2 * P + 2 * βΦ * τ * P + τ * σ2) * hτa
  have hfin : 0 ≤ (1 - 2 * (βΦ * τ)) * P := mul_nonneg (by linarith) hP
  rw [e] at key
  linarith

/-- The arithmetic of one step of a round: from ROUND's bound `Q ≤ (1 - μ τ) D - 2 τ (1 - β_Φ τ) P + τ² σ²` with
`τ = 1/(μ (k + t₀))`, `t₀ ≥ 2 β_Φ/μ`, `k ≥ 1` and `P ≥ 0`, the claim `Q/τ + P ≤ D/τ_{k-1} + τ σ²` follows. -/
theorem step_real_le : StepRealSpec := by
  intro μ βΦ σ2 D P Q t0 k hμ hβ ht0 hk hP h
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hμt0 : 2 * βΦ ≤ (t0 : ℝ) * μ := (div_le_iff₀ hμ).1 ht0
  have h1 : 0 ≤ μ * ((k : ℝ) - 1) := mul_nonneg hμ.le (by linarith)
  have hpos : 0 < μ * ((k : ℝ) + t0) := by nlinarith
  have hkey : 2 * βΦ ≤ μ * ((k : ℝ) + t0) := by nlinarith
  have hτa : μ * ((k : ℝ) + t0) * (1 / (μ * ((k : ℝ) + t0))) = 1 := mul_one_div_cancel hpos.ne'
  have hτ : βΦ * (1 / (μ * ((k : ℝ) + t0))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ hpos]
    linarith
  exact step_real_abstract μ βΦ σ2 D P Q k t0 (μ * ((k : ℝ) + t0)) (1 / (μ * ((k : ℝ) + t0))) rfl hpos hτa hτ hP h

/-- The start of a round: `t₀ = ⌈2 (β + μ)/μ⌉` is at least `2 (β + μ)/μ` and at least `1`, and `μ t₀ ≤ 2 β + 3 μ`
(the ceiling is less than the argument plus one). -/
theorem start_real : StartRealSpec := by
  intro β μ hβ hμ
  have hμne : μ ≠ 0 := hμ.ne'
  have hxμ : μ * (2 * (β + μ) / μ) = 2 * (β + μ) := by
    field_simp
  have hx2 : 2 ≤ 2 * (β + μ) / μ := by
    rw [le_div_iff₀ hμ]
    linarith
  have hx0 : 0 ≤ 2 * (β + μ) / μ := by linarith
  have hle : 2 * (β + μ) / μ ≤ (⌈2 * (β + μ) / μ⌉₊ : ℝ) := Nat.le_ceil _
  have hlt : (⌈2 * (β + μ) / μ⌉₊ : ℝ) < 2 * (β + μ) / μ + 1 := Nat.ceil_lt_add_one hx0
  refine ⟨hle, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (⌈2 * (β + μ) / μ⌉₊ : ℝ) := by linarith
    exact_mod_cast h1
  · have h2 : μ * (⌈2 * (β + μ) / μ⌉₊ : ℝ) ≤ μ * (2 * (β + μ) / μ + 1) :=
      mul_le_mul_of_nonneg_left hlt.le hμ.le
    have h3 : μ * (2 * (β + μ) / μ + 1) = 2 * β + 3 * μ := by
      rw [mul_add, hxμ]
      ring
    linarith

/-- The steps of a round summed: `∑_{l=1}^{T} 1/(μ (l + t₀)) ≤ log(1 + T)/μ` for `t₀ ≥ 1`: the factor `1/μ` comes out
of the sum, and `∑ 1/(l + t₀) ≤ log(1 + T/t₀) ≤ log(1 + T)` by `sum_inv_add_le_log` and `T/t₀ ≤ T`. -/
theorem step_sum_le_log : StepSumSpec := by
  intro μ t0 T hμ ht0
  have ht0' : (0 : ℝ) < t0 := by exact_mod_cast (show 0 < t0 by omega)
  have ht1 : (1 : ℝ) ≤ t0 := by exact_mod_cast ht0
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have e : ∀ l : ℕ, 1 / (μ * ((l : ℝ) + t0)) = (1 / ((l : ℝ) + t0)) / μ := fun l => by
    rw [div_div, mul_comm]
  rw [Finset.sum_congr rfl (fun l _ => e l), ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hμ.le
  have hs := sum_inv_add_le_log T (t0 : ℝ) ht0'
  have hlog : Real.log (1 + (T : ℝ) / t0) ≤ Real.log (1 + T) := by
    apply Real.log_le_log
    · have : (0 : ℝ) ≤ (T : ℝ) / t0 := div_nonneg hT ht0'.le
      linarith
    · have := div_le_self hT ht1
      linarith
  linarith

end BcoDim.Lib
