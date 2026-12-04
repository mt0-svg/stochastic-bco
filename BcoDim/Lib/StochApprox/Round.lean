/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecDescent
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Lemma

/-!
# Lemma F.3 of the paper (one step) and the summed round steps

`integral_norm_step_sub_sq_le` proves `RoundStepSpec`: expanding the square, integrating an estimate of the gradient
with mean `g x` and variance at most `σ2`, then using the strong convexity at `(x, xs)` and the smoothness at
`(x, x - g x / βΦ)` with the minimality of `Φ xs` gives the one-step bound. `sum_inv_add_le_log` proves
`SumInvLogSpec` by telescoping `1 / (t + t0) ≤ log (t + t0) - log (t - 1 + t0)`.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

private lemma round_inv_le_log (t t0 : ℝ) (ht : 1 ≤ t) (ht0 : 0 < t0) :
    1 / (t + t0) ≤ Real.log (t + t0) - Real.log (t - 1 + t0) := by
  have ha : 0 < t - 1 + t0 := by linarith
  have hb : 0 < t + t0 := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  have h2 : (t - 1 + t0) / (t + t0) + 1 / (t + t0) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hb.ne']
    ring
  linarith

private lemma round_sum_inv_le (t0 : ℝ) (ht0 : 0 < t0) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, 1 / ((t : ℝ) + t0) ≤ Real.log ((T : ℝ) + t0) - Real.log t0 := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hk := round_inv_le_log ((n + 1 : ℕ) : ℝ) t0 (by push_cast; linarith) ht0
    have e : ((n + 1 : ℕ) : ℝ) - 1 + t0 = (n : ℝ) + t0 := by push_cast; ring
    rw [e] at hk
    push_cast at hk ⊢
    linarith

private lemma round_sq_step {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x xs γ : E) (τ : ℝ) :
    ‖x - τ • γ - xs‖ ^ 2 = ‖x - xs‖ ^ 2 - 2 * τ * ⟪γ, x - xs⟫ + τ ^ 2 * ‖γ‖ ^ 2 := by
  rw [sub_right_comm x (τ • γ) xs, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, real_inner_comm (x - xs) γ]
  ring

private lemma round_grad_sq_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : E → ℝ) (g : E → E)
    (βΦ : ℝ) (hβ : 0 < βΦ) (hS : ∀ y z, Φ z ≤ Φ y + ⟪g y, z - y⟫ + βΦ / 2 * ‖z - y‖ ^ 2) (x xs : E)
    (hmin : ∀ y, Φ xs ≤ Φ y) : ‖g x‖ ^ 2 ≤ 2 * βΦ * (Φ x - Φ xs) := by
  have h := hS x (x - βΦ⁻¹ • g x)
  have hz : x - βΦ⁻¹ • g x - x = -(βΦ⁻¹ • g x) := sub_sub_cancel_left _ _
  rw [hz, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ)] at h
  have hm := hmin (x - βΦ⁻¹ • g x)
  have hc : βΦ * βΦ⁻¹ = 1 := mul_inv_cancel₀ hβ.ne'
  have e : βΦ / 2 * (βΦ⁻¹ * ‖g x‖) ^ 2 = βΦ⁻¹ * ‖g x‖ ^ 2 / 2 := by
    calc βΦ / 2 * (βΦ⁻¹ * ‖g x‖) ^ 2 = (βΦ * βΦ⁻¹) * (βΦ⁻¹ * ‖g x‖ ^ 2) / 2 := by ring
      _ = βΦ⁻¹ * ‖g x‖ ^ 2 / 2 := by rw [hc, one_mul]
  have hkey : βΦ⁻¹ * ‖g x‖ ^ 2 ≤ 2 * (Φ x - Φ xs) := by linarith
  calc ‖g x‖ ^ 2 = βΦ * (βΦ⁻¹ * ‖g x‖ ^ 2) := by rw [← mul_assoc, hc, one_mul]
    _ ≤ βΦ * (2 * (Φ x - Φ xs)) := mul_le_mul_of_nonneg_left hkey hβ.le
    _ = 2 * βΦ * (Φ x - Φ xs) := by ring

private lemma round_integral_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (ρ : Measure E) (hid : Integrable (fun γ : E => γ) ρ) (d : E) :
    ∫ γ, ⟪γ, d⟫ ∂ρ = ⟪∫ γ, γ ∂ρ, d⟫ := by
  have hfun : (fun γ : E => ⟪γ, d⟫) = fun γ => ⟪d, γ⟫ := funext fun γ => real_inner_comm d γ
  rw [hfun, integral_inner hid d]
  exact real_inner_comm _ _

private lemma round_integral_norm_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (ρ : Measure E) [IsProbabilityMeasure ρ]
    (hsq : Integrable (fun γ : E => ‖γ‖ ^ 2) ρ) (hid : Integrable (fun γ : E => γ) ρ) (G : E)
    (hG : ∫ γ, γ ∂ρ = G) : ∫ γ, ‖γ - G‖ ^ 2 ∂ρ = ∫ γ, ‖γ‖ ^ 2 ∂ρ - ‖G‖ ^ 2 := by
  have hI : Integrable (fun γ : E => ⟪γ, G⟫) ρ := hid.inner_const G
  have hpt : (fun γ : E => ‖γ - G‖ ^ 2) = fun γ => ‖γ‖ ^ 2 - 2 * ⟪γ, G⟫ + ‖G‖ ^ 2 :=
    funext fun γ => norm_sub_sq_real γ G
  have e1 : ∫ γ, (‖γ‖ ^ 2 - 2 * ⟪γ, G⟫ + ‖G‖ ^ 2) ∂ρ
      = ∫ γ, (‖γ‖ ^ 2 - 2 * ⟪γ, G⟫) ∂ρ + ∫ γ, ‖G‖ ^ 2 ∂ρ :=
    integral_add (hsq.sub (hI.const_mul 2)) (integrable_const _)
  have e2 : ∫ γ, (‖γ‖ ^ 2 - 2 * ⟪γ, G⟫) ∂ρ = ∫ γ, ‖γ‖ ^ 2 ∂ρ - ∫ γ, 2 * ⟪γ, G⟫ ∂ρ :=
    integral_sub hsq (hI.const_mul 2)
  have e3 : ∫ γ, 2 * ⟪γ, G⟫ ∂ρ = 2 * ∫ γ, ⟪γ, G⟫ ∂ρ := integral_const_mul (2 : ℝ) (fun γ : E => ⟪γ, G⟫)
  have e4 : ∫ γ, ‖G‖ ^ 2 ∂ρ = ‖G‖ ^ 2 := by simp
  have e5 : ∫ γ, ⟪γ, G⟫ ∂ρ = ‖G‖ ^ 2 := by
    rw [round_integral_inner ρ hid G, hG, real_inner_self_eq_norm_sq]
  rw [hpt, e1, e2, e3, e4, e5]
  ring

/-- Lemma F.3 of the paper, one step: the expected squared distance to the minimiser after a step `τ` along an estimate
of mean `g x` and variance at most `σ2`, from the strong convexity and smoothness of `Φ` and the minimality of `Φ xs`.
-/
theorem integral_norm_step_sub_sq_le : RoundStepSpec := by
  intro E _ _ _ _ _ Φ g μ βΦ τ σ2 x xs ρ _ hμ hβ hτ hSC hSM hmin hL hmean hvar
  have hid : Integrable (fun γ : E => γ) ρ := hL.integrable one_le_two
  have hsq : Integrable (fun γ : E => ‖γ‖ ^ 2) ρ :=
    (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).1 hL
  have hI : Integrable (fun γ : E => ⟪γ, x - xs⟫) ρ := hid.inner_const (x - xs)
  have hpt : (fun γ : E => ‖x - τ • γ - xs‖ ^ 2)
      = fun γ => ‖x - xs‖ ^ 2 - 2 * τ * ⟪γ, x - xs⟫ + τ ^ 2 * ‖γ‖ ^ 2 :=
    funext fun γ => round_sq_step x xs γ τ
  have hA : Integrable (fun γ : E => ‖x - xs‖ ^ 2 - 2 * τ * ⟪γ, x - xs⟫) ρ :=
    (integrable_const _).sub (hI.const_mul (2 * τ))
  have hC : Integrable (fun γ : E => τ ^ 2 * ‖γ‖ ^ 2) ρ := hsq.const_mul (τ ^ 2)
  have hint : Integrable (fun γ : E => ‖x - τ • γ - xs‖ ^ 2) ρ := by
    rw [hpt]
    exact hA.add hC
  refine ⟨hint, ?_⟩
  have hdec : ∫ γ, ‖x - τ • γ - xs‖ ^ 2 ∂ρ
      = ‖x - xs‖ ^ 2 - 2 * τ * ∫ γ, ⟪γ, x - xs⟫ ∂ρ + τ ^ 2 * ∫ γ, ‖γ‖ ^ 2 ∂ρ := by
    rw [hpt, integral_add hA hC, integral_sub (integrable_const _) (hI.const_mul (2 * τ)),
      integral_const_mul (2 * τ), integral_const_mul (τ ^ 2), integral_const, probReal_univ, one_smul]
  have hinner : ∫ γ, ⟪γ, x - xs⟫ ∂ρ = ⟪g x, x - xs⟫ := by
    rw [round_integral_inner ρ hid (x - xs), hmean]
  have hsecond : ∫ γ, ‖γ‖ ^ 2 ∂ρ ≤ ‖g x‖ ^ 2 + σ2 := by
    have h := round_integral_norm_sq ρ hsq hid (g x) hmean
    linarith
  have hgrad : ‖g x‖ ^ 2 ≤ 2 * βΦ * (Φ x - Φ xs) := round_grad_sq_le Φ g βΦ hβ hSM x xs hmin
  have hlow : Φ x - Φ xs + μ / 2 * ‖x - xs‖ ^ 2 ≤ ⟪g x, x - xs⟫ := by
    have h := hSC x xs
    have e : ⟪g x, xs - x⟫ = -⟪g x, x - xs⟫ := by rw [← inner_neg_right, neg_sub]
    have e2 : ‖xs - x‖ = ‖x - xs‖ := norm_sub_rev xs x
    rw [e, e2] at h
    linarith
  have h1 : τ * (Φ x - Φ xs + μ / 2 * ‖x - xs‖ ^ 2) ≤ τ * ⟪g x, x - xs⟫ :=
    mul_le_mul_of_nonneg_left hlow hτ
  have h2 : τ ^ 2 * ‖g x‖ ^ 2 ≤ τ ^ 2 * (2 * βΦ * (Φ x - Φ xs)) :=
    mul_le_mul_of_nonneg_left hgrad (sq_nonneg τ)
  have h3 : τ ^ 2 * ∫ γ, ‖γ‖ ^ 2 ∂ρ ≤ τ ^ 2 * (‖g x‖ ^ 2 + σ2) :=
    mul_le_mul_of_nonneg_left hsecond (sq_nonneg τ)
  rw [hdec, hinner]
  linarith [h1, h2, h3]

/-- The steps of a round summed: `∑_{t=1}^{T} 1/(t + t₀) ≤ log(1 + T/t₀)` for `t₀ > 0`. -/
theorem sum_inv_add_le_log : SumInvLogSpec := by
  intro T t0 ht0
  have h := round_sum_inv_le t0 ht0 T
  have hp : (0 : ℝ) < (T : ℝ) + t0 := by
    have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    linarith
  have e : 1 + (T : ℝ) / t0 = ((T : ℝ) + t0) / t0 := by
    rw [add_div, div_self ht0.ne']
    ring
  rw [e, Real.log_div hp.ne' ht0.ne']
  exact h

end BcoDim.Lib
