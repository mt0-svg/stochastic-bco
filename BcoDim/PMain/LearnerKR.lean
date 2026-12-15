/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# the window of Proposition "The regime of the solve": the learner's scales

Proposition 6.4 (b) of the paper. With `R = c_R D₁/(C₀ d)^{1/2}` and `K = ⌈D₁/R⌉ = ⌈(C₀ d)^{1/2}/c_R⌉`, when
`(C₀ d)^{1/2} ≥ c_R` and `D₁ ≥ d`: `K ≤ 2 (C₀ d)^{1/2}/c_R`, `R ≥ c_R d^{1/2}/C₀^{1/2}`, `K²/R² ≤ 4 C₀²/c_R⁴` and
`K² ≤ 4 C₀ d/c_R²`.

Junk values: `C₀, d, c_R, D₁ > 0` are hypotheses, so every quotient and square root is a true one.
-/

@[expose] public section

namespace BcoDim.PMain

/-- The ratio `D₁/R` is `(C₀ d)^{1/2}/c_R`. -/
theorem learnerKR_ratio {C0 d cR D1 : ℝ} (hC0 : 0 < C0) (hd : 0 < d) (hcR : 0 < cR) (hD1 : 0 < D1) :
    D1 / (cR * D1 / Real.sqrt (C0 * d)) = Real.sqrt (C0 * d) / cR := by
  have hs : 0 < Real.sqrt (C0 * d) := Real.sqrt_pos.2 (mul_pos hC0 hd)
  field_simp

/-- `K = ⌈D₁/R⌉ ≤ 2 (C₀ d)^{1/2}/c_R` when `(C₀ d)^{1/2} ≥ c_R`. -/
theorem learnerKR_K_le {C0 d cR D1 : ℝ} (hC0 : 0 < C0) (hd : 0 < d) (hcR : 0 < cR) (hD1 : 0 < D1)
    (hx : cR ≤ Real.sqrt (C0 * d)) :
    (⌈D1 / (cR * D1 / Real.sqrt (C0 * d))⌉₊ : ℝ) ≤ 2 * (Real.sqrt (C0 * d) / cR) := by
  rw [learnerKR_ratio hC0 hd hcR hD1]
  have h1 : 1 ≤ Real.sqrt (C0 * d) / cR := (one_le_div hcR).2 hx
  have h2 := Nat.ceil_lt_add_one (zero_le_one.trans h1)
  linarith

/-- `K ≥ (C₀ d)^{1/2}/c_R`. -/
theorem learnerKR_le_K {C0 d cR D1 : ℝ} (hC0 : 0 < C0) (hd : 0 < d) (hcR : 0 < cR) (hD1 : 0 < D1) :
    Real.sqrt (C0 * d) / cR ≤ (⌈D1 / (cR * D1 / Real.sqrt (C0 * d))⌉₊ : ℝ) := by
  rw [learnerKR_ratio hC0 hd hcR hD1]
  exact Nat.le_ceil _

/-- `R ≥ c_R d^{1/2}/C₀^{1/2}` when `D₁ ≥ d`, in the squared form `R² ≥ c_R² d/C₀`. -/
theorem learnerKR_R_sq_ge {C0 d cR D1 : ℝ} (hC0 : 0 < C0) (hd : 0 < d) (hcR : 0 < cR) (hD1 : d ≤ D1) :
    cR ^ 2 * d / C0 ≤ (cR * D1 / Real.sqrt (C0 * d)) ^ 2 := by
  have hs : Real.sqrt (C0 * d) ^ 2 = C0 * d := Real.sq_sqrt (mul_pos hC0 hd).le
  rw [div_pow, mul_pow, hs, div_le_div_iff₀ hC0 (mul_pos hC0 hd)]
  have : d ^ 2 ≤ D1 ^ 2 := pow_le_pow_left₀ hd.le hD1 2
  nlinarith [mul_pos (pow_pos hcR 2) (mul_pos hC0 hd)]

/-- `K² ≤ 4 C₀ d/c_R²` when `(C₀ d)^{1/2} ≥ c_R`. -/
theorem learnerKR_K_sq_le {C0 d cR D1 : ℝ} (hC0 : 0 < C0) (hd : 0 < d) (hcR : 0 < cR) (hD1 : 0 < D1)
    (hx : cR ≤ Real.sqrt (C0 * d)) :
    (⌈D1 / (cR * D1 / Real.sqrt (C0 * d))⌉₊ : ℝ) ^ 2 ≤ 4 * C0 * d / cR ^ 2 := by
  have h := learnerKR_K_le hC0 hd hcR hD1 hx
  have h0 : (0 : ℝ) ≤ ⌈D1 / (cR * D1 / Real.sqrt (C0 * d))⌉₊ := Nat.cast_nonneg _
  have hs : Real.sqrt (C0 * d) ^ 2 = C0 * d := Real.sq_sqrt (mul_pos hC0 hd).le
  calc (⌈D1 / (cR * D1 / Real.sqrt (C0 * d))⌉₊ : ℝ) ^ 2 ≤ (2 * (Real.sqrt (C0 * d) / cR)) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = 4 * C0 * d / cR ^ 2 := by rw [mul_pow, div_pow, hs]; ring

/-- `K²/R² ≤ 4 C₀²/c_R⁴`, in the form `K² ≤ (4 C₀²/c_R⁴) R²`, when `(C₀ d)^{1/2} ≥ c_R` and `D₁ ≥ d`. -/
theorem learnerKR_K_sq_le_R_sq {C0 d cR D1 : ℝ} (hC0 : 0 < C0) (hd : 0 < d) (hcR : 0 < cR) (hD1 : d ≤ D1)
    (hx : cR ≤ Real.sqrt (C0 * d)) :
    (⌈D1 / (cR * D1 / Real.sqrt (C0 * d))⌉₊ : ℝ) ^ 2 ≤
      4 * C0 ^ 2 / cR ^ 4 * (cR * D1 / Real.sqrt (C0 * d)) ^ 2 := by
  have hK := learnerKR_K_sq_le hC0 hd hcR (hd.trans_le hD1) hx
  have hR := learnerKR_R_sq_ge hC0 hd hcR hD1
  have hc : 0 ≤ 4 * C0 ^ 2 / cR ^ 4 := by positivity
  calc (⌈D1 / (cR * D1 / Real.sqrt (C0 * d))⌉₊ : ℝ) ^ 2 ≤ 4 * C0 * d / cR ^ 2 := hK
    _ = 4 * C0 ^ 2 / cR ^ 4 * (cR ^ 2 * d / C0) := by field_simp
    _ ≤ 4 * C0 ^ 2 / cR ^ 4 * (cR * D1 / Real.sqrt (C0 * d)) ^ 2 := mul_le_mul_of_nonneg_left hR hc

end BcoDim.PMain
