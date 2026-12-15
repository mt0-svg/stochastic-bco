/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The solve's regime: logarithms and levels

Real-variable lemmas for Proposition "The regime of the solve" (Proposition 6.4 (a) of the paper): bounds on `log`, on the levels
`j₁ = ⌈2 log₂ u⌉₊` and `j₀ = ⌈log₂(2 (1 + 6 j₁) u)⌉₊` with `u = K/c` (Sec. 3 (a)), on the products `ε L` and
`ε L²` with `L = log(A/ε) + 1` (Sec. 3 (c)), and on the exponent `ℓ = max(2, ⌈log₂ H₁⌉₊ + 1)`.

Junk values: every logarithm is read at a positive argument fixed by the hypotheses.
-/

@[expose] public section

namespace BcoDim.PMain.SolveRegimeAux

open Real

theorem log_two_ge_half : (1 : ℝ) / 2 ≤ log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  linarith

theorem log_two_le_one : log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- `log (2^k) ≤ k`. -/
theorem log_two_pow_le (k : ℕ) : log ((2 : ℝ) ^ k) ≤ k := by
  rw [Real.log_pow]
  have := log_two_le_one
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- `log x ≤ k` when `0 < x ≤ 2^k`. -/
theorem log_le_of_le_two_pow {x : ℝ} (k : ℕ) (hx : 0 < x) (hk : x ≤ 2 ^ k) : log x ≤ k :=
  (Real.log_le_log hx hk).trans (log_two_pow_le k)

/-- `log u ≤ u/N + log N`. -/
theorem log_le_div_add_log {u N : ℝ} (hu : 0 < u) (hN : 0 < N) : log u ≤ u / N + log N := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hN)
  rw [Real.log_div hu.ne' hN.ne'] at h
  linarith

/-- `(log y)² ≤ 4 y` for `y ≥ 1`. -/
theorem log_sq_le {y : ℝ} (hy : 1 ≤ y) : log y ^ 2 ≤ 4 * y := by
  have hy0 : 0 ≤ y := by linarith
  have h1 : log √y ≤ √y - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
  rw [Real.log_sqrt hy0] at h1
  have hl : 0 ≤ log y := Real.log_nonneg hy
  have h2 : log y ≤ 2 * √y := by linarith
  calc log y ^ 2 ≤ (2 * √y) ^ 2 := pow_le_pow_left₀ hl h2 2
    _ = 4 * y := by rw [mul_pow, Real.sq_sqrt hy0]; norm_num

theorem log_div_eq {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) : log (A / ε) = log A + log (1 / ε) := by
  rw [div_eq_mul_one_div A ε, Real.log_mul hA.ne' (one_div_pos.2 hε).ne']

/-- `ε (log(A/ε) + 1)² ≤ 2 (log A + 1)² + 8` for `0 < ε ≤ 1 ≤ A`. -/
theorem eps_mul_Lg_sq_le {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ε * (log (A / ε) + 1) ^ 2 ≤ 2 * (log A + 1) ^ 2 + 8 := by
  have hA0 : 0 < A := by linarith
  have hy : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have hl := log_sq_le hy
  have hε4 : ε * log (1 / ε) ^ 2 ≤ 4 := by
    calc ε * log (1 / ε) ^ 2 ≤ ε * (4 * (1 / ε)) := mul_le_mul_of_nonneg_left hl hε.le
      _ = 4 := by field_simp
  have hsq : (log A + 1 + log (1 / ε)) ^ 2 ≤ 2 * (log A + 1) ^ 2 + 2 * log (1 / ε) ^ 2 := by
    nlinarith [sq_nonneg (log A + 1 - log (1 / ε))]
  have hlA : 0 ≤ (log A + 1) ^ 2 := sq_nonneg _
  rw [log_div_eq hA0 hε]
  calc ε * (log A + log (1 / ε) + 1) ^ 2 = ε * (log A + 1 + log (1 / ε)) ^ 2 := by ring
    _ ≤ ε * (2 * (log A + 1) ^ 2 + 2 * log (1 / ε) ^ 2) := mul_le_mul_of_nonneg_left hsq hε.le
    _ = ε * (2 * (log A + 1) ^ 2) + 2 * (ε * log (1 / ε) ^ 2) := by ring
    _ ≤ 1 * (2 * (log A + 1) ^ 2) + 2 * 4 := by
        have := mul_le_mul_of_nonneg_right hε1 (by positivity : (0 : ℝ) ≤ 2 * (log A + 1) ^ 2)
        linarith
    _ = 2 * (log A + 1) ^ 2 + 8 := by ring

/-- `ε (log(A/ε) + 1) ≤ log A + 2` for `0 < ε ≤ 1 ≤ A`. -/
theorem eps_mul_Lg_le {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ε * (log (A / ε) + 1) ≤ log A + 2 := by
  have hA0 : 0 < A := by linarith
  have h1 : log (1 / ε) ≤ 1 / ε - 1 := Real.log_le_sub_one_of_pos (one_div_pos.2 hε)
  have h2 : ε * log (1 / ε) ≤ 1 := by
    calc ε * log (1 / ε) ≤ ε * (1 / ε - 1) := mul_le_mul_of_nonneg_left h1 hε.le
      _ = 1 - ε := by field_simp
      _ ≤ 1 := by linarith
  have hlA : 0 ≤ log A := Real.log_nonneg hA
  have h3 : ε * log A ≤ log A := mul_le_of_le_one_left hlA hε1
  rw [log_div_eq hA0 hε]
  nlinarith

/-- `1 ≤ log(A/ε) + 1` for `0 < ε ≤ 1 ≤ A`. -/
theorem one_le_Lg {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) (hε1 : ε ≤ 1) : 1 ≤ log (A / ε) + 1 := by
  have : 1 ≤ A / ε := by rw [le_div_iff₀ hε]; nlinarith
  have := Real.log_nonneg this
  linarith

/-- `log(A/ε) + 1` is antitone in `ε`. -/
theorem Lg_anti {A ε ε' : ℝ} (hA : 0 < A) (hε' : 0 < ε') (h : ε' ≤ ε) :
    log (A / ε) + 1 ≤ log (A / ε') + 1 := by
  have hε : 0 < ε := hε'.trans_le h
  have := Real.log_le_log (div_pos hA hε) (div_le_div_of_nonneg_left hA.le hε' h)
  linarith

/-- `2^x ≤ 2^n` as real powers, for `x ≤ n`. -/
theorem two_rpow_le_pow {x : ℝ} {n : ℕ} (h : x ≤ n) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ n := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- `2^n ≤ 2^x` as real powers, for `n ≤ x`. -/
theorem two_pow_le_rpow {x : ℝ} {n : ℕ} (h : (n : ℝ) ≤ x) : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ x := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- The levels of the solve (Proposition 6.4 (a) of the paper (a)): with `u = K/c ≥ 2^20`,
`j₁ = ⌈2 log₂ u⌉₊` and `j₀ = ⌈log₂(2 (1 + 6 j₁) u)⌉₊`, `j₀ < j₁`, `2^{j₀} ≥ 2 (1 + 6 j₁) u` and
`2^{j₁} ≤ 2 u²`. -/
theorem levels {K c : ℝ} (hu : 2 ^ 20 ≤ K / c) {j1 j0 : ℕ}
    (hj1 : j1 = ⌈2 * logb 2 (K / c)⌉₊) (hj0 : j0 = ⌈logb 2 (2 * (1 + 6 * (j1 : ℝ)) * K / c)⌉₊) :
    j0 < j1 ∧ 2 * (1 + 6 * (j1 : ℝ)) * (K / c) ≤ 2 ^ j0 ∧ (2 : ℝ) ^ j1 ≤ 2 * (K / c) ^ 2 := by
  set u := K / c with hu_def
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hu1 : 1 ≤ u := le_trans (by norm_num) hu
  have hx0 : 0 ≤ logb 2 u := Real.logb_nonneg (by norm_num) hu1
  have h2x : (2 : ℝ) ^ logb 2 u = u := Real.rpow_logb (by norm_num) (by norm_num) hu0
  have hl2 := log_two_ge_half
  have hl2' : 0 < log 2 := by linarith
  -- j₁ < 2 log₂ u + 1 and 2 log₂ u ≤ j₁
  have hj1lt : (j1 : ℝ) < 2 * logb 2 u + 1 := by
    rw [hj1]; exact Nat.ceil_lt_add_one (by positivity)
  have hj1ge : 2 * logb 2 u ≤ (j1 : ℝ) := by rw [hj1]; exact Nat.le_ceil _
  -- 2^{j₁} ≤ 2 u²
  have hpow1 : (2 : ℝ) ^ j1 ≤ 2 * u ^ 2 := by
    have h := two_pow_le_rpow (x := 2 * logb 2 u + 1) (n := j1) hj1lt.le
    have e : (2 : ℝ) ^ (2 * logb 2 u + 1) = 2 * u ^ 2 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, show 2 * logb 2 u = logb 2 u + logb 2 u by ring,
        Real.rpow_add (by norm_num), h2x]
      ring
    rw [e] at h
    exact h
  -- log₂ u ≤ 2 log u
  have hlogb : logb 2 u ≤ 2 * log u := by
    rw [Real.logb]
    have hlu : 0 ≤ log u := Real.log_nonneg hu1
    rw [div_le_iff₀ hl2']
    nlinarith
  -- log u ≤ u / 2^20 + 20
  have hlogu : log u ≤ u / 2 ^ 20 + 20 := by
    have h := log_le_div_add_log hu0 (by norm_num : (0 : ℝ) < 2 ^ 20)
    have h20 : log ((2 : ℝ) ^ 20) ≤ 20 := by exact_mod_cast log_two_pow_le 20
    exact h.trans (add_le_add le_rfl h20)
  -- 4 (1 + 6 j₁) ≤ u
  have hJ : 4 * (1 + 6 * (j1 : ℝ)) ≤ u := by nlinarith
  set y := 2 * (1 + 6 * (j1 : ℝ)) * u with hy_def
  have hy1 : 1 ≤ y := by
    have : (0 : ℝ) ≤ j1 := Nat.cast_nonneg j1
    rw [hy_def]; nlinarith
  have hy0 : 0 < y := by linarith
  have hj0' : j0 = ⌈logb 2 y⌉₊ := by
    rw [hj0, hy_def, hu_def, mul_div_assoc]
  have hyb0 : 0 ≤ logb 2 y := Real.logb_nonneg (by norm_num) hy1
  have h2y : (2 : ℝ) ^ logb 2 y = y := Real.rpow_logb (by norm_num) (by norm_num) hy0
  refine ⟨?_, ?_, hpow1⟩
  · -- log₂ y + 1 ≤ 2 log₂ u
    have hle : logb 2 y + 1 ≤ 2 * logb 2 u := by
      have h4 : (2 : ℝ) ^ (logb 2 y + 1) ≤ (2 : ℝ) ^ (2 * logb 2 u) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, h2y,
          show 2 * logb 2 u = logb 2 u + logb 2 u by ring, Real.rpow_add (by norm_num), h2x, hy_def]
        nlinarith
      exact (Real.rpow_le_rpow_left_iff (by norm_num)).1 h4
    have hj0lt : (j0 : ℝ) < logb 2 y + 1 := by rw [hj0']; exact Nat.ceil_lt_add_one hyb0
    exact_mod_cast (show (j0 : ℝ) < j1 by linarith)
  · have hle : logb 2 y ≤ (j0 : ℝ) := by rw [hj0']; exact Nat.le_ceil _
    calc y = (2 : ℝ) ^ logb 2 y := h2y.symm
      _ ≤ (2 : ℝ) ^ j0 := two_rpow_le_pow hle

/-- The exponent `ℓ = max(2, ⌈log₂ H₁⌉₊ + 1)`: `2 ≤ ℓ ≤ 2 log H₁ + 2` for `H₁ ≥ 1`. -/
theorem ell_bounds {H1 : ℝ} {ell : ℕ} (hell : ell = max 2 (⌈logb 2 H1⌉₊ + 1)) (hH1 : 1 ≤ H1) :
    2 ≤ (ell : ℝ) ∧ (ell : ℝ) ≤ 2 * log H1 + 2 := by
  have hb0 : 0 ≤ logb 2 H1 := Real.logb_nonneg (by norm_num) hH1
  have hlH : 0 ≤ log H1 := Real.log_nonneg hH1
  have hl2 := log_two_ge_half
  have hb : logb 2 H1 ≤ 2 * log H1 := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have hc := Nat.ceil_lt_add_one hb0
  subst hell
  constructor
  · exact_mod_cast le_max_left 2 _
  · rw [Nat.cast_max]
    push_cast
    apply max_le <;> linarith

end BcoDim.PMain.SolveRegimeAux
