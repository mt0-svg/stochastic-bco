/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Asymp
public import BcoDim.Learner.Ranges

@[expose] public section

/-!
# The rows of the bill against `n^{26/9} log^s(2n/G)`

Each row of the bill is compared with `n^{26/9} L^s`, `L = log(2n/G)`, through `ℓ = log(n/G) ≤ L` and `L ≥ log 2` on
the range: a row at most `K n^{26/9} ℓ^t` with `t ≤ s` is at most `(K/(log 2)^s) n^{26/9} L^s`
(`row_le_of_top`); a row at most `K n^α ℓ^j` with `α + j c₁ < 26/9` is at most `n^{26/9}`, hence at most
`(1/(log 2)^s) n^{26/9} L^s`, at every large `n` (`eventually_row_le_of_low`).
-/

open Real

namespace BcoDim.Main

/-- `ℓ = log(n/G) ≤ log(2n/G)` for `G > 0`, `n ≥ 1`. -/
theorem log_div_le_log_two_mul_div {n : ℕ} {G : ℝ} (hn : 1 ≤ n) (hG : 0 < G) :
    log (n / G) ≤ log (2 * n / G) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply Real.log_le_log (by positivity)
  rw [mul_div_assoc]
  linarith [show (0 : ℝ) < n / G by positivity]

/-- A row at the top power of `n`: `X ≤ K n^{26/9} ℓ^t` with `t ≤ s`, `K ≥ 0` gives
`X ≤ (K/(log 2)^s) n^{26/9} L^s`. -/
theorem row_le_of_top {n : ℕ} {G X K : ℝ} {t s : ℕ} (hn : 1 ≤ n) (hG : 0 < G) (hG1 : G ≤ 1) (hK : 0 ≤ K)
    (hts : t ≤ s) (hX : X ≤ K * (n : ℝ) ^ (26 / 9 : ℝ) * log (n / G) ^ t) :
    X ≤ K / log 2 ^ s * (n : ℝ) ^ (26 / 9 : ℝ) * log (2 * n / G) ^ s := by
  have hL2 := log_two_le_log_ratio hn hG hG1
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hℓ0 : 0 ≤ log (n / G) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hG, one_mul]
    exact hG1.trans (by exact_mod_cast hn)
  have hℓ : log (n / G) ^ t ≤ log (2 * n / G) ^ t :=
    pow_le_pow_left₀ hℓ0 (log_div_le_log_two_mul_div hn hG) t
  have hP := pow_le_pow_div_log_two hL2 hts
  have hN : 0 ≤ K * (n : ℝ) ^ (26 / 9 : ℝ) := by positivity
  calc X ≤ K * (n : ℝ) ^ (26 / 9 : ℝ) * log (n / G) ^ t := hX
    _ ≤ K * (n : ℝ) ^ (26 / 9 : ℝ) * (log (2 * n / G) ^ s / log 2 ^ s) :=
        mul_le_mul_of_nonneg_left (hℓ.trans hP) hN
    _ = K / log 2 ^ s * (n : ℝ) ^ (26 / 9 : ℝ) * log (2 * n / G) ^ s := by
        field_simp

/-- A row below the top power: eventually at most `(1/(log 2)^s) n^{26/9} L^s`. -/
theorem eventually_row_le_of_low {I : Inputs} (hc1 : 0 < I.c1) (hg : 0 ≤ (I.E.g : ℝ)) (K α : ℝ) (j s : ℕ)
    (hlt : α + j * I.c1 < 26 / 9) :
    I.Eventually fun P => K * (P.n : ℝ) ^ α * log (P.n / P.G) ^ j ≤
      1 / log 2 ^ s * (P.n : ℝ) ^ (26 / 9 : ℝ) * log (2 * P.n / P.G) ^ s := by
  obtain ⟨n0, h0⟩ := Inputs.eventually_polylog_le (I := I) hc1 hg K α (26 / 9) j hlt
  refine ⟨max n0 1, fun n hn G hG => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  refine (h0 n (le_trans (le_max_left _ _) hn) G hG).trans ?_
  have hG0 := hG.G_pos
  have hG1 := hG.G_le_one hg hn1
  have hL2 := log_two_le_log_ratio hn1 hG0 hG1
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hpow : log 2 ^ s ≤ log (2 * n / G) ^ s := pow_le_pow_left₀ h2.le hL2 s
  have hone : 1 ≤ log (2 * n / G) ^ s / log 2 ^ s := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact hpow
  have hN : 0 ≤ ((n : ℕ) : ℝ) ^ (26 / 9 : ℝ) := by positivity
  calc ((n : ℕ) : ℝ) ^ (26 / 9 : ℝ) ≤ ((n : ℕ) : ℝ) ^ (26 / 9 : ℝ) * (log (2 * n / G) ^ s / log 2 ^ s) :=
        le_mul_of_one_le_right hN hone
    _ = 1 / log 2 ^ s * ((n : ℕ) : ℝ) ^ (26 / 9 : ℝ) * log (2 * n / G) ^ s := by
        field_simp

end BcoDim.Main
