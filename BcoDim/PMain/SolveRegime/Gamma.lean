/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The solve's regime: the almost sure bound `Γ` against the second moment `V`

Proposition 6.4 (a) of the paper (b): `Γ² ≤ 44 t² V`, row by row against the terms of `V` (Lemma "Moments of the estimate" at `r_U = 1`), when
`t ≥ 1`, `B₁ ≤ 7 t^{1/2}`, `2 t ≤ d`, `Z ≥ 1` and `ℓ ≥ 1`; hence `Γ ≤ 7 t V^{1/2}`. Also `V ≥ 120 d R²/h²`.
The statements carry the expressions of `PSParams.Γ` and `PSParams.V` (BcoDim/Persp/Spec/Params.lean) on real
variables.

Junk values: the divisions are by `h`, `c_ρ`, `c_σ`, positive by hypothesis.
-/

@[expose] public section

namespace BcoDim.PMain.SolveRegimeAux

open Real

/-- `(a + b)² ≤ 2 a² + 2 b²`. -/
theorem add_sq_le_two (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- `(a + b + c)² ≤ 3 a² + 3 b² + 3 c²`. -/
theorem add3_sq_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

/-- Row 1 of `Γ²`: `(a + 2 w B₁ (√d + √(2t)))² ≤ 44 t² (2 a² + 120 d w²)`. -/
theorem gamma_row1 {a w B1 d t : ℝ} (hd : 2 * t ≤ d) (ht : 1 ≤ t) (hB1sq : B1 ^ 2 ≤ 49 * t) :
    (a + 2 * w * B1 * (√d + √(2 * t))) ^ 2 ≤ 44 * t ^ 2 * (2 * a ^ 2 + 120 * d * w ^ 2) := by
  have ht0 : 0 ≤ t := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hsd : √d ^ 2 = d := Real.sq_sqrt hd0
  have hs2t : √(2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by linarith)
  have hpq := add_sq_le_two (√d) (√(2 * t))
  rw [hsd, hs2t] at hpq
  have hB : B1 ^ 2 * (√d + √(2 * t)) ^ 2 ≤ 49 * t * (2 * d + 2 * (2 * t)) :=
    mul_le_mul hB1sq hpq (sq_nonneg _) (by positivity)
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have f1 : a ^ 2 ≤ t ^ 2 * a ^ 2 := by
    have := mul_le_mul_of_nonneg_right ht2 (sq_nonneg a); linarith
  have g1 : 0 ≤ w ^ 2 := sq_nonneg w
  have g2 : w ^ 2 * (B1 ^ 2 * (√d + √(2 * t)) ^ 2) ≤ w ^ 2 * (49 * t * (2 * d + 2 * (2 * t))) :=
    mul_le_mul_of_nonneg_left hB g1
  have g3 : t * w ^ 2 * (2 * d + 2 * (2 * t)) ≤ t * w ^ 2 * (4 * d) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have g4 : t * (d * w ^ 2) ≤ t ^ 2 * (d * w ^ 2) := by
    have : t ≤ t ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have g5 : 0 ≤ t ^ 2 * (d * w ^ 2) := by positivity
  calc (a + 2 * w * B1 * (√d + √(2 * t))) ^ 2
      ≤ 2 * a ^ 2 + 2 * (2 * w * B1 * (√d + √(2 * t))) ^ 2 := add_sq_le_two _ _
    _ = 2 * a ^ 2 + 8 * (w ^ 2 * (B1 ^ 2 * (√d + √(2 * t)) ^ 2)) := by ring
    _ ≤ 44 * t ^ 2 * (2 * a ^ 2 + 120 * d * w ^ 2) := by nlinarith

/-- Row 2 of `Γ²`: `(3 Δ₀ + 2 w K k B₁ √(2t))² ≤ 44 t² (18 Δ₀² + 120 K² w² k²)`. -/
theorem gamma_row2 {Δ0 w K k B1 t : ℝ} (ht : 1 ≤ t) (hB1sq : B1 ^ 2 ≤ 49 * t) :
    (3 * Δ0 + 2 * w * K * k * B1 * √(2 * t)) ^ 2 ≤
      44 * t ^ 2 * (18 * Δ0 ^ 2 + 120 * K ^ 2 * w ^ 2 * k ^ 2) := by
  have ht0 : 0 ≤ t := by linarith
  have hs2t : √(2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by linarith)
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have f1 : Δ0 ^ 2 ≤ t ^ 2 * Δ0 ^ 2 := by
    have := mul_le_mul_of_nonneg_right ht2 (sq_nonneg Δ0); linarith
  have g0 : 0 ≤ (w * K * k) ^ 2 := sq_nonneg _
  have g1 : (w * K * k) ^ 2 * B1 ^ 2 ≤ (w * K * k) ^ 2 * (49 * t) := mul_le_mul_of_nonneg_left hB1sq g0
  have g2 : 0 ≤ t ^ 2 * (w * K * k) ^ 2 := by positivity
  calc (3 * Δ0 + 2 * w * K * k * B1 * √(2 * t)) ^ 2
      ≤ 2 * (3 * Δ0) ^ 2 + 2 * (2 * w * K * k * B1 * √(2 * t)) ^ 2 := add_sq_le_two _ _
    _ = 18 * Δ0 ^ 2 + 16 * t * ((w * K * k) ^ 2 * B1 ^ 2) := by
        rw [show (2 * w * K * k * B1 * √(2 * t)) ^ 2 = 4 * ((w * K * k) ^ 2 * B1 ^ 2) * √(2 * t) ^ 2 by ring,
          hs2t]
        ring
    _ ≤ 18 * Δ0 ^ 2 + 16 * t * ((w * K * k) ^ 2 * (49 * t)) := by
        have := mul_le_mul_of_nonneg_left g1 (by positivity : (0 : ℝ) ≤ 16 * t)
        linarith
    _ ≤ 44 * t ^ 2 * (18 * Δ0 ^ 2 + 120 * K ^ 2 * w ^ 2 * k ^ 2) := by
        have e : 16 * t * ((w * K * k) ^ 2 * (49 * t)) = 784 * (t ^ 2 * (w * K * k) ^ 2) := by ring
        have e' : 44 * t ^ 2 * (18 * Δ0 ^ 2 + 120 * K ^ 2 * w ^ 2 * k ^ 2) =
            792 * (t ^ 2 * Δ0 ^ 2) + 5280 * (t ^ 2 * (w * K * k) ^ 2) := by ring
        rw [e, e']
        linarith [sq_nonneg Δ0]

/-- Row 3 of `Γ²`: `(Z + 3 + 6 H₁ + 2 w B₁ √(2t) C_K K)² ≤ 44 t² · 4 ((Z+1)² + (2+4H₁)² + 4 M² + 60 C_K² K² w²)`. -/
theorem gamma_row3 {Z H1 w B1 t CK K M : ℝ} (ht : 1 ≤ t) (hB1sq : B1 ^ 2 ≤ 49 * t) (hZ : 1 ≤ Z)
    (hH1 : 0 ≤ H1) :
    (Z + 3 + 6 * H1 + 2 * w * B1 * √(2 * t) * CK * K) ^ 2 ≤
      44 * t ^ 2 * (4 * ((Z + 1) ^ 2 + (2 + 4 * H1) ^ 2 + 4 * M ^ 2 + 60 * CK ^ 2 * K ^ 2 * w ^ 2)) := by
  have ht0 : 0 ≤ t := by linarith
  have hs2t : √(2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by linarith)
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have hA : (Z + 3) ^ 2 ≤ 4 * (Z + 1) ^ 2 := by nlinarith
  have hB : (6 * H1) ^ 2 ≤ 3 * (2 + 4 * H1) ^ 2 := by nlinarith
  have g0 : 0 ≤ (w * CK * K) ^ 2 := sq_nonneg _
  have g1 : (w * CK * K) ^ 2 * B1 ^ 2 ≤ (w * CK * K) ^ 2 * (49 * t) := mul_le_mul_of_nonneg_left hB1sq g0
  have hC : (2 * w * B1 * √(2 * t) * CK * K) ^ 2 ≤ 392 * (t ^ 2 * (w * CK * K) ^ 2) := by
    rw [show (2 * w * B1 * √(2 * t) * CK * K) ^ 2 = 4 * ((w * CK * K) ^ 2 * B1 ^ 2) * √(2 * t) ^ 2 by ring,
      hs2t]
    have := mul_le_mul_of_nonneg_left g1 (by positivity : (0 : ℝ) ≤ 8 * t)
    nlinarith
  have f1 : (Z + 1) ^ 2 ≤ t ^ 2 * (Z + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_right ht2 (sq_nonneg (Z + 1)); linarith
  have f2 : (2 + 4 * H1) ^ 2 ≤ t ^ 2 * (2 + 4 * H1) ^ 2 := by
    have := mul_le_mul_of_nonneg_right ht2 (sq_nonneg (2 + 4 * H1)); linarith
  have f3 : 0 ≤ t ^ 2 * M ^ 2 := by positivity
  have h3 := add3_sq_le (Z + 3) (6 * H1) (2 * w * B1 * √(2 * t) * CK * K)
  have e : 44 * t ^ 2 * (4 * ((Z + 1) ^ 2 + (2 + 4 * H1) ^ 2 + 4 * M ^ 2 + 60 * CK ^ 2 * K ^ 2 * w ^ 2)) =
      176 * (t ^ 2 * (Z + 1) ^ 2) + 176 * (t ^ 2 * (2 + 4 * H1) ^ 2) + 704 * (t ^ 2 * M ^ 2) +
        10560 * (t ^ 2 * (w * CK * K) ^ 2) := by ring
  rw [e]
  have g2 : 0 ≤ t ^ 2 * (w * CK * K) ^ 2 := by positivity
  linarith [sq_nonneg (Z + 1), sq_nonneg (2 + 4 * H1)]

/-- Row 4 of `Γ²`: `m (H₁ + 2 + 2 ℓ H₁)² ≤ 44 t² · 2 m (M² + (2 + 2 ℓ H₁)²)`. -/
theorem gamma_row4 {m H1 L t M : ℝ} (hm : 0 ≤ m) (ht : 1 ≤ t) (hH1 : 0 ≤ H1) (hL : 1 ≤ L) :
    m * (H1 + 2 + 2 * L * H1) ^ 2 ≤ 44 * t ^ 2 * (2 * m * (M ^ 2 + (2 + 2 * L * H1) ^ 2)) := by
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have hLH : H1 ≤ L * H1 := le_mul_of_one_le_left hH1 hL
  have h0 : 0 ≤ H1 + 2 + 2 * L * H1 := by nlinarith
  have h1 : H1 + 2 + 2 * L * H1 ≤ 3 / 2 * (2 + 2 * L * H1) := by linarith
  have h2 : (H1 + 2 + 2 * L * H1) ^ 2 ≤ 9 / 4 * (2 + 2 * L * H1) ^ 2 := by
    have := pow_le_pow_left₀ h0 h1 2
    nlinarith
  have h3 : m * (H1 + 2 + 2 * L * H1) ^ 2 ≤ m * (9 / 4 * (2 + 2 * L * H1) ^ 2) :=
    mul_le_mul_of_nonneg_left h2 hm
  have h4 : 0 ≤ m * (2 + 2 * L * H1) ^ 2 := by positivity
  have h5 : m * (2 + 2 * L * H1) ^ 2 ≤ t ^ 2 * (m * (2 + 2 * L * H1) ^ 2) := by
    have := mul_le_mul_of_nonneg_right ht2 h4; linarith
  have h6 : 0 ≤ t ^ 2 * (m * M ^ 2) := by positivity
  have e : 44 * t ^ 2 * (2 * m * (M ^ 2 + (2 + 2 * L * H1) ^ 2)) =
      88 * (t ^ 2 * (m * M ^ 2)) + 88 * (t ^ 2 * (m * (2 + 2 * L * H1) ^ 2)) := by ring
  rw [e]
  nlinarith

/-- **`Γ² ≤ 44 t² V`** (Proposition 6.4 (a) of the paper (b)), on the expressions of `PSParams.Γ` and `PSParams.V`. -/
theorem gamma_sq_le {Δ0 Ca d R h B1 t K Z H1 CK cρ cσ L M : ℝ}
    (hd : 2 * t ≤ d) (hB1 : 0 ≤ B1) (hB1t : B1 ≤ 7 * √t) (ht : 1 ≤ t) (hK : 0 ≤ K)
    (hZ : 1 ≤ Z) (hH1 : 0 ≤ H1) (hcρ : 0 < cρ) (hcσ : 0 < cσ) (hL : 1 ≤ L) :
    (3 * Δ0 + Ca + 2 * R / h * B1 * (√d + √(2 * t))) ^ 2 +
        (3 * Δ0 + 2 * R * K / (h * √cρ) * B1 * √(2 * t)) ^ 2 +
        (Z + 3 + 6 * H1 + 2 * R / h * B1 * √(2 * t) * CK * K) ^ 2 +
        Z ^ 2 * K ^ 3 / cσ * (H1 + 2 + 2 * L * H1) ^ 2 ≤
      44 * t ^ 2 * (2 * (3 * Δ0 + Ca) ^ 2 + 120 * d * R ^ 2 / h ^ 2 + 18 * Δ0 ^ 2 +
        120 * K ^ 2 * R ^ 2 / (cρ * h ^ 2) +
        4 * ((Z + 1) ^ 2 + (2 + 4 * H1) ^ 2 + 4 * M ^ 2 + 60 * CK ^ 2 * K ^ 2 * R ^ 2 / h ^ 2) +
        2 * Z ^ 2 * K ^ 3 / cσ * (M ^ 2 + (2 + 2 * L * H1) ^ 2)) := by
  have ht0 : 0 ≤ t := by linarith
  have hB1sq : B1 ^ 2 ≤ 49 * t := by
    have := pow_le_pow_left₀ hB1 hB1t 2
    rw [mul_pow, Real.sq_sqrt ht0] at this
    linarith
  have hsρ : 0 < √cρ := Real.sqrt_pos.2 hcρ
  have hk2 : (1 / √cρ) ^ 2 = 1 / cρ := by rw [div_pow, Real.sq_sqrt hcρ.le]; ring
  have hm0 : 0 ≤ Z ^ 2 * K ^ 3 / cσ := by positivity
  have e1 : 2 * R / h * B1 * (√d + √(2 * t)) = 2 * (R / h) * B1 * (√d + √(2 * t)) := by ring
  have e2 : 2 * R * K / (h * √cρ) * B1 * √(2 * t) = 2 * (R / h) * K * (1 / √cρ) * B1 * √(2 * t) := by
    ring
  have e3 : 2 * R / h * B1 * √(2 * t) * CK * K = 2 * (R / h) * B1 * √(2 * t) * CK * K := by ring
  have e4 : 120 * d * R ^ 2 / h ^ 2 = 120 * d * (R / h) ^ 2 := by ring
  have e5 : 120 * K ^ 2 * R ^ 2 / (cρ * h ^ 2) = 120 * K ^ 2 * (R / h) ^ 2 * (1 / √cρ) ^ 2 := by
    rw [hk2]; ring
  have e6 : 60 * CK ^ 2 * K ^ 2 * R ^ 2 / h ^ 2 = 60 * CK ^ 2 * K ^ 2 * (R / h) ^ 2 := by ring
  rw [e1, e2, e3, e4, e5, e6]
  have r1 := gamma_row1 (a := 3 * Δ0 + Ca) (w := R / h) hd ht hB1sq
  have r2 := gamma_row2 (Δ0 := Δ0) (w := R / h) (K := K) (k := 1 / √cρ) ht hB1sq
  have r3 := gamma_row3 (w := R / h) (CK := CK) (K := K) (M := M) ht hB1sq hZ hH1
  have r4 := gamma_row4 (m := Z ^ 2 * K ^ 3 / cσ) (M := M) hm0 ht hH1 hL
  calc _ ≤ 44 * t ^ 2 * (2 * (3 * Δ0 + Ca) ^ 2 + 120 * d * (R / h) ^ 2) +
        44 * t ^ 2 * (18 * Δ0 ^ 2 + 120 * K ^ 2 * (R / h) ^ 2 * (1 / √cρ) ^ 2) +
        44 * t ^ 2 * (4 * ((Z + 1) ^ 2 + (2 + 4 * H1) ^ 2 + 4 * M ^ 2 + 60 * CK ^ 2 * K ^ 2 * (R / h) ^ 2)) +
        44 * t ^ 2 * (2 * (Z ^ 2 * K ^ 3 / cσ) * (M ^ 2 + (2 + 2 * L * H1) ^ 2)) := by
          gcongr
    _ = _ := by ring

/-- **`Γ ≤ 7 t V^{1/2}`**, from `Γ² ≤ 44 t² V`. -/
theorem gamma_le {Δ0 Ca d R h B1 t K Z H1 CK cρ cσ L M : ℝ}
    (hd : 2 * t ≤ d) (hB1 : 0 ≤ B1) (hB1t : B1 ≤ 7 * √t) (ht : 1 ≤ t) (hK : 0 ≤ K)
    (hZ : 1 ≤ Z) (hH1 : 0 ≤ H1) (hcρ : 0 < cρ) (hcσ : 0 < cσ) (hL : 1 ≤ L) :
    √((3 * Δ0 + Ca + 2 * R / h * B1 * (√d + √(2 * t))) ^ 2 +
        (3 * Δ0 + 2 * R * K / (h * √cρ) * B1 * √(2 * t)) ^ 2 +
        (Z + 3 + 6 * H1 + 2 * R / h * B1 * √(2 * t) * CK * K) ^ 2 +
        Z ^ 2 * K ^ 3 / cσ * (H1 + 2 + 2 * L * H1) ^ 2) ≤
      7 * t * √(2 * (3 * Δ0 + Ca) ^ 2 + 120 * d * R ^ 2 / h ^ 2 + 18 * Δ0 ^ 2 +
        120 * K ^ 2 * R ^ 2 / (cρ * h ^ 2) +
        4 * ((Z + 1) ^ 2 + (2 + 4 * H1) ^ 2 + 4 * M ^ 2 + 60 * CK ^ 2 * K ^ 2 * R ^ 2 / h ^ 2) +
        2 * Z ^ 2 * K ^ 3 / cσ * (M ^ 2 + (2 + 2 * L * H1) ^ 2)) := by
  have h44 := gamma_sq_le (Δ0 := Δ0) (Ca := Ca) (R := R) (h := h) (CK := CK) (M := M) hd hB1 hB1t ht hK hZ hH1
    hcρ hcσ hL
  set V := 2 * (3 * Δ0 + Ca) ^ 2 + 120 * d * R ^ 2 / h ^ 2 + 18 * Δ0 ^ 2 +
        120 * K ^ 2 * R ^ 2 / (cρ * h ^ 2) +
        4 * ((Z + 1) ^ 2 + (2 + 4 * H1) ^ 2 + 4 * M ^ 2 + 60 * CK ^ 2 * K ^ 2 * R ^ 2 / h ^ 2) +
        2 * Z ^ 2 * K ^ 3 / cσ * (M ^ 2 + (2 + 2 * L * H1) ^ 2) with hV
  have hd0 : 0 ≤ d := by linarith
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have ht0 : 0 ≤ t := by linarith
  have hr : 0 ≤ 7 * t * √V := by positivity
  rw [Real.sqrt_le_left hr, mul_pow, Real.sq_sqrt hV0]
  have : 0 ≤ t ^ 2 * V := by positivity
  nlinarith

/-- `V ≥ 120 d R²/h²`. -/
theorem V_ge {Δ0 Ca d R h K Z H1 CK cρ cσ L M : ℝ} (hcρ : 0 < cρ) (hcσ : 0 < cσ) (hK : 0 ≤ K) :
    120 * d * R ^ 2 / h ^ 2 ≤ 2 * (3 * Δ0 + Ca) ^ 2 + 120 * d * R ^ 2 / h ^ 2 + 18 * Δ0 ^ 2 +
        120 * K ^ 2 * R ^ 2 / (cρ * h ^ 2) +
        4 * ((Z + 1) ^ 2 + (2 + 4 * H1) ^ 2 + 4 * M ^ 2 + 60 * CK ^ 2 * K ^ 2 * R ^ 2 / h ^ 2) +
        2 * Z ^ 2 * K ^ 3 / cσ * (M ^ 2 + (2 + 2 * L * H1) ^ 2) := by
  have h1 : 0 ≤ 2 * (3 * Δ0 + Ca) ^ 2 := by positivity
  have h2 : 0 ≤ 18 * Δ0 ^ 2 := by positivity
  have h3 : 0 ≤ 120 * K ^ 2 * R ^ 2 / (cρ * h ^ 2) := by positivity
  have h4 : 0 ≤ 4 * ((Z + 1) ^ 2 + (2 + 4 * H1) ^ 2 + 4 * M ^ 2 + 60 * CK ^ 2 * K ^ 2 * R ^ 2 / h ^ 2) := by
    positivity
  have h5 : 0 ≤ 2 * Z ^ 2 * K ^ 3 / cσ * (M ^ 2 + (2 + 2 * L * H1) ^ 2) := by positivity
  linarith

end BcoDim.PMain.SolveRegimeAux
