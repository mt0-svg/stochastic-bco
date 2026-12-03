/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.Defs
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# `Regime` from bounds on the fields of the parameters

`regime_of_bounds c`: from a dimension `n₀` that depends on `c` alone, `Regime P` holds for every `P : OctParams` with
`0 < G ≤ 1`, `0 < s ≤ 1`, `1/s ≤ n^{1/4}`, `0 < C_L ≤ √2`, `n^{3/4} ≤ R ≤ D ≤ c n^{6/5}`, `r = D/R ≤ c n^{6/25}`,
`r⁵ s² ≤ c n^{49/50}`, and the fields `C0_ge`, `M_ge`, `B0_eq`, `Cpad_ge` of `Regime` themselves. Nothing is assumed
on how the fields were built; no lower bound on `G` enters, since every term of `Regime` is free of `G` or improves as
`G` decreases once `C₀` and `M` are at least their lower bounds. Both the top octave of Theorem 1.1 of the paper and the
inner octaves of Lemma 7.7 of the paper are instances.

The proof writes `n = L^{200}` with `L = n^{1/200} ≥ 10¹² c³` (`c ≥ 1`), so that every power of `n` in the hypotheses
is a natural power of `L`; each field of `Regime` is a lemma on real variables (`rb_*`), its derived quantities
(`γ`, `η`, `h`, `ν`, `L_U`, `Λ`, `W₂²`, `L₀`, `T`) entering through their defining equations.
-/

open Real

namespace BcoDim.Oct30.Count

section Gap

variable {L c : ℝ}

lemma rb_one_le_c3 (hc : 1 ≤ c) : 1 ≤ 10 ^ 12 * c ^ 3 := by
  have : 1 ≤ c ^ 3 := one_le_pow₀ hc
  nlinarith

lemma rb_one_le (hc : 1 ≤ c) (hL : 10 ^ 12 * c ^ 3 ≤ L) : 1 ≤ L := (rb_one_le_c3 hc).trans hL

/-- The gap between two powers of `L ≥ 10¹² c³`. -/
lemma rb_gap (hc : 1 ≤ c) (hL : 10 ^ 12 * c ^ 3 ≤ L) (a k : ℕ) (hk : 1 ≤ k) :
    10 ^ 12 * c ^ 3 * L ^ a ≤ L ^ (a + k) := by
  have hL1 := rb_one_le hc hL
  rw [pow_add, mul_comm]
  gcongr
  calc 10 ^ 12 * c ^ 3 ≤ L := hL
    _ = L ^ 1 := (pow_one L).symm
    _ ≤ L ^ k := pow_le_pow_right₀ hL1 hk

lemma rb_c2_le (hc : 1 ≤ c) : c ^ 2 ≤ c ^ 3 := pow_le_pow_right₀ hc (by norm_num)

lemma rb_c_le (hc : 1 ≤ c) : c ≤ c ^ 3 := by
  calc c = c ^ 1 := (pow_one c).symm
    _ ≤ c ^ 3 := pow_le_pow_right₀ hc (by norm_num)

end Gap

/-- `K = ⌈8√2 D/R⌉₊ ≤ 13 D/R` once `D/R ≥ 1`. -/
lemma rb_K_le {D R : ℝ} (hr1 : 1 ≤ D / R) : (⌈8 * Real.sqrt 2 * D / R⌉₊ : ℝ) ≤ 13 * (D / R) := by
  have h2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have e : 8 * Real.sqrt 2 * D / R = 8 * Real.sqrt 2 * (D / R) := by ring
  have hnn : 0 ≤ 8 * Real.sqrt 2 * D / R := by rw [e]; positivity
  have h := Nat.ceil_lt_add_one hnn
  rw [e] at h ⊢
  have h3 : Real.sqrt 2 * (D / R) ≤ 3 / 2 * (D / R) := mul_le_mul_of_nonneg_right h2 (by linarith)
  linarith

/-- `B₀ = ⌈x⌉₊` lies in `[x, 2x]` for `x ≥ 1`. -/
lemma rb_B0 {x : ℝ} (hx : 1 ≤ x) (B0 : ℕ) (hB : B0 = ⌈x⌉₊) : x ≤ (B0 : ℝ) ∧ (B0 : ℝ) ≤ 2 * x := by
  subst hB
  have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  exact ⟨Nat.le_ceil x, by linarith⟩

/-- `√(L^{200}) = L^{100}`. -/
lemma rb_sqrt_N {L : ℝ} (_hL : 0 ≤ L) : Real.sqrt (L ^ 200) = L ^ 100 := by
  rw [show L ^ 200 = (L ^ 100) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- (b). -/
lemma rb_term_b {L c N D R G CL C0 κ K γ η : ℝ} (hc : 1 ≤ c) (hL : 10 ^ 12 * c ^ 3 ≤ L) (hN : N = L ^ 200)
    (hR : 0 < R) (hG : 0 < G) (hCL : CL ^ 2 ≤ 2) (hC0 : 25 ≤ C0) (hκ : 1 ≤ κ)
    (_hK0 : 0 ≤ K) (hK : K ≤ 13 * (D / R)) (hr1 : 1 ≤ D / R) (hr : D / R ≤ c * L ^ 48)
    (hγ : γ = R ^ 2 / G) (hη : η = G / (C0 * κ ^ 2 * N)) :
    K * 4000 * (D / γ * Real.sqrt (75 * CL ^ 2 * η * γ) / G) ≤ 1 / 64 := by
  have hL1 := rb_one_le hc hL
  have hL0 : 0 < L := by linarith
  set r := D / R with hr_def
  have hD : D = r * R := by rw [hr_def, div_mul_cancel₀ D hR.ne']
  have hsq : Real.sqrt (75 * CL ^ 2 * η * γ) ≤ 5 / 2 * R / L ^ 100 := by
    rw [Real.sqrt_le_left (by positivity)]
    have e : 75 * CL ^ 2 * η * γ = 75 * CL ^ 2 * R ^ 2 / (C0 * κ ^ 2 * L ^ 200) := by
      rw [hη, hγ, hN]; field_simp
    have e2 : (5 / 2 * R / L ^ 100) ^ 2 = 25 / 4 * R ^ 2 / L ^ 200 := by field_simp; ring
    rw [e, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    have hκ2 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ
    have h1 : 75 * CL ^ 2 ≤ 25 / 4 * (C0 * κ ^ 2) := by nlinarith
    have hRL : 0 ≤ R ^ 2 * L ^ 200 := by positivity
    nlinarith
  have e1 : D / γ * Real.sqrt (75 * CL ^ 2 * η * γ) / G = r / R * Real.sqrt (75 * CL ^ 2 * η * γ) := by
    rw [hγ, hD]; field_simp
  have hr0 : 0 ≤ r := by linarith
  have h2 : r / R * Real.sqrt (75 * CL ^ 2 * η * γ) ≤ 5 / 2 * r / L ^ 100 := by
    calc r / R * Real.sqrt (75 * CL ^ 2 * η * γ) ≤ r / R * (5 / 2 * R / L ^ 100) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 5 / 2 * r / L ^ 100 := by field_simp
  rw [e1]
  have h3 : K * 4000 * (r / R * Real.sqrt (75 * CL ^ 2 * η * γ)) ≤ 13 * r * 4000 * (5 / 2 * r / L ^ 100) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hK (by norm_num)) h2 (by positivity) (by positivity)
  refine h3.trans ?_
  have e3 : 13 * r * 4000 * (5 / 2 * r / L ^ 100) = 130000 * r ^ 2 / L ^ 100 := by field_simp; ring
  rw [e3, div_le_iff₀ (by positivity)]
  have hr2 : r ^ 2 ≤ c ^ 2 * L ^ 96 := by
    calc r ^ 2 ≤ (c * L ^ 48) ^ 2 := pow_le_pow_left₀ hr0 hr 2
      _ = c ^ 2 * L ^ 96 := by ring
  have hg := rb_gap hc hL 96 4 (by norm_num)
  have hc3 : c ^ 2 * L ^ 96 ≤ c ^ 3 * L ^ 96 := mul_le_mul_of_nonneg_right (rb_c2_le hc) (by positivity)
  have hLp : 0 ≤ L ^ 100 := by positivity
  norm_num at hg ⊢
  nlinarith

/-- (b2). -/
lemma rb_term_b2 {L c N D R G CL C0 κ s K γ η : ℝ} (hc : 1 ≤ c) (hL : 10 ^ 12 * c ^ 3 ≤ L) (hN : N = L ^ 200)
    (hR : 0 < R) (hG : 0 < G) (hCL : CL ^ 2 ≤ 2) (hC0 : 25 ≤ C0) (hs : 0 < s) (hκ : κ = 1 / s)
    (_hK0 : 0 ≤ K) (hK : K ≤ 13 * (D / R)) (hr1 : 1 ≤ D / R) (hrs : (D / R) ^ 5 * s ^ 2 ≤ c * L ^ 196)
    (hγ : γ = R ^ 2 / G) (hη : η = G / (C0 * κ ^ 2 * N)) :
    K * 4000 ^ 2 * (D / γ) ^ 2 * (75 * CL ^ 2 * η * γ) / G ^ 2 * (D / R) ^ 2 ≤ 1 / 64 := by
  have hL1 := rb_one_le hc hL
  have hL0 : 0 < L := by linarith
  set r := D / R with hr_def
  have hD : D = r * R := by rw [hr_def, div_mul_cancel₀ D hR.ne']
  have hC0p : 0 < C0 := by linarith
  have e : K * 4000 ^ 2 * (D / γ) ^ 2 * (75 * CL ^ 2 * η * γ) / G ^ 2 * r ^ 2 =
      K * (1200000000 * CL ^ 2 * (r ^ 4 * s ^ 2) / (C0 * L ^ 200)) := by
    rw [hγ, hη, hκ, hN, hD]; field_simp; ring
  rw [e]
  have hr0 : 0 ≤ r := by linarith
  have h1 : 1200000000 * CL ^ 2 * (r ^ 4 * s ^ 2) / (C0 * L ^ 200) ≤ 96000000 * (r ^ 4 * s ^ 2) / L ^ 200 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 0 ≤ r ^ 4 * s ^ 2 * L ^ 200 := by positivity
    nlinarith
  calc K * (1200000000 * CL ^ 2 * (r ^ 4 * s ^ 2) / (C0 * L ^ 200))
      ≤ 13 * r * (96000000 * (r ^ 4 * s ^ 2) / L ^ 200) := mul_le_mul hK h1 (by positivity) (by positivity)
    _ = 1248000000 * (r ^ 5 * s ^ 2) / L ^ 200 := by ring
    _ ≤ 1 / 64 := by
      rw [div_le_iff₀ (by positivity)]
      have hg := rb_gap hc hL 196 4 (by norm_num)
      have hc3 : c * L ^ 196 ≤ c ^ 3 * L ^ 196 := mul_le_mul_of_nonneg_right (rb_c_le hc) (by positivity)
      have hLp : 0 ≤ L ^ 200 := by positivity
      norm_num at hg ⊢
      nlinarith

/-- (c4). -/
lemma rb_term_c4 {L c D R G C0 B0 γ : ℝ} (hc : 1 ≤ c) (hL : 10 ^ 12 * c ^ 3 ≤ L)
    (hR : 0 < R) (hG : 0 < G) (hC0 : 25 ≤ C0) (hB0 : L ^ 150 ≤ B0)
    (hr1 : 1 ≤ D / R) (hr : D / R ≤ c * L ^ 48) (hγ : γ = R ^ 2 / G) :
    D / γ * Real.sqrt (2 * R ^ 2 / (C0 * B0)) / G ≤ 1 / 4000 := by
  have hL1 := rb_one_le hc hL
  have hL0 : 0 < L := by linarith
  set r := D / R with hr_def
  have hD : D = r * R := by rw [hr_def, div_mul_cancel₀ D hR.ne']
  have hr0 : 0 ≤ r := by linarith
  have hB0p : 0 < B0 := lt_of_lt_of_le (by positivity) hB0
  have hsq : Real.sqrt (2 * R ^ 2 / (C0 * B0)) ≤ 3 / 10 * R / L ^ 75 := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
    have e2 : (3 / 10 * R / L ^ 75) ^ 2 * (C0 * B0) = 9 / 100 * R ^ 2 * (C0 * B0) / L ^ 150 := by
      field_simp; ring
    rw [e2, le_div_iff₀ (by positivity)]
    have h1 : 25 * L ^ 150 ≤ C0 * B0 := mul_le_mul hC0 hB0 (by positivity) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ R ^ 2 by positivity)
    have h3 : 0 ≤ R ^ 2 * L ^ 150 := by positivity
    linarith
  have e1 : D / γ * Real.sqrt (2 * R ^ 2 / (C0 * B0)) / G = r / R * Real.sqrt (2 * R ^ 2 / (C0 * B0)) := by
    rw [hγ, hD]; field_simp
  rw [e1]
  calc r / R * Real.sqrt (2 * R ^ 2 / (C0 * B0)) ≤ r / R * (3 / 10 * R / L ^ 75) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 3 / 10 * r / L ^ 75 := by field_simp
    _ ≤ 1 / 4000 := by
      rw [div_le_iff₀ (by positivity)]
      have hg := rb_gap hc hL 48 27 (by norm_num)
      have hc3 : c * L ^ 48 ≤ c ^ 3 * L ^ 48 := mul_le_mul_of_nonneg_right (rb_c_le hc) (by positivity)
      have hLp : 0 ≤ L ^ 75 := by positivity
      norm_num at hg ⊢
      nlinarith

section C5

variable {L c N D R G CL C0 κ B0 M γ η h ν LU Λ W2 : ℝ}

/-- `0 ≤ L_U ≤ 5κ/L^{100}`. -/
lemma rb_LU (hL1 : 1 ≤ L) (hN : N = L ^ 200) (hG0 : 0 < G) (hG1 : G ≤ 1) (hR : L ^ 150 ≤ R) (hCL0 : 0 < CL)
    (hCL : CL ≤ 3 / 2) (hκ : 1 ≤ κ) (hγ : γ = R ^ 2 / G)
    (hLU : LU = 5 / 2 * CL * κ * Real.sqrt (2 / π) / Real.sqrt N + 1 / γ) :
    0 ≤ LU ∧ LU ≤ 5 * κ / L ^ 100 := by
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  rw [hLU, hN, rb_sqrt_N hL0.le, hγ, one_div_div]
  have hpi : Real.sqrt (2 / π) ≤ 9 / 10 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have hsq0 : 0 ≤ Real.sqrt (2 / π) := Real.sqrt_nonneg _
  have h1 : 5 / 2 * CL * κ * Real.sqrt (2 / π) / L ^ 100 ≤ 27 / 8 * κ / L ^ 100 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h3 : CL * Real.sqrt (2 / π) ≤ 3 / 2 * (9 / 10) := mul_le_mul hCL hpi hsq0 (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 5 / 2 * κ by positivity)
    nlinarith
  have h2 : G / R ^ 2 ≤ κ / L ^ 100 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : L ^ 100 ≤ L ^ 300 := pow_le_pow_right₀ hL1 (by norm_num)
    have h6 : L ^ 300 ≤ R ^ 2 := by
      calc L ^ 300 = (L ^ 150) ^ 2 := by ring
        _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hR 2
    have h7 : G * L ^ 100 ≤ L ^ 100 := mul_le_of_le_one_left (by positivity) hG1
    have h8 : R ^ 2 ≤ κ * R ^ 2 := le_mul_of_one_le_left (by positivity) hκ
    linarith
  refine ⟨by positivity, ?_⟩
  have e : 27 / 8 * κ / L ^ 100 + κ / L ^ 100 = 35 / 8 * κ / L ^ 100 := by ring
  have h9 : 35 / 8 * κ / L ^ 100 ≤ 5 * κ / L ^ 100 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  linarith

/-- `0 ≤ Λ ≤ 5κ`. -/
lemma rb_Λ (hL1 : 1 ≤ L) (hN : N = L ^ 200) (hG0 : 0 < G) (hG1 : G ≤ 1) (hR : L ^ 150 ≤ R) (hCL0 : 0 < CL)
    (hCL : CL ≤ 3 / 2) (hκ : 1 ≤ κ) (hγ : γ = R ^ 2 / G) (hΛ : Λ = 5 / 2 * CL * κ + N / γ) :
    0 ≤ Λ ∧ Λ ≤ 5 * κ := by
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  rw [hΛ, hN, hγ, div_div_eq_mul_div]
  refine ⟨by positivity, ?_⟩
  have h1 : L ^ 200 * G / R ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h5 : L ^ 200 ≤ L ^ 300 := pow_le_pow_right₀ hL1 (by norm_num)
    have h6 : L ^ 300 ≤ R ^ 2 := by
      calc L ^ 300 = (L ^ 150) ^ 2 := by ring
        _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hR 2
    have h7 : L ^ 200 * G ≤ L ^ 200 := mul_le_of_le_one_right (by positivity) hG1
    linarith
  have h2 := mul_le_mul_of_nonneg_left hCL (show 0 ≤ 5 / 2 * κ by positivity)
  nlinarith

/-- `0 ≤ h ≤ (2/25)/(κ² L^{50})`. -/
lemma rb_h (hL1 : 1 ≤ L) (hN : N = L ^ 200) (hG0 : 0 < G) (hG1 : G ≤ 1) (hC0 : 25 ≤ C0) (hκ : 1 ≤ κ)
    (hB0 : 1 ≤ B0) (hB0' : B0 ≤ 2 * L ^ 150) (hη : η = G / (C0 * κ ^ 2 * N)) (hh : h = B0 * η) :
    0 ≤ h ∧ h ≤ 2 / 25 / (κ ^ 2 * L ^ 50) := by
  have hL0 : 0 < L := by linarith
  have hC0p : 0 < C0 := by linarith
  rw [hh, hη, hN, ← mul_div_assoc]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : B0 * G ≤ 2 * L ^ 150 := by nlinarith
  have h2 : 0 ≤ κ ^ 2 * L ^ 50 := by positivity
  calc B0 * G * (κ ^ 2 * L ^ 50) ≤ 2 * L ^ 150 * (κ ^ 2 * L ^ 50) := mul_le_mul_of_nonneg_right h1 h2
    _ = 2 / 25 * (25 * κ ^ 2 * L ^ 200) := by ring
    _ ≤ 2 / 25 * (C0 * κ ^ 2 * L ^ 200) := by gcongr

/-- `0 ≤ h γ ≤ (2/25) R²/(κ² L^{50})`. -/
lemma rb_hγ (hL1 : 1 ≤ L) (hN : N = L ^ 200) (hG0 : 0 < G) (hC0 : 25 ≤ C0) (hκ : 1 ≤ κ)
    (hB0 : 1 ≤ B0) (hB0' : B0 ≤ 2 * L ^ 150) (hR0 : 0 < R) (hγ : γ = R ^ 2 / G)
    (hη : η = G / (C0 * κ ^ 2 * N)) (hh : h = B0 * η) :
    0 ≤ h * γ ∧ h * γ ≤ 2 / 25 * R ^ 2 / (κ ^ 2 * L ^ 50) := by
  have hL0 : 0 < L := by linarith
  have hC0p : 0 < C0 := by linarith
  have e : h * γ = B0 * R ^ 2 / (C0 * κ ^ 2 * L ^ 200) := by
    rw [hh, hη, hγ, hN]; field_simp
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 0 ≤ R ^ 2 * (κ ^ 2 * L ^ 50) := by positivity
  calc B0 * R ^ 2 * (κ ^ 2 * L ^ 50) = B0 * (R ^ 2 * (κ ^ 2 * L ^ 50)) := by ring
    _ ≤ 2 * L ^ 150 * (R ^ 2 * (κ ^ 2 * L ^ 50)) := mul_le_mul_of_nonneg_right hB0' h2
    _ = 2 / 25 * R ^ 2 * (25 * κ ^ 2 * L ^ 200) := by ring
    _ ≤ 2 / 25 * R ^ 2 * (C0 * κ ^ 2 * L ^ 200) := by gcongr

/-- `0 ≤ ν ≤ 1/(100 L^{200})`. -/
lemma rb_ν (hL1 : 1 ≤ L) (hN : N = L ^ 200) (hG0 : 0 < G) (hG1 : G ≤ 1) (hC0 : 25 ≤ C0)
    (hν : ν = G / (4 * C0 * N)) : 0 ≤ ν ∧ ν ≤ 1 / (100 * L ^ 200) := by
  have hL0 : 0 < L := by linarith
  have hC0p : 0 < C0 := by linarith
  rw [hν, hN]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ L ^ 200 := by positivity
  generalize L ^ 200 = X at h1 ⊢
  have h2 : G * (100 * X) ≤ 1 * (100 * X) := mul_le_mul_of_nonneg_right hG1 (by positivity)
  have h3 : 100 * X ≤ 4 * C0 * X := mul_le_mul_of_nonneg_right (by linarith) h1
  linarith

/-- The `W₂` bias at the depth: `(D/R²)² W₂² ≤ (1/400000)²`. -/
lemma rb_W2 (hc : 1 ≤ c) (hL : 10 ^ 12 * c ^ 3 ≤ L) (hN : N = L ^ 200) (hG0 : 0 < G) (hG1 : G ≤ 1)
    (hR : L ^ 150 ≤ R) (hr : D / R ≤ c * L ^ 48) (hD : D ≤ c * L ^ 240) (hD0 : 0 ≤ D) (hCL0 : 0 < CL)
    (hCL : CL ≤ 3 / 2) (hCL2 : CL ^ 2 ≤ 2) (hC0 : 25 ≤ C0) (hκ : 1 ≤ κ) (hB0 : 1 ≤ B0)
    (hB0' : B0 ≤ 2 * L ^ 150) (hγ : γ = R ^ 2 / G) (hη : η = G / (C0 * κ ^ 2 * N)) (hh : h = B0 * η)
    (hν : ν = G / (4 * C0 * N)) (hLU : LU = 5 / 2 * CL * κ * Real.sqrt (2 / π) / Real.sqrt N + 1 / γ)
    (hΛ : Λ = 5 / 2 * CL * κ + N / γ)
    (hW : W2 = 4 / 3 * h ^ 2 * ν * LU * Λ * γ + h ^ 2 * γ ^ 2 * (LU ^ 2 * ν * Λ + 9 * CL ^ 2 * κ ^ 4 * ν ^ 2)) :
    (D / R ^ 2) ^ 2 * W2 ≤ (1 / 400000) ^ 2 := by
  have hL1 := rb_one_le hc hL
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  obtain ⟨hLU0, hLU1⟩ := rb_LU hL1 hN hG0 hG1 hR hCL0 hCL hκ hγ hLU
  obtain ⟨hΛ0, hΛ1⟩ := rb_Λ hL1 hN hG0 hG1 hR hCL0 hCL hκ hγ hΛ
  obtain ⟨hh0, hh1⟩ := rb_h hL1 hN hG0 hG1 hC0 hκ hB0 hB0' hη hh
  obtain ⟨hu0, hu1⟩ := rb_hγ hL1 hN hG0 hC0 hκ hB0 hB0' hR0 hγ hη hh
  obtain ⟨hν0, hν1⟩ := rb_ν hL1 hN hG0 hG1 hC0 hν
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have eW : W2 = 4 / 3 * (h * γ) * h * ν * LU * Λ +
      (h * γ) ^ 2 * (LU ^ 2 * ν * Λ + 9 * CL ^ 2 * κ ^ 4 * ν ^ 2) := by rw [hW]; ring
  have hW1 : W2 ≤ 4 / 3 * (2 / 25 * R ^ 2 / (κ ^ 2 * L ^ 50)) * (2 / 25 / (κ ^ 2 * L ^ 50)) *
      (1 / (100 * L ^ 200)) * (5 * κ / L ^ 100) * (5 * κ) + (2 / 25 * R ^ 2 / (κ ^ 2 * L ^ 50)) ^ 2 *
      ((5 * κ / L ^ 100) ^ 2 * (1 / (100 * L ^ 200)) * (5 * κ) + 9 * 2 * κ ^ 4 * (1 / (100 * L ^ 200)) ^ 2) := by
    rw [eW]
    gcongr
  have hκ0 : κ ≠ 0 := by positivity
  have hLn : L ≠ 0 := hL0.ne'
  have hRn : R ≠ 0 := hR0.ne'
  have eA : (D / R ^ 2) ^ 2 * (4 / 3 * (2 / 25 * R ^ 2 / (κ ^ 2 * L ^ 50)) * (2 / 25 / (κ ^ 2 * L ^ 50)) *
      (1 / (100 * L ^ 200)) * (5 * κ / L ^ 100) * (5 * κ)) = 4 / 1875 / κ ^ 2 * ((D / R) ^ 2 / L ^ 400) := by
    field_simp; ring
  have eB : (D / R ^ 2) ^ 2 * ((2 / 25 * R ^ 2 / (κ ^ 2 * L ^ 50)) ^ 2 *
      ((5 * κ / L ^ 100) ^ 2 * (1 / (100 * L ^ 200)) * (5 * κ) + 9 * 2 * κ ^ 4 * (1 / (100 * L ^ 200)) ^ 2)) =
      (1 / 125 / κ + 9 / 781250) * (D ^ 2 / L ^ 500) := by
    field_simp; ring
  have hD2 : (D / R ^ 2) ^ 2 * W2 ≤ 4 / 1875 / κ ^ 2 * ((D / R) ^ 2 / L ^ 400) +
      (1 / 125 / κ + 9 / 781250) * (D ^ 2 / L ^ 500) := by
    rw [← eA, ← eB, ← mul_add]; exact mul_le_mul_of_nonneg_left hW1 (by positivity)
  have hk1 : 4 / 1875 / κ ^ 2 ≤ 4 / 1875 := div_le_self (by norm_num) (one_le_pow₀ hκ)
  have hk2 : 1 / 125 / κ ≤ 1 / 125 := div_le_self (by norm_num) hκ
  have hX : (D / R) ^ 2 / L ^ 400 ≤ c ^ 2 / L ^ 20 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (D / R) ^ 2 ≤ c ^ 2 * L ^ 96 := by
      calc (D / R) ^ 2 ≤ (c * L ^ 48) ^ 2 := pow_le_pow_left₀ (by positivity) hr 2
        _ = c ^ 2 * L ^ 96 := by ring
    have h2 : L ^ 116 ≤ L ^ 400 := pow_le_pow_right₀ hL1 (by norm_num)
    calc (D / R) ^ 2 * L ^ 20 ≤ c ^ 2 * L ^ 96 * L ^ 20 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = c ^ 2 * L ^ 116 := by ring
      _ ≤ c ^ 2 * L ^ 400 := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hY : D ^ 2 / L ^ 500 ≤ c ^ 2 / L ^ 20 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc D ^ 2 * L ^ 20 ≤ (c * L ^ 240) ^ 2 * L ^ 20 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD 2) (by positivity)
      _ = c ^ 2 * L ^ 500 := by ring
  have hZ : c ^ 2 / L ^ 20 ≤ 1 / 10 ^ 12 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hg := rb_gap hc hL 0 20 (by norm_num)
    have hc3 := rb_c2_le hc
    rw [pow_zero, mul_one, zero_add] at hg
    linarith
  have hXn : 0 ≤ (D / R) ^ 2 / L ^ 400 := by positivity
  have hYn : 0 ≤ D ^ 2 / L ^ 500 := by positivity
  have h1 := mul_le_mul hk1 hX hXn (by norm_num)
  have h2 := mul_le_mul (add_le_add_right hk2 (9 / 781250)) hY hYn (by norm_num)
  have hZ0 : 0 ≤ c ^ 2 / L ^ 20 := by positivity
  linarith

/-- (c5): item 5 with the burn-in. -/
lemma rb_term_c5 (hc : 1 ≤ c) (hL : 10 ^ 12 * c ^ 3 ≤ L) (hN : N = L ^ 200) (hG0 : 0 < G) (hG1 : G ≤ 1)
    (hR : L ^ 150 ≤ R) (hr1 : 1 ≤ D / R) (hr : D / R ≤ c * L ^ 48) (hD : D ≤ c * L ^ 240) (hCL0 : 0 < CL)
    (hCL : CL ≤ 3 / 2) (hCL2 : CL ^ 2 ≤ 2) (hC0 : 25 ≤ C0) (hκ : 1 ≤ κ) (hB0 : 1 ≤ B0)
    (hB0' : B0 ≤ 2 * L ^ 150) (hM : Real.log (40000 * (D / R)) ≤ M)
    (hγ : γ = R ^ 2 / G) (hη : η = G / (C0 * κ ^ 2 * N)) (hh : h = B0 * η)
    (hν : ν = G / (4 * C0 * N)) (hLU : LU = 5 / 2 * CL * κ * Real.sqrt (2 / π) / Real.sqrt N + 1 / γ)
    (hΛ : Λ = 5 / 2 * CL * κ + N / γ)
    (hW : W2 = 4 / 3 * h ^ 2 * ν * LU * Λ * γ + h ^ 2 * γ ^ 2 * (LU ^ 2 * ν * Λ + 9 * CL ^ 2 * κ ^ 4 * ν ^ 2)) :
    D / γ * (4 * Real.sqrt W2) / G +
      D / γ * Real.exp (-M) * (Real.sqrt (R ^ 2 / (2 * C0) + 16 * R ^ 2) + 4 * Real.sqrt W2) / G ≤
      1 / 4000 := by
  have hL1 := rb_one_le hc hL
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hC0p : 0 < C0 := by linarith
  set r := D / R with hr_def
  have hDr : D = r * R := by rw [hr_def, div_mul_cancel₀ D hR0.ne']
  have hr0 : 0 ≤ r := by linarith
  have hD0 : 0 ≤ D := by rw [hDr]; positivity
  have hQ := rb_W2 hc hL hN hG0 hG1 hR hr hD hD0 hCL0 hCL hCL2 hC0 hκ hB0 hB0' hγ hη hh hν hLU hΛ hW
  set w := D / R ^ 2 * Real.sqrt W2 with hw_def
  have hw0 : 0 ≤ w := by positivity
  have hw : w ≤ 1 / 400000 := by
    have e : w = Real.sqrt ((D / R ^ 2) ^ 2 * W2) := by
      rw [hw_def, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [e, Real.sqrt_le_left (by norm_num)]
    exact hQ
  have hS : Real.sqrt (R ^ 2 / (2 * C0) + 16 * R ^ 2) ≤ 401 / 100 * R := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : R ^ 2 / (2 * C0) ≤ R ^ 2 / 50 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num); linarith
    have h2 : (401 / 100 * R) ^ 2 = 160801 / 10000 * R ^ 2 := by ring
    have h3 : 0 ≤ R ^ 2 := sq_nonneg R
    rw [h2]
    linarith
  have hE0 : 0 < Real.exp (-M) := Real.exp_pos _
  have hE1 : Real.exp (-M) * (40000 * r) ≤ 1 := by
    have h1 : 40000 * r ≤ Real.exp M := by
      calc 40000 * r = Real.exp (Real.log (40000 * r)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp M := Real.exp_le_exp.2 hM
    calc Real.exp (-M) * (40000 * r) ≤ Real.exp (-M) * Real.exp M := mul_le_mul_of_nonneg_left h1 hE0.le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hE2 : Real.exp (-M) ≤ 1 := by
    have h1 : 1 ≤ 40000 * r := by linarith
    calc Real.exp (-M) = Real.exp (-M) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-M) * (40000 * r) := mul_le_mul_of_nonneg_left h1 hE0.le
      _ ≤ 1 := hE1
  have e1 : D / γ * (4 * Real.sqrt W2) / G = 4 * w := by rw [hw_def, hγ]; field_simp
  have e2 : D / γ * Real.exp (-M) * (Real.sqrt (R ^ 2 / (2 * C0) + 16 * R ^ 2) + 4 * Real.sqrt W2) / G =
      Real.exp (-M) * (r / R * Real.sqrt (R ^ 2 / (2 * C0) + 16 * R ^ 2) + 4 * w) := by
    rw [hw_def, hγ, hDr]; field_simp
  rw [e1, e2]
  have h3 : r / R * Real.sqrt (R ^ 2 / (2 * C0) + 16 * R ^ 2) ≤ 401 / 100 * r := by
    calc r / R * Real.sqrt (R ^ 2 / (2 * C0) + 16 * R ^ 2) ≤ r / R * (401 / 100 * R) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 401 / 100 * r := by field_simp
  have h5 := mul_le_mul_of_nonneg_left h3 hE0.le
  have h6 : Real.exp (-M) * (4 * w) ≤ 4 * w := mul_le_of_le_one_left (by positivity) hE2
  rw [mul_add]
  linarith


/-- `16 h L_U ≤ 1`. -/
lemma rb_hLU (hc : 1 ≤ c) (hL : 10 ^ 12 * c ^ 3 ≤ L) (hN : N = L ^ 200) (hG0 : 0 < G) (hG1 : G ≤ 1)
    (hR : L ^ 150 ≤ R) (hCL0 : 0 < CL) (hCL : CL ≤ 3 / 2) (hC0 : 25 ≤ C0) (hκ : 1 ≤ κ) (hB0 : 1 ≤ B0)
    (hB0' : B0 ≤ 2 * L ^ 150) (hγ : γ = R ^ 2 / G) (hη : η = G / (C0 * κ ^ 2 * N)) (hh : h = B0 * η)
    (hLU : LU = 5 / 2 * CL * κ * Real.sqrt (2 / π) / Real.sqrt N + 1 / γ) : 16 * h * LU ≤ 1 := by
  have hL1 := rb_one_le hc hL
  have hL0 : 0 < L := by linarith
  obtain ⟨hLU0, hLU1⟩ := rb_LU hL1 hN hG0 hG1 hR hCL0 hCL hκ hγ hLU
  obtain ⟨hh0, hh1⟩ := rb_h hL1 hN hG0 hG1 hC0 hκ hB0 hB0' hη hh
  calc 16 * h * LU ≤ 16 * (2 / 25 / (κ ^ 2 * L ^ 50)) * (5 * κ / L ^ 100) := by gcongr
    _ = 32 / 5 / (κ * L ^ 150) := by field_simp; ring
    _ ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : L ≤ L ^ 150 := by
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 150 := pow_le_pow_right₀ hL1 (by norm_num)
      have h2 : 10 ^ 12 ≤ L := le_trans (by nlinarith [one_le_pow₀ (n := 3) hc]) hL
      have h3 : L ^ 150 ≤ κ * L ^ 150 := le_mul_of_one_le_left (by positivity) hκ
      linarith

end C5

section Rest

variable {L c N D R G CL C0 κ B0 M γ η T L0 K r : ℝ}

/-- (e): item 6 on the span. -/
lemma rb_term_e (hc : 1 ≤ c) (hL : 10 ^ 12 * c ^ 3 ≤ L) (hN : N = L ^ 200) (hR0 : 0 < R) (hG0 : 0 < G)
    (hr1 : 1 ≤ D / R) (hr : D / R ≤ c * L ^ 48) (hK0 : 0 ≤ K) (hK : K ≤ 13 * (D / R)) (hM : 6 ≤ M)
    (hC0 : 25 ≤ C0) (hL0d : L0 = Real.sqrt 5 * G / (2 * Real.sqrt (M * C0 * N) * R)) :
    D * L0 * (Real.pi / 2 * Real.sqrt (K + 1) + Real.sqrt (2 * Real.log (N ^ 2))) / G ≤ 1 / 4000 := by
  have hL1 := rb_one_le hc hL
  have hL0 : 0 < L := by linarith
  set r := D / R with hr_def
  have hDr : D = r * R := by rw [hr_def, div_mul_cancel₀ D hR0.ne']
  have hr0 : 0 ≤ r := by linarith
  have hMC : 150 ≤ M * C0 := by nlinarith
  have hsq : 12 * L ^ 100 ≤ Real.sqrt (M * C0 * N) := by
    rw [Real.le_sqrt (by positivity) (by rw [hN]; positivity), hN]
    have h1 : 0 ≤ L ^ 200 := by positivity
    have h2 : (12 * L ^ 100) ^ 2 = 144 * L ^ 200 := by ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right hMC h1
    linarith
  have hsq0 : 0 ≤ 12 * L ^ 100 := by positivity
  set X := Real.pi / 2 * Real.sqrt (K + 1) + Real.sqrt (2 * Real.log (N ^ 2)) with hX_def
  have hK1 : Real.sqrt (K + 1) ≤ 4 * r := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hlog : Real.sqrt (2 * Real.log (N ^ 2)) ≤ 30 * L := by
    rw [Real.sqrt_le_left (by positivity), hN, ← pow_mul, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos hL0
    push_cast
    nlinarith
  have hX : X ≤ 8 * r + 30 * L := by
    have h1 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
    have h2 : Real.pi / 2 * Real.sqrt (K + 1) ≤ 2 * (4 * r) :=
      mul_le_mul h1 hK1 (Real.sqrt_nonneg _) (by norm_num)
    rw [hX_def]
    linarith
  have hX0 : 0 ≤ X := by rw [hX_def]; positivity
  have e : D * L0 * X / G = Real.sqrt 5 * (r * X) / (2 * Real.sqrt (M * C0 * N)) := by
    have : Real.sqrt (M * C0 * N) ≠ 0 := by
      have : 0 < 12 * L ^ 100 := by positivity
      linarith
    rw [hL0d, hDr]; field_simp
  rw [e]
  have h5 : Real.sqrt 5 ≤ 9 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h6 : r * X ≤ r * (8 * r + 30 * L) := mul_le_mul_of_nonneg_left hX hr0
  have h7 : Real.sqrt 5 * (r * X) / (2 * Real.sqrt (M * C0 * N)) ≤
      9 / 4 * (r * (8 * r + 30 * L)) / (2 * (12 * L ^ 100)) :=
    div_le_div₀ (by positivity) (mul_le_mul h5 h6 (by positivity) (by norm_num)) (by positivity) (by linarith)
  refine h7.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hr2 : r * r ≤ c ^ 2 * L ^ 96 := by
    calc r * r ≤ (c * L ^ 48) * (c * L ^ 48) := mul_le_mul hr hr hr0 (by positivity)
      _ = c ^ 2 * L ^ 96 := by ring
  have hrL : r * L ≤ c * L ^ 49 := by
    calc r * L ≤ (c * L ^ 48) * L := mul_le_mul_of_nonneg_right hr hL0.le
      _ = c * L ^ 49 := by ring
  have h49 : c * L ^ 49 ≤ c ^ 3 * L ^ 96 :=
    mul_le_mul (rb_c_le hc) (pow_le_pow_right₀ hL1 (by norm_num)) (by positivity) (by positivity)
  have h96 : c ^ 2 * L ^ 96 ≤ c ^ 3 * L ^ 96 := mul_le_mul_of_nonneg_right (rb_c2_le hc) (by positivity)
  have hg := rb_gap hc hL 96 4 (by norm_num)
  have e2 : 9 / 4 * (r * (8 * r + 30 * L)) = 18 * (r * r) + 135 / 2 * (r * L) := by ring
  have e3 : 1 / 4000 * (2 * (12 * L ^ 100)) = 3 / 500 * L ^ 100 := by ring
  rw [e2, e3]
  norm_num at hg
  linarith

/-- (f): `γ L₀ √n/R ≤ 1`. -/
lemma rb_term_f (hN0 : 0 < N) (hR0 : 0 < R) (hG0 : 0 < G) (hM : 6 ≤ M) (hC0 : 25 ≤ C0)
    (hγ : γ = R ^ 2 / G) (hL0d : L0 = Real.sqrt 5 * G / (2 * Real.sqrt (M * C0 * N) * R)) :
    γ * L0 * Real.sqrt N / R ≤ 1 := by
  have hMC : 150 ≤ M * C0 := by nlinarith
  have hpos : 0 < Real.sqrt (M * C0 * N) := Real.sqrt_pos.2 (by positivity)
  have e : γ * L0 * Real.sqrt N / R = Real.sqrt 5 * Real.sqrt N / (2 * Real.sqrt (M * C0 * N)) := by
    rw [hγ, hL0d]; field_simp
  rw [e, div_le_one (by positivity), ← Real.sqrt_mul (by norm_num)]
  have e2 : 2 * Real.sqrt (M * C0 * N) = Real.sqrt (4 * (M * C0 * N)) := by
    rw [show (4 : ℝ) * (M * C0 * N) = 2 ^ 2 * (M * C0 * N) by norm_num,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num) (M * C0 * N), Real.sqrt_sq (by norm_num)]
  rw [e2]
  apply Real.sqrt_le_sqrt
  have := mul_le_mul_of_nonneg_right hMC hN0.le
  nlinarith

/-- `T_B ≥ 10`. -/
lemma rb_TB (hL1 : 1 ≤ L) (hN : N = L ^ 200) (hR : L ^ 150 ≤ R) (hG0 : 0 < G) (hG1 : G ≤ 1) (hC0 : 25 ≤ C0)
    (hκ : 1 ≤ κ) (hB0 : 1 ≤ B0) (hB0' : B0 ≤ 2 * L ^ 150) (hγ : γ = R ^ 2 / G)
    (hη : η = G / (C0 * κ ^ 2 * N)) (hT : T = γ / η) : 10 ≤ T / B0 := by
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hC0p : 0 < C0 := by linarith
  have e : T / B0 = R ^ 2 * C0 * κ ^ 2 * L ^ 200 / (G ^ 2 * B0) := by
    rw [hT, hγ, hη, hN]; field_simp
  rw [e, le_div_iff₀ (by positivity)]
  have hG2 : G ^ 2 ≤ 1 := pow_le_one₀ hG0.le hG1
  have h1 : 10 * (G ^ 2 * B0) ≤ 20 * L ^ 150 := by
    have := mul_le_mul hG2 hB0' (by linarith) (by norm_num)
    linarith
  have hR2 : L ^ 300 ≤ R ^ 2 := by
    calc L ^ 300 = (L ^ 150) ^ 2 := by ring
      _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hR 2
  have hκ2 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ
  have h2 : L ^ 300 * 25 * 1 * L ^ 200 ≤ R ^ 2 * C0 * κ ^ 2 * L ^ 200 := by gcongr
  have h3 : L ^ 150 ≤ L ^ 500 := pow_le_pow_right₀ hL1 (by norm_num)
  have e2 : L ^ 300 * 25 * 1 * L ^ 200 = 25 * L ^ 500 := by ring
  rw [e2] at h2
  linarith

/-- `432 C_L² ≤ n`. -/
lemma rb_CL_n (hc : 1 ≤ c) (hL : 10 ^ 12 * c ^ 3 ≤ L) (hN : N = L ^ 200) (hCL2 : CL ^ 2 ≤ 2) :
    432 * CL ^ 2 ≤ N := by
  have hL1 := rb_one_le hc hL
  have h1 : L ≤ L ^ 200 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 200 := pow_le_pow_right₀ hL1 (by norm_num)
  have h2 : 10 ^ 12 ≤ L := le_trans (by nlinarith [one_le_pow₀ (n := 3) hc]) hL
  rw [hN]
  linarith

/-- `r ≤ n^{1/4}`. -/
lemma rb_r_le (hc : 1 ≤ c) (hL : 10 ^ 12 * c ^ 3 ≤ L) (hr : r ≤ c * L ^ 48) : r ≤ L ^ 50 := by
  have hL1 := rb_one_le hc hL
  have hg := rb_gap hc hL 48 2 (by norm_num)
  have h1 : c * L ^ 48 ≤ c ^ 3 * L ^ 48 := mul_le_mul_of_nonneg_right (rb_c_le hc) (by positivity)
  have h2 : 0 ≤ c ^ 3 * L ^ 48 := by positivity
  norm_num at hg
  nlinarith

/-- `384 K r² ≤ n²`. -/
lemma rb_fail_n (hc : 1 ≤ c) (hL : 10 ^ 12 * c ^ 3 ≤ L) (hN : N = L ^ 200) (hr1 : 1 ≤ r)
    (hr : r ≤ c * L ^ 48) (_hK0 : 0 ≤ K) (hK : K ≤ 13 * r) : 384 * K * r ^ 2 ≤ N ^ 2 := by
  have hL1 := rb_one_le hc hL
  have hr0 : 0 ≤ r := by linarith
  have h1 : K * r ^ 2 ≤ 13 * r * r ^ 2 := mul_le_mul_of_nonneg_right hK (by positivity)
  have h2 : r ^ 3 ≤ (c * L ^ 48) ^ 3 := pow_le_pow_left₀ hr0 hr 3
  have hg := rb_gap hc hL 144 1 (by norm_num)
  have h3 : L ^ 145 ≤ L ^ 400 := pow_le_pow_right₀ hL1 (by norm_num)
  have e1 : (c * L ^ 48) ^ 3 = c ^ 3 * L ^ 144 := by ring
  have e2 : 13 * r * r ^ 2 = 13 * r ^ 3 := by ring
  have e3 : N ^ 2 = L ^ 400 := by rw [hN]; ring
  rw [e1] at h2
  rw [e2] at h1
  rw [e3]
  norm_num at hg
  nlinarith

/-- `2200 K r² B₀² ≤ M T`. -/
lemma rb_fail_noise (hc : 1 ≤ c) (hL : 10 ^ 12 * c ^ 3 ≤ L) (hN : N = L ^ 200) (hR : L ^ 150 ≤ R)
    (hG0 : 0 < G) (hG1 : G ≤ 1) (hC0 : 25 ≤ C0) (hκ : 1 ≤ κ) (hM : 6 ≤ M) (hB0 : 0 ≤ B0)
    (hB0' : B0 ≤ 2 * L ^ 150) (hr1 : 1 ≤ r) (hr : r ≤ c * L ^ 48) (_hK0 : 0 ≤ K) (hK : K ≤ 13 * r)
    (hγ : γ = R ^ 2 / G) (hη : η = G / (C0 * κ ^ 2 * N)) (hT : T = γ / η) :
    2200 * K * r ^ 2 * B0 ^ 2 ≤ M * T := by
  have hL1 := rb_one_le hc hL
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hC0p : 0 < C0 := by linarith
  have hr0 : 0 ≤ r := by linarith
  have eT : T * G ^ 2 = R ^ 2 * C0 * κ ^ 2 * L ^ 200 := by
    rw [hT, hγ, hη, hN]; field_simp
  have hT0 : 0 ≤ T := by rw [hT, hγ, hη, hN]; positivity
  have hG2 : G ^ 2 ≤ 1 := pow_le_one₀ hG0.le hG1
  have hT1 : R ^ 2 * C0 * κ ^ 2 * L ^ 200 ≤ T := by
    rw [← eT]; exact mul_le_of_le_one_right hT0 hG2
  have hR2 : L ^ 300 ≤ R ^ 2 := by
    calc L ^ 300 = (L ^ 150) ^ 2 := by ring
      _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hR 2
  have hκ2 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ
  have h2 : L ^ 300 * 25 * 1 * L ^ 200 ≤ R ^ 2 * C0 * κ ^ 2 * L ^ 200 := by gcongr
  have e2 : L ^ 300 * 25 * 1 * L ^ 200 = 25 * L ^ 500 := by ring
  rw [e2] at h2
  have hMT : 6 * (25 * L ^ 500) ≤ M * T := mul_le_mul hM (h2.trans hT1) (by positivity) (by linarith)
  have hB2 : B0 ^ 2 ≤ (2 * L ^ 150) ^ 2 := pow_le_pow_left₀ hB0 hB0' 2
  have h1 : K * r ^ 2 ≤ 13 * r * r ^ 2 := mul_le_mul_of_nonneg_right hK (by positivity)
  have h3 : r ^ 3 ≤ (c * L ^ 48) ^ 3 := pow_le_pow_left₀ hr0 hr 3
  have e1 : (c * L ^ 48) ^ 3 = c ^ 3 * L ^ 144 := by ring
  rw [e1] at h3
  have h4 : K * r ^ 2 * B0 ^ 2 ≤ 13 * (c ^ 3 * L ^ 144) * (4 * L ^ 300) := by
    have e3 : (2 * L ^ 150) ^ 2 = 4 * L ^ 300 := by ring
    rw [e3] at hB2
    have h5 : K * r ^ 2 ≤ 13 * (c ^ 3 * L ^ 144) := by
      have e4 : 13 * r * r ^ 2 = 13 * r ^ 3 := by ring
      rw [e4] at h1
      linarith
    exact mul_le_mul h5 hB2 (by positivity) (by positivity)
  have hg := rb_gap hc hL 444 1 (by norm_num)
  have h6 : L ^ 445 ≤ L ^ 500 := pow_le_pow_right₀ hL1 (by norm_num)
  have e5 : 13 * (c ^ 3 * L ^ 144) * (4 * L ^ 300) = 52 * (c ^ 3 * L ^ 444) := by ring
  rw [e5] at h4
  have h7 : 0 ≤ L ^ 500 := by positivity
  norm_num at hg
  linarith

end Rest

/-- `Regime P` with the powers of `n` written as powers of `L = n^{1/200}`. -/
theorem regime_of_L (P : OctParams) {c L : ℝ} (hc : 1 ≤ c) (hL : 10 ^ 12 * c ^ 3 ≤ L)
    (hN : (P.n : ℝ) = L ^ 200) (h14 : (P.n : ℝ) ^ (1 / 4 : ℝ) = L ^ 50)
    (h34 : (P.n : ℝ) ^ (3 / 4 : ℝ) = L ^ 150)
    (hG0 : 0 < P.G) (hG1 : P.G ≤ 1) (hs0 : 0 < P.s) (hs1 : P.s ≤ 1) (hlag : 1 / P.s ≤ (P.n : ℝ) ^ (1 / 4 : ℝ))
    (hCL0 : 0 < P.CL) (hCL : P.CL ≤ Real.sqrt 2) (hR : L ^ 150 ≤ P.R) (hRD : P.R ≤ P.D)
    (hD : P.D ≤ c * L ^ 240) (hr : P.r ≤ c * L ^ 48) (hrs : P.r ^ 5 * P.s ^ 2 ≤ c * L ^ 196)
    (hC0 : 25 * Real.log (250 * P.CL * P.R / (P.G * Real.sqrt P.n)) ≤ P.C0) (hC0' : 25 ≤ P.C0)
    (hM : 6 ≤ P.M) (hM' : Real.log (40000 * P.r) ≤ P.M) (hB0 : P.B0 = ⌈(P.n : ℝ) ^ (3 / 4 : ℝ)⌉₊)
    (hCpad : 160 * Real.sqrt 5 * Real.pi ≤ P.Cpad) : Regime P := by
  have hL1 := rb_one_le hc hL
  have hR0 : 0 < P.R := lt_of_lt_of_le (by positivity) hR
  have hr1 : 1 ≤ P.D / P.R := (one_le_div hR0).2 hRD
  have hCL2 : P.CL ^ 2 ≤ 2 := by
    calc P.CL ^ 2 ≤ Real.sqrt 2 ^ 2 := pow_le_pow_left₀ hCL0.le hCL 2
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hCL32 : P.CL ≤ 3 / 2 := hCL.trans (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
  have hκ : 1 ≤ P.κ := one_le_one_div hs0 hs1
  have hK : ((P.K : ℕ) : ℝ) ≤ 13 * (P.D / P.R) := rb_K_le hr1
  have hK0 : (0 : ℝ) ≤ (P.K : ℕ) := Nat.cast_nonneg _
  have hB0L : P.B0 = ⌈L ^ 150⌉₊ := by rw [hB0, h34]
  obtain ⟨hB1, hB2⟩ := rb_B0 (one_le_pow₀ hL1) P.B0 hB0L
  have hB01 : (1 : ℝ) ≤ P.B0 := le_trans (one_le_pow₀ hL1) hB1
  have hM6 : (6 : ℝ) ≤ P.M := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < P.n := by rw [hN]; positivity
  exact
    { pos_n := by exact_mod_cast hNpos
      pos_G := hG0
      G_le := hG1
      pos_s := hs0
      s_le := hs1
      lag := hlag
      pos_R := hR0
      R_le_D := hRD
      CL_pos := hCL0
      C0_ge := ⟨hC0, hC0'⟩
      M_ge := ⟨hM, hM'⟩
      B0_eq := hB0
      term_b := rb_term_b hc hL hN hR0 hG0 hCL2 hC0' hκ hK0 hK hr1 hr rfl rfl
      r_le := by rw [h14]; exact rb_r_le hc hL hr
      term_b2 := rb_term_b2 hc hL hN hR0 hG0 hCL2 hC0' hs0 rfl hK0 hK hr1 hrs rfl rfl
      term_c4 := rb_term_c4 hc hL hR0 hG0 hC0' hB1 hr1 hr rfl
      term_c5 := rb_term_c5 hc hL hN hG0 hG1 hR hr1 hr hD hCL0 hCL32 hCL2 hC0' hκ hB01 hB2 hM' rfl rfl rfl rfl
        rfl rfl rfl
      hLU_le := rb_hLU hc hL hN hG0 hG1 hR hCL0 hCL32 hC0' hκ hB01 hB2 rfl rfl rfl rfl
      term_e := rb_term_e hc hL hN hR0 hG0 hr1 hr hK0 hK hM6 hC0' rfl
      term_f := rb_term_f hNpos hR0 hG0 hM6 hC0' rfl rfl
      TB_ge := rb_TB hL1 hN hR hG0 hG1 hC0' hκ hB01 hB2 rfl rfl rfl
      CL_n := rb_CL_n hc hL hN hCL2
      Cpad_ge := hCpad
      fail_n := rb_fail_n hc hL hN hr1 hr hK0 hK
      fail_noise := rb_fail_noise hc hL hN hR hG0 hG1 hC0' hκ hM6 (by positivity) hB2 hr1 hr hK0 hK rfl rfl rfl }

/-- **`Regime` from bounds on the fields.** For every `c`, from a dimension `n₀` that depends on `c` alone, `Regime P`
holds for every `P : OctParams` whose fields satisfy the bounds below; the last four lines are the fields `C0_ge`,
`M_ge`, `B0_eq`, `Cpad_ge` of `Regime`. -/
theorem regime_of_bounds (c : ℝ) : ∃ n0 : ℕ, ∀ P : OctParams, n0 ≤ P.n →
    0 < P.G → P.G ≤ 1 →
    0 < P.s → P.s ≤ 1 → 1 / P.s ≤ (P.n : ℝ) ^ (1 / 4 : ℝ) →
    0 < P.CL → P.CL ≤ Real.sqrt 2 →
    (P.n : ℝ) ^ (3 / 4 : ℝ) ≤ P.R → P.R ≤ P.D → P.D ≤ c * (P.n : ℝ) ^ (6 / 5 : ℝ) →
    P.r ≤ c * (P.n : ℝ) ^ (6 / 25 : ℝ) →
    P.r ^ 5 * P.s ^ 2 ≤ c * (P.n : ℝ) ^ (49 / 50 : ℝ) →
    25 * Real.log (250 * P.CL * P.R / (P.G * Real.sqrt P.n)) ≤ P.C0 → 25 ≤ P.C0 →
    6 ≤ P.M → Real.log (40000 * P.r) ≤ P.M →
    P.B0 = ⌈(P.n : ℝ) ^ (3 / 4 : ℝ)⌉₊ →
    160 * Real.sqrt 5 * Real.pi ≤ P.Cpad →
    Regime P := by
  set c' := max c 1 with hc'_def
  have hc' : 1 ≤ c' := le_max_right _ _
  have hcc : c ≤ c' := le_max_left _ _
  refine ⟨⌈(10 ^ 12 * c' ^ 3) ^ 200⌉₊, fun P hn hG0 hG1 hs0 hs1 hlag hCL0 hCL hR hRD hD hr hrs hC0 hC0' hM hM'
    hB0 hCpad => ?_⟩
  have hN0 : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
  have hpow : ∀ (k : ℕ) (a : ℝ), a = k / 200 → (P.n : ℝ) ^ a = ((P.n : ℝ) ^ (1 / 200 : ℝ)) ^ k := by
    intro k a ha
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0, ha]
    ring_nf
  have hNL : (P.n : ℝ) = ((P.n : ℝ) ^ (1 / 200 : ℝ)) ^ 200 := by
    rw [← hpow 200 1 (by norm_num), Real.rpow_one]
  have hA0 : (0 : ℝ) ≤ 10 ^ 12 * c' ^ 3 := by positivity
  have hL : 10 ^ 12 * c' ^ 3 ≤ (P.n : ℝ) ^ (1 / 200 : ℝ) := by
    have h1 : (10 ^ 12 * c' ^ 3) ^ 200 ≤ (P.n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 200 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hA0, show ((200 : ℕ) : ℝ) * (1 / 200) = 1 by norm_num,
      Real.rpow_one] at h2
  have hLp : (0 : ℝ) ≤ (P.n : ℝ) ^ (1 / 200 : ℝ) := Real.rpow_nonneg hN0 _
  refine regime_of_L P hc' hL hNL (hpow 50 _ (by norm_num)) (hpow 150 _ (by norm_num)) hG0 hG1 hs0 hs1 hlag
    hCL0 hCL (by rw [← hpow 150 (3 / 4) (by norm_num)]; exact hR) hRD ?_ ?_ ?_ hC0 hC0' hM hM' hB0 hCpad
  · rw [← hpow 240 (6 / 5) (by norm_num)]
    exact hD.trans (mul_le_mul_of_nonneg_right hcc (Real.rpow_nonneg hN0 _))
  · rw [← hpow 48 (6 / 25) (by norm_num)]
    exact hr.trans (mul_le_mul_of_nonneg_right hcc (Real.rpow_nonneg hN0 _))
  · rw [← hpow 196 (49 / 50) (by norm_num)]
    exact hrs.trans (mul_le_mul_of_nonneg_right hcc (Real.rpow_nonneg hN0 _))

end BcoDim.Oct30.Count
