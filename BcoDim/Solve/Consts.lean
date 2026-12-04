/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Const.Solve
public import BcoDim.Lib.StochApprox.Spec
public import Mathlib.Tactic.Lemma

/-!
# The constants of the solve

The inequalities between the parameters of the solve that the solve proposition uses, from `SolveParams.Valid`:
the positivity of `t₀`, `t_ς`, `G₂`, `C_L` and `c_cl` and `N₀ ≥ 1`; the rate
`max (G'², t_s ‖Y‖²)/(t + t_s) ≤ t₀ 2^{-l}` of a run after `t ≥ N₀ 2^l` steps (`G' = 2 max(‖a‖, √2 ν) ≤ G₂`,
`‖Y‖ ≤ ρ_v`); the bias of the top level `(t₀ 2^{-L})^{1/2} ≤ b_sv G/(2D)`; the clip's error
`C_L² t₀/(4 c_cl) = b_sv G/(2D)`; the vote's failure `4 ρ_v² e^{-m/8} ≤ t₀/(K n⁵)`; `t_ς^{1/2} = (svA + C_L) t₀^{1/2}`;
and the two averages of the level, `∑ p_k = 1` and `∑ p_k 2^k = 1 + L/2`.
-/

public section

open Real BcoDim.Lib

namespace BcoDim.Solve

variable {V : SolveParams}

theorem tς_pos (hV : V.Valid) : 0 < V.tς := by
  have hK : (1 : ℝ) ≤ (V.K : ℝ) := by exact_mod_cast hV.K_pos
  unfold SolveParams.tς
  exact div_pos (mul_pos (pow_pos hV.σh_pos 2) (pow_pos hV.pos_G 2))
    (mul_pos (pow_pos hV.R0_pos 2) (by linarith))

theorem CLv_pos (hV : V.Valid) : 0 < V.CLv := by
  have h1 : (0 : ℝ) ≤ (V.Lsv : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (1 + √2) * (V.Lsv : ℝ) := mul_nonneg (by positivity) h1
  unfold SolveParams.CLv
  linarith [hV.svB_pos]

theorem t0_pos (hV : V.Valid) : 0 < V.t0 := by
  have hs : 0 < V.svA + V.CLv := by linarith [hV.svA_pos, CLv_pos hV]
  unfold SolveParams.t0
  exact div_pos (tς_pos hV) (pow_pos hs 2)

theorem G2_pos (hV : V.Valid) : 0 < V.G2 := by
  have h : 0 < √2 * V.ν := mul_pos (by positivity) hV.ν_pos
  have h' : 0 < max V.amax (√2 * V.ν) := lt_of_lt_of_le h (le_max_right _ _)
  unfold SolveParams.G2
  linarith

theorem ccl_pos (hV : V.Valid) : 0 < V.ccl := by
  have h1 : 0 < V.CLv := CLv_pos hV
  have h2 : 0 < V.t0 := t0_pos hV
  unfold SolveParams.ccl
  exact div_pos (mul_pos (mul_pos (pow_pos h1 2) h2) hV.D_pos)
    (mul_pos (mul_pos (by norm_num) hV.bsv_pos) hV.pos_G)

theorem one_le_N0 (hV : V.Valid) : 1 ≤ V.N0 := by
  have hs : 0 < V.svA + V.CLv := by linarith [hV.svA_pos, CLv_pos hV]
  have hpos : 0 < V.G2 ^ 2 * (V.svA + V.CLv) ^ 2 / V.tς :=
    div_pos (mul_pos (pow_pos (G2_pos hV) 2) (pow_pos hs 2)) (tς_pos hV)
  have h : (0 : ℝ) < (V.N0 : ℝ) := lt_of_lt_of_le hpos hV.N0_ge
  have h' : 0 < V.N0 := by exact_mod_cast h
  omega

theorem one_le_Kn (hV : V.Valid) : 1 ≤ (V.K : ℝ) * (V.n : ℝ) ^ 5 := by
  have hK : (1 : ℝ) ≤ (V.K : ℝ) := by exact_mod_cast hV.K_pos
  have hn : (1 : ℝ) ≤ (V.n : ℝ) := by exact_mod_cast hV.pos_n
  have hn5 : (1 : ℝ) ≤ (V.n : ℝ) ^ 5 := one_le_pow₀ hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hn5)]

/-- `G₂² ≤ t₀ N₀`: the batch covers the oracle's bound at the constant `t₀`. -/
private lemma G2sq_le_t0_N0 (hV : V.Valid) : V.G2 ^ 2 ≤ V.t0 * V.N0 := by
  have hs : 0 < V.svA + V.CLv := by linarith [hV.svA_pos, CLv_pos hV]
  have ht : V.tς ≠ 0 := (tς_pos hV).ne'
  have hs' : V.svA + V.CLv ≠ 0 := hs.ne'
  have key : V.G2 ^ 2 = (V.G2 ^ 2 * (V.svA + V.CLv) ^ 2 / V.tς) * V.t0 := by
    unfold SolveParams.t0
    field_simp
  calc V.G2 ^ 2 = (V.G2 ^ 2 * (V.svA + V.CLv) ^ 2 / V.tς) * V.t0 := key
    _ ≤ V.N0 * V.t0 := mul_le_mul_of_nonneg_right hV.N0_ge (t0_pos hV).le
    _ = V.t0 * V.N0 := mul_comm _ _

/-- The constants of a run are at most `G₂²`, for an input of norm `A ≤ a_max` and a solution of norm `B ≤ ρ_v`. -/
theorem sq_le_G2sq (hV : V.Valid) {A B : ℝ} (hA : A ≤ V.amax) (hB0 : 0 ≤ B) (hB : B ≤ V.ρv) :
    (2 * max A (√2 * V.ν)) ^ 2 ≤ V.G2 ^ 2 ∧ (V.ts : ℝ) * B ^ 2 ≤ V.G2 ^ 2 := by
  have hν : 0 ≤ √2 * V.ν := mul_nonneg (Real.sqrt_nonneg _) hV.ν_pos.le
  have hmax : max A (√2 * V.ν) ≤ max V.amax (√2 * V.ν) := max_le_max hA le_rfl
  have hmax0 : 0 ≤ max A (√2 * V.ν) := le_max_of_le_right hν
  have hG2' : 2 * max A (√2 * V.ν) ≤ V.G2 := by
    unfold SolveParams.G2
    linarith
  have hA2 : (2 * max A (√2 * V.ν)) ^ 2 ≤ V.G2 ^ 2 :=
    pow_le_pow_left₀ (by linarith) hG2' 2
  have hB2 : (V.ts : ℝ) * B ^ 2 ≤ V.G2 ^ 2 := by
    have hρ : 0 < V.ρv ^ 2 := pow_pos hV.ρv_pos 2
    have hρne : V.ρv ≠ 0 := hV.ρv_pos.ne'
    have hBsq : B ^ 2 ≤ V.ρv ^ 2 := pow_le_pow_left₀ hB0 hB 2
    have hts0 : (0 : ℝ) ≤ V.ts := Nat.cast_nonneg _
    have hdiv : (V.G2 ^ 2 / V.ρv ^ 2) * V.ρv ^ 2 = V.G2 ^ 2 := by
      field_simp
    calc (V.ts : ℝ) * B ^ 2 ≤ (V.ts : ℝ) * V.ρv ^ 2 := mul_le_mul_of_nonneg_left hBsq hts0
      _ ≤ (V.G2 ^ 2 / V.ρv ^ 2) * V.ρv ^ 2 := mul_le_mul_of_nonneg_right hV.ts_le hρ.le
      _ = V.G2 ^ 2 := hdiv
  exact ⟨hA2, hB2⟩

/-- The rate of a run after `t ≥ N₀ 2^l` steps, for an input of norm `A ≤ a_max` and a solution of norm `B ≤ ρ_v`. -/
theorem rate_le (hV : V.Valid) {A B : ℝ} (hA : A ≤ V.amax) (hB0 : 0 ≤ B) (hB : B ≤ V.ρv)
    (l t : ℕ) (ht : V.N0 * 2 ^ l ≤ t) :
    max ((2 * max A (√2 * V.ν)) ^ 2) ((V.ts : ℝ) * B ^ 2) / ((t + V.ts : ℕ) : ℝ) ≤ V.t0 * (2 : ℝ)⁻¹ ^ l := by
  have hν : 0 ≤ √2 * V.ν := mul_nonneg (Real.sqrt_nonneg _) hV.ν_pos.le
  have hmax : max A (√2 * V.ν) ≤ max V.amax (√2 * V.ν) := max_le_max hA le_rfl
  have hmax0 : 0 ≤ max A (√2 * V.ν) := le_max_of_le_right hν
  have hG2' : 2 * max A (√2 * V.ν) ≤ V.G2 := by
    unfold SolveParams.G2
    linarith
  have hA2 : (2 * max A (√2 * V.ν)) ^ 2 ≤ V.G2 ^ 2 :=
    pow_le_pow_left₀ (by linarith) hG2' 2
  have hB2 : (V.ts : ℝ) * B ^ 2 ≤ V.G2 ^ 2 := by
    have hρ : 0 < V.ρv ^ 2 := pow_pos hV.ρv_pos 2
    have hρne : V.ρv ≠ 0 := hV.ρv_pos.ne'
    have hBsq : B ^ 2 ≤ V.ρv ^ 2 := pow_le_pow_left₀ hB0 hB 2
    have hts0 : (0 : ℝ) ≤ V.ts := Nat.cast_nonneg _
    have hdiv : (V.G2 ^ 2 / V.ρv ^ 2) * V.ρv ^ 2 = V.G2 ^ 2 := by
      field_simp
    calc (V.ts : ℝ) * B ^ 2 ≤ (V.ts : ℝ) * V.ρv ^ 2 := mul_le_mul_of_nonneg_left hBsq hts0
      _ ≤ (V.G2 ^ 2 / V.ρv ^ 2) * V.ρv ^ 2 := mul_le_mul_of_nonneg_right hV.ts_le hρ.le
      _ = V.G2 ^ 2 := hdiv
  have hnum : max ((2 * max A (√2 * V.ν)) ^ 2) ((V.ts : ℝ) * B ^ 2) ≤ V.G2 ^ 2 := max_le hA2 hB2
  have hN1 : (1 : ℝ) ≤ V.N0 := by exact_mod_cast one_le_N0 hV
  have h2l : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  have hNl : (V.N0 : ℝ) * 2 ^ l ≤ (t : ℝ) := by exact_mod_cast ht
  have hcast : ((t + V.ts : ℕ) : ℝ) = (t : ℝ) + (V.ts : ℝ) := Nat.cast_add t V.ts
  have hts0 : (0 : ℝ) ≤ V.ts := Nat.cast_nonneg _
  have hD : (V.N0 : ℝ) * 2 ^ l ≤ ((t + V.ts : ℕ) : ℝ) := by
    rw [hcast]
    linarith
  have hNl0 : (0 : ℝ) < (V.N0 : ℝ) * 2 ^ l := mul_pos (by linarith) (by linarith)
  have hDpos : (0 : ℝ) < ((t + V.ts : ℕ) : ℝ) := lt_of_lt_of_le hNl0 hD
  have hpq : (2 : ℝ)⁻¹ ^ l * 2 ^ l = 1 := by
    rw [← mul_pow]
    norm_num
  have ht0 : 0 ≤ V.t0 * (2 : ℝ)⁻¹ ^ l := mul_nonneg (t0_pos hV).le (by positivity)
  rw [div_le_iff₀ hDpos]
  calc max ((2 * max A (√2 * V.ν)) ^ 2) ((V.ts : ℝ) * B ^ 2)
      ≤ V.G2 ^ 2 := hnum
    _ ≤ V.t0 * V.N0 := G2sq_le_t0_N0 hV
    _ = V.t0 * (2 : ℝ)⁻¹ ^ l * ((V.N0 : ℝ) * 2 ^ l) := by
        rw [show V.t0 * (2 : ℝ)⁻¹ ^ l * ((V.N0 : ℝ) * 2 ^ l)
            = V.t0 * V.N0 * ((2 : ℝ)⁻¹ ^ l * 2 ^ l) by ring, hpq, mul_one]
    _ ≤ V.t0 * (2 : ℝ)⁻¹ ^ l * ((t + V.ts : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hD ht0

/-- The bias of the top level. -/
theorem sqrt_top_le (hV : V.Valid) : √(V.t0 * (2 : ℝ)⁻¹ ^ V.Lsv) ≤ V.bsv * V.G / (2 * V.D) := by
  have hbG : 0 < V.bsv * V.G := mul_pos hV.bsv_pos hV.pos_G
  have hD : 0 < V.D := hV.D_pos
  have h2D : (0 : ℝ) < (2 * V.D) ^ 2 := pow_pos (by linarith) 2
  have hpq : (2 : ℝ)⁻¹ ^ V.Lsv * 2 ^ V.Lsv = 1 := by
    rw [← mul_pow]
    norm_num
  have hp : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ V.Lsv := by positivity
  have h := hV.Lsv_ok
  rw [div_le_iff₀ (pow_pos hbG 2)] at h
  have h2 : (2 : ℝ)⁻¹ ^ V.Lsv * (4 * V.t0 * V.D ^ 2)
      ≤ (2 : ℝ)⁻¹ ^ V.Lsv * (2 ^ V.Lsv * (V.bsv * V.G) ^ 2) :=
    mul_le_mul_of_nonneg_left h hp
  have hkey : V.t0 * (2 : ℝ)⁻¹ ^ V.Lsv ≤ (V.bsv * V.G / (2 * V.D)) ^ 2 := by
    rw [div_pow, le_div_iff₀ h2D]
    calc V.t0 * (2 : ℝ)⁻¹ ^ V.Lsv * (2 * V.D) ^ 2
        = (2 : ℝ)⁻¹ ^ V.Lsv * (4 * V.t0 * V.D ^ 2) := by ring
      _ ≤ (2 : ℝ)⁻¹ ^ V.Lsv * (2 ^ V.Lsv * (V.bsv * V.G) ^ 2) := h2
      _ = (V.bsv * V.G) ^ 2 := by rw [← mul_assoc, hpq, one_mul]
  calc √(V.t0 * (2 : ℝ)⁻¹ ^ V.Lsv) ≤ √((V.bsv * V.G / (2 * V.D)) ^ 2) := Real.sqrt_le_sqrt hkey
    _ = V.bsv * V.G / (2 * V.D) := Real.sqrt_sq (div_nonneg hbG.le (by linarith))

/-- The clip's error. -/
theorem clip_err_eq (hV : V.Valid) : V.CLv ^ 2 * V.t0 / (4 * V.ccl) = V.bsv * V.G / (2 * V.D) := by
  have h1 : V.CLv ≠ 0 := (CLv_pos hV).ne'
  have h2 : V.t0 ≠ 0 := (t0_pos hV).ne'
  have h3 : V.D ≠ 0 := hV.D_pos.ne'
  have h4 : V.bsv ≠ 0 := hV.bsv_pos.ne'
  have h5 : V.G ≠ 0 := hV.pos_G.ne'
  unfold SolveParams.ccl
  field_simp
  ring

/-- The vote's failure before the constants: `exp(-m_sv/8) ≤ (t₀/(4 ρ_v²))/(K n⁵)`. -/
private lemma exp_msv_bound (hV : V.Valid) :
    exp (-(V.msv : ℝ) / 8) ≤ (4 * V.ρv ^ 2 / V.t0)⁻¹ / ((V.K : ℝ) * (V.n : ℝ) ^ 5) := by
  have hX : 0 < 4 * V.ρv ^ 2 / V.t0 :=
    div_pos (mul_pos (by norm_num) (pow_pos hV.ρv_pos 2)) (t0_pos hV)
  have hY : 0 < (V.K : ℝ) * (V.n : ℝ) ^ 5 := by linarith [one_le_Kn hV]
  have hm : -(V.msv : ℝ) / 8 ≤ -Real.log (4 * V.ρv ^ 2 / V.t0) - Real.log ((V.K : ℝ) * (V.n : ℝ) ^ 5) := by
    have := hV.msv_ge
    linarith
  calc exp (-(V.msv : ℝ) / 8)
      ≤ exp (-Real.log (4 * V.ρv ^ 2 / V.t0) - Real.log ((V.K : ℝ) * (V.n : ℝ) ^ 5)) :=
        Real.exp_le_exp.mpr hm
    _ = (4 * V.ρv ^ 2 / V.t0)⁻¹ / ((V.K : ℝ) * (V.n : ℝ) ^ 5) := by
        rw [Real.exp_sub, Real.exp_neg, Real.exp_log hX, Real.exp_log hY]

/-- The vote's failure, weighted by the square of its range. -/
theorem vote_exp_le (hV : V.Valid) : 4 * V.ρv ^ 2 * exp (-(V.msv : ℝ) / 8) ≤ V.t0 / (V.K * (V.n : ℝ) ^ 5) := by
  have hY : 0 < (V.K : ℝ) * (V.n : ℝ) ^ 5 := by linarith [one_le_Kn hV]
  have hK0 : (V.K : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hY
    exact lt_irrefl _ hY
  have hn0 : (V.n : ℝ) ≠ 0 := by
    intro h0
    rw [h0] at hY
    simp at hY
  have hρ : 0 < 4 * V.ρv ^ 2 := mul_pos (by norm_num) (pow_pos hV.ρv_pos 2)
  have hρv : V.ρv ≠ 0 := hV.ρv_pos.ne'
  have ht : V.t0 ≠ 0 := (t0_pos hV).ne'
  calc 4 * V.ρv ^ 2 * exp (-(V.msv : ℝ) / 8)
      ≤ 4 * V.ρv ^ 2 * ((4 * V.ρv ^ 2 / V.t0)⁻¹ / ((V.K : ℝ) * (V.n : ℝ) ^ 5)) :=
        mul_le_mul_of_nonneg_left (exp_msv_bound hV) hρ.le
    _ = V.t0 / (V.K * (V.n : ℝ) ^ 5) := by
        field_simp

/-- The vote's failure when `t₀ ≤ 4 ρ_v²`. -/
theorem exp_msv_le (hV : V.Valid) (h : V.t0 ≤ 4 * V.ρv ^ 2) :
    exp (-(V.msv : ℝ) / 8) ≤ 1 / (V.K * (V.n : ℝ) ^ 5) := by
  have hX : (4 * V.ρv ^ 2 / V.t0)⁻¹ ≤ 1 := by
    rw [inv_div, div_le_one₀ (mul_pos (by norm_num) (pow_pos hV.ρv_pos 2))]
    exact h
  have hY : 0 < (V.K : ℝ) * (V.n : ℝ) ^ 5 := by linarith [one_le_Kn hV]
  calc exp (-(V.msv : ℝ) / 8)
      ≤ (4 * V.ρv ^ 2 / V.t0)⁻¹ / ((V.K : ℝ) * (V.n : ℝ) ^ 5) := exp_msv_bound hV
    _ ≤ 1 / ((V.K : ℝ) * (V.n : ℝ) ^ 5) := by
        gcongr

theorem sqrt_tς_eq (hV : V.Valid) : √V.tς = (V.svA + V.CLv) * √V.t0 := by
  have hs : 0 < V.svA + V.CLv := by linarith [hV.svA_pos, CLv_pos hV]
  have hs' : V.svA + V.CLv ≠ 0 := hs.ne'
  have h : V.tς = (V.svA + V.CLv) ^ 2 * V.t0 := by
    unfold SolveParams.t0
    field_simp
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]

/-- Auxiliary: `∑_{k<L} 2^{-(k+1)} + 2^{-L} = 1`. -/
private lemma sum_half_pow_aux (L : ℕ) :
    ∑ k ∈ Finset.range L, (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ L = 1 := by
  induction L with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    have h : (2 : ℝ)⁻¹ ^ (m + 1) * 2 = (2 : ℝ)⁻¹ ^ m := by
      rw [pow_succ]
      field_simp
    linear_combination ih + h

/-- The mean of `2^Λ`: `∑_{k ≤ L} p_k 2^k = 1 + L/2`. -/
theorem sum_rtLaw_mul_two_pow (L : ℕ) :
    ∑ k ∈ Finset.range (L + 1), rtLaw L k * (2 : ℝ) ^ k = 1 + (L : ℝ) / 2 := by
  rw [Finset.sum_range_succ]
  have hlt : ∀ k ∈ Finset.range L, rtLaw L k * (2 : ℝ) ^ k = 2⁻¹ := by
    intro k hk
    have hkL : k < L := Finset.mem_range.mp hk
    have h2 : (2 : ℝ)⁻¹ ^ k * 2 ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    unfold rtLaw
    simp only [hkL, ↓reduceIte]
    calc (2 : ℝ)⁻¹ ^ (k + 1) * 2 ^ k = 2⁻¹ * ((2 : ℝ)⁻¹ ^ k * 2 ^ k) := by ring
      _ = 2⁻¹ := by rw [h2, mul_one]
  have hL : rtLaw L L * (2 : ℝ) ^ L = 1 := by
    have h2 : (2 : ℝ)⁻¹ ^ L * 2 ^ L = 1 := by
      rw [← mul_pow]
      norm_num
    unfold rtLaw
    simp only [lt_irrefl, ↓reduceIte, h2]
  rw [Finset.sum_congr rfl hlt, Finset.sum_const, Finset.card_range, hL, nsmul_eq_mul]
  ring

/-- The weights of the level sum to one. -/
theorem sum_rtLaw_eq_one (L : ℕ) : ∑ k ∈ Finset.range (L + 1), rtLaw L k = 1 := by
  rw [Finset.sum_range_succ]
  have hlt : ∀ k ∈ Finset.range L, rtLaw L k = (2 : ℝ)⁻¹ ^ (k + 1) := by
    intro k hk
    unfold rtLaw
    simp only [Finset.mem_range.mp hk, ↓reduceIte]
  have hL : rtLaw L L = (2 : ℝ)⁻¹ ^ L := by
    unfold rtLaw
    simp only [lt_irrefl, ↓reduceIte]
  rw [Finset.sum_congr rfl hlt, hL]
  exact sum_half_pow_aux L

end BcoDim.Solve
