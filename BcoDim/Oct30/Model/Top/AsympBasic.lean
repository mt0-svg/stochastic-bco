/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Polylogarithmic absorption

On the range `exp(-D^{c₁}) ≤ G` of the middle range, `ℓ = log(2D/G)` is at most `(2 + 1/c₁) D^{c₁}`, so a factor
`K D^α ℓ^j` is eventually below `D^β` when `α + j c₁ < β`.
-/

open Real

namespace BcoDim.Oct30.TopOct

/-- `log(2D/G) ≤ (2 + 1/c₁) D^{c₁}` when `exp(-D^{c₁}) ≤ G`. -/
lemma ell_le_rpow {c1 : ℝ} (hc1 : 0 < c1) {D : ℕ} (hD : 1 ≤ D) {G : ℝ} (hG : 0 < G)
    (hexp : exp (-(D : ℝ) ^ c1) ≤ G) : log (2 * D / G) ≤ (2 + 1 / c1) * (D : ℝ) ^ c1 := by
  have hDr : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hx1 : (1 : ℝ) ≤ (D : ℝ) ^ c1 := Real.one_le_rpow hDr hc1.le
  have hlogG : -((D : ℝ) ^ c1) ≤ log G := (Real.le_log_iff_exp_le hG).2 hexp
  have hlogD : log (D : ℝ) ≤ (D : ℝ) ^ c1 / c1 := Real.log_le_rpow_div hDpos.le hc1
  have hlog2 : log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hsplit : log (2 * D / G) = log 2 + log D - log G := by
    rw [Real.log_div (mul_pos (by norm_num : (0 : ℝ) < 2) hDpos).ne' hG.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hDpos.ne']
  have hexpand : (2 + 1 / c1) * (D : ℝ) ^ c1 = 2 * (D : ℝ) ^ c1 + (D : ℝ) ^ c1 / c1 := by
    ring
  rw [hsplit, hexpand]
  linarith

/-- `1 ≤ log(2D/G)` for `D ≥ 2` and `0 < G ≤ 1`. -/
lemma one_le_ell {D : ℕ} (hD : 2 ≤ D) {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) : 1 ≤ log (2 * D / G) := by
  have hDr : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hge : (4 : ℝ) ≤ 2 * D / G := by
    rw [le_div_iff₀ hG]
    linarith
  have hmul : log ((2 : ℝ) * 2) = log 2 + log 2 := Real.log_mul (by norm_num) (by norm_num)
  have h22 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h22] at hmul
  have h2 : 1 - (2 : ℝ)⁻¹ ≤ log 2 := Real.one_sub_inv_le_log_of_pos two_pos
  have h2i : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [h2i] at h2
  have hmono : log 4 ≤ log (2 * D / G) := Real.log_le_log (by norm_num) hge
  linarith

/-- Every constant is eventually below `D^ε`. -/
lemma eventually_le_rpow (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → K ≤ (D : ℝ) ^ ε := by
  obtain ⟨D0, hD0⟩ := exists_nat_gt ((max K 1) ^ (1 / ε))
  refine ⟨D0, fun D hD => ?_⟩
  have hM : (0 : ℝ) < max K 1 := lt_of_lt_of_le one_pos (le_max_right K 1)
  have hD0' : (D0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDr : (max K 1) ^ (1 / ε) ≤ (D : ℝ) := le_trans hD0.le hD0'
  have h1 : ((max K 1) ^ (1 / ε)) ^ ε ≤ (D : ℝ) ^ ε :=
    Real.rpow_le_rpow (Real.rpow_nonneg hM.le _) hDr hε.le
  have h2 : ((max K 1) ^ (1 / ε)) ^ ε = max K 1 := by
    rw [← Real.rpow_mul hM.le, one_div_mul_cancel hε.ne', Real.rpow_one]
  linarith [le_max_left K 1]

/-- Polylogarithmic absorption: `K D^α ℓ^j ≤ D^β` eventually, when `0 ≤ ℓ ≤ A D^{c₁}` and `α + j c₁ < β`. -/
lemma eventually_polylog_le (K A : ℝ) (α β c1 : ℝ) (j : ℕ) (hlt : α + j * c1 < β) :
    ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ A * (D : ℝ) ^ c1 →
      K * (D : ℝ) ^ α * ℓ ^ j ≤ (D : ℝ) ^ β := by
  obtain ⟨D1, hD1⟩ := eventually_le_rpow (max K 0 * A ^ j) (sub_pos.2 hlt)
  refine ⟨max 1 D1, fun D hD ℓ hℓ0 hℓA => ?_⟩
  have hD1' : 1 ≤ D := le_trans (le_max_left _ _) hD
  have hDD1 : D1 ≤ D := le_trans (le_max_right _ _) hD
  have hDpos : (0 : ℝ) < D := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD1'
    linarith
  have hK : max K 0 * A ^ j ≤ (D : ℝ) ^ (β - (α + j * c1)) := hD1 D hDD1
  have hℓpow : ℓ ^ j ≤ A ^ j * (D : ℝ) ^ ((j : ℝ) * c1) := by
    calc ℓ ^ j ≤ (A * (D : ℝ) ^ c1) ^ j := pow_le_pow_left₀ hℓ0 hℓA j
      _ = A ^ j * ((D : ℝ) ^ c1) ^ j := mul_pow _ _ _
      _ = A ^ j * (D : ℝ) ^ ((j : ℝ) * c1) := by
          rw [← Real.rpow_natCast ((D : ℝ) ^ c1) j, ← Real.rpow_mul hDpos.le, mul_comm c1]
  have h1 : K * (D : ℝ) ^ α * ℓ ^ j ≤ max K 0 * (D : ℝ) ^ α * ℓ ^ j := by
    have hKm : K * (D : ℝ) ^ α ≤ max K 0 * (D : ℝ) ^ α :=
      mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.rpow_nonneg hDpos.le α)
    exact mul_le_mul_of_nonneg_right hKm (pow_nonneg hℓ0 j)
  have h2 : max K 0 * (D : ℝ) ^ α * ℓ ^ j
      ≤ max K 0 * (D : ℝ) ^ α * (A ^ j * (D : ℝ) ^ ((j : ℝ) * c1)) :=
    mul_le_mul_of_nonneg_left hℓpow (mul_nonneg (le_max_right K 0) (Real.rpow_nonneg hDpos.le α))
  have h3 : max K 0 * (D : ℝ) ^ α * (A ^ j * (D : ℝ) ^ ((j : ℝ) * c1))
      = (max K 0 * A ^ j) * (D : ℝ) ^ (α + j * c1) := by
    rw [Real.rpow_add hDpos]
    ring
  have h4 : (max K 0 * A ^ j) * (D : ℝ) ^ (α + j * c1)
      ≤ (D : ℝ) ^ (β - (α + j * c1)) * (D : ℝ) ^ (α + j * c1) :=
    mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hDpos.le _)
  have h5 : (D : ℝ) ^ (β - (α + j * c1)) * (D : ℝ) ^ (α + j * c1) = (D : ℝ) ^ β := by
    rw [← Real.rpow_add hDpos, sub_add_cancel]
  calc K * (D : ℝ) ^ α * ℓ ^ j ≤ max K 0 * (D : ℝ) ^ α * ℓ ^ j := h1
    _ ≤ max K 0 * (D : ℝ) ^ α * (A ^ j * (D : ℝ) ^ ((j : ℝ) * c1)) := h2
    _ = (max K 0 * A ^ j) * (D : ℝ) ^ (α + j * c1) := h3
    _ ≤ (D : ℝ) ^ (β - (α + j * c1)) * (D : ℝ) ^ (α + j * c1) := h4
    _ = (D : ℝ) ^ β := h5

end BcoDim.Oct30.TopOct
