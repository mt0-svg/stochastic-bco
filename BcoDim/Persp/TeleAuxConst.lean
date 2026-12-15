/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Levels

/-!
# The constants of Lemma "The telescoping sum"

The law `π` of the telescoping level is positive on every level in the regime; the top accuracy satisfies
`ε_{j₁}^{1/2} ≤ c/K` (`2^{j₁} ≥ (K/c)²`); and the second-moment sum
`Σ_{j₀ < j ≤ j₁} π_j (2 ε_{j₀} + 4 π_j⁻² (ε_j + ε_{j-1}))` is at most `2 ε_{j₀} (1 + 6 (j₁ - j₀)) ≤ c/K`, by
`(ε_j + ε_{j-1})/π_j ≤ 3 ε_{j₀}` and `2^{j₀} ≥ 2 (1 + 6 j₁) K/c`.
-/

@[expose] public section

namespace BcoDim.Persp.TeleAux

/-- The weights of the level law are positive in the regime. -/
theorem piJ_pos (P : PSParams) (hR : P.Regime) (j : ℕ) : 0 < P.πJ j := by
  have hD := psLevels_aux_D P.j0 P.j1 hR.j_lt
  unfold PSParams.πJ
  exact div_pos (pow_pos (by norm_num) _) (by linarith)

/-- The top level satisfies `(K/c)² ≤ 2^{j₁}`. -/
theorem sq_le_pow_j1 (P : PSParams) (hP : P.Valid) : ((P.K : ℝ) / P.c) ^ 2 ≤ (2 : ℝ) ^ P.j1 := by
  have hc := hP.c_pos
  have hK := psLevels_aux_K_pos P hP
  have hq : (1 : ℝ) ≤ (P.K : ℝ) / P.c := by
    rw [le_div_iff₀ hc]
    linarith [hP.c_le, psLevels_aux_K_ge P hP]
  have hnn : 0 ≤ Real.logb 2 ((P.K : ℝ) / P.c) := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hq
  have hlog : Real.logb 2 (((P.K : ℝ) / P.c) ^ 2) = 2 * Real.logb 2 ((P.K : ℝ) / P.c) := by
    rw [Real.logb_pow]
    push_cast
    ring
  have hj1 : Real.logb 2 (((P.K : ℝ) / P.c) ^ 2) ≤ (P.j1 : ℝ) := by
    rw [hlog]
    unfold PSParams.j1
    exact Nat.le_ceil _
  exact psLevels_aux_le_pow _ (pow_pos (div_pos hK hc) 2) P.j1 hj1

/-- The top accuracy: `ε_{j₁}^{1/2} ≤ c/K`. -/
theorem sqrt_eps_j1_le (P : PSParams) (hP : P.Valid) : √(P.ε P.j1) ≤ P.c / (P.K : ℝ) := by
  have hc := hP.c_pos
  have hK := psLevels_aux_K_pos P hP
  have hc' : (P.c : ℝ) ≠ 0 := hc.ne'
  have hK' : (P.K : ℝ) ≠ 0 := hK.ne'
  have hpow := sq_le_pow_j1 P hP
  have hE := psLevels_aux_eps_pow P P.j1
  have hε0 := psLevels_aux_eps_pos P P.j1
  have hq : 0 < ((P.K : ℝ) / P.c) ^ 2 := pow_pos (div_pos hK hc) 2
  have hinv : ((P.c : ℝ) / (P.K : ℝ)) ^ 2 * ((P.K : ℝ) / P.c) ^ 2 = 1 := by
    field_simp
  have hle : P.ε P.j1 ≤ ((P.c : ℝ) / (P.K : ℝ)) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hq
    calc P.ε P.j1 * ((P.K : ℝ) / P.c) ^ 2 ≤ P.ε P.j1 * (2 : ℝ) ^ P.j1 :=
          mul_le_mul_of_nonneg_left hpow hε0.le
      _ = 1 := hE
      _ = ((P.c : ℝ) / (P.K : ℝ)) ^ 2 * ((P.K : ℝ) / P.c) ^ 2 := hinv.symm
  calc √(P.ε P.j1) ≤ √(((P.c : ℝ) / (P.K : ℝ)) ^ 2) := Real.sqrt_le_sqrt hle
    _ = P.c / (P.K : ℝ) := Real.sqrt_sq (div_nonneg hc.le hK.le)

/-- On `(j₀, j₁]` the ratio `(ε_j + ε_{j-1})/π_j` is at most `3 ε_{j₀}`. -/
theorem ratio_le (P : PSParams) (hR : P.Regime) (j : ℕ) (hj : j ∈ Finset.Ioc P.j0 P.j1) :
    (P.ε j + P.ε (j - 1)) / P.πJ j ≤ 3 * P.ε P.j0 := by
  rw [Finset.mem_Ioc] at hj
  obtain ⟨hj0, _⟩ := hj
  have hD := psLevels_aux_D P.j0 P.j1 hR.j_lt
  have hDpos : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ (P.j1 - P.j0) := by linarith
  have hDle : 1 - (2 : ℝ)⁻¹ ^ (P.j1 - P.j0) ≤ 1 := by
    have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (P.j1 - P.j0) := pow_nonneg (by norm_num) _
    linarith
  have hprev : P.ε (j - 1) = 2 * P.ε j := by
    have h := psLevels_aux_eps_succ P (j - 1)
    rw [show j - 1 + 1 = j by omega] at h
    rw [h]
    ring
  have hsplit : P.ε j = P.ε P.j0 * (2 : ℝ)⁻¹ ^ (j - P.j0) := by
    unfold PSParams.ε
    rw [← pow_add]
    congr 1
    omega
  have hx : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j - P.j0) := pow_pos (by norm_num) _
  have hsum : P.ε j + P.ε (j - 1) = 3 * P.ε P.j0 * (2 : ℝ)⁻¹ ^ (j - P.j0) := by
    rw [hprev, hsplit]
    ring
  have key : 3 * P.ε P.j0 * (2 : ℝ)⁻¹ ^ (j - P.j0) /
      ((2 : ℝ)⁻¹ ^ (j - P.j0) / (1 - (2 : ℝ)⁻¹ ^ (P.j1 - P.j0))) =
        3 * P.ε P.j0 * (1 - (2 : ℝ)⁻¹ ^ (P.j1 - P.j0)) := by
    have hxne := hx.ne'
    have hDne := hDpos.ne'
    field_simp
  rw [hsum]
  unfold PSParams.πJ
  rw [key]
  have hε0 := psLevels_aux_eps_pos P P.j0
  have h12 : 0 ≤ 3 * P.ε P.j0 := by linarith
  exact mul_le_of_le_one_right h12 hDle

/-- Each term of the second-moment sum is at most `2 ε_{j₀} π_j + 12 ε_{j₀}`. -/
theorem term_le (P : PSParams) (hR : P.Regime) (j : ℕ) (hj : j ∈ Finset.Ioc P.j0 P.j1) :
    P.πJ j * (2 * P.ε P.j0 + 4 * ((P.πJ j)⁻¹) ^ 2 * (P.ε j + P.ε (j - 1))) ≤
      2 * P.ε P.j0 * P.πJ j + 12 * P.ε P.j0 := by
  have hp : 0 < P.πJ j := piJ_pos P hR j
  have hr := ratio_le P hR j hj
  have hinv : P.πJ j * (P.πJ j)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have e : P.πJ j * (2 * P.ε P.j0 + 4 * ((P.πJ j)⁻¹) ^ 2 * (P.ε j + P.ε (j - 1))) =
      2 * P.ε P.j0 * P.πJ j + 4 * ((P.ε j + P.ε (j - 1)) / P.πJ j) := by
    rw [div_eq_mul_inv]
    linear_combination (4 * (P.ε j + P.ε (j - 1)) * (P.πJ j)⁻¹) * hinv
  rw [e]
  linarith

/-- The base level satisfies `2 ε_{j₀} (1 + 6 j₁) ≤ c/K`. -/
theorem base_le (P : PSParams) (hP : P.Valid) :
    2 * P.ε P.j0 * (1 + 6 * (P.j1 : ℝ)) ≤ P.c / (P.K : ℝ) := by
  have hc := hP.c_pos
  have hK := psLevels_aux_K_pos P hP
  have hc' : (P.c : ℝ) ≠ 0 := hc.ne'
  have hK' : (P.K : ℝ) ≠ 0 := hK.ne'
  have hj1 : (0 : ℝ) ≤ P.j1 := Nat.cast_nonneg _
  have hy : 0 < 2 * (1 + 6 * (P.j1 : ℝ)) * (P.K : ℝ) / P.c :=
    div_pos (mul_pos (mul_pos two_pos (by linarith)) hK) hc
  have hpow : 2 * (1 + 6 * (P.j1 : ℝ)) * (P.K : ℝ) / P.c ≤ (2 : ℝ) ^ P.j0 :=
    psLevels_aux_le_pow _ hy P.j0 (psLevels_aux_j0_ge P)
  have hε0 := psLevels_aux_eps_pos P P.j0
  have hE := psLevels_aux_eps_pow P P.j0
  have h1 : P.ε P.j0 * (2 * (1 + 6 * (P.j1 : ℝ)) * (P.K : ℝ) / P.c) ≤ 1 := by
    calc P.ε P.j0 * (2 * (1 + 6 * (P.j1 : ℝ)) * (P.K : ℝ) / P.c)
        ≤ P.ε P.j0 * (2 : ℝ) ^ P.j0 := mul_le_mul_of_nonneg_left hpow hε0.le
      _ = 1 := hE
  have h2 : P.ε P.j0 * (2 * (1 + 6 * (P.j1 : ℝ)) * (P.K : ℝ) / P.c) * ((P.c : ℝ) / P.K) =
      2 * P.ε P.j0 * (1 + 6 * (P.j1 : ℝ)) := by
    field_simp
  have h3 := mul_le_mul_of_nonneg_right h1 (div_nonneg hc.le hK.le)
  rw [h2, one_mul] at h3
  exact h3

/-- The second-moment sum of Lemma "The telescoping sum" is at most `c/K`. -/
theorem sq_sum_le (P : PSParams) (hP : P.Valid) (hR : P.Regime) :
    ∑ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j * (2 * P.ε P.j0 + 4 * ((P.πJ j)⁻¹) ^ 2 * (P.ε j + P.ε (j - 1))) ≤
      P.c / (P.K : ℝ) := by
  have hε0 := psLevels_aux_eps_pos P P.j0
  have hcast : ((P.j1 - P.j0 : ℕ) : ℝ) ≤ (P.j1 : ℝ) := by exact_mod_cast Nat.sub_le P.j1 P.j0
  have h12 : 0 ≤ 12 * P.ε P.j0 := by linarith
  calc ∑ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j * (2 * P.ε P.j0 + 4 * ((P.πJ j)⁻¹) ^ 2 * (P.ε j + P.ε (j - 1)))
      ≤ ∑ j ∈ Finset.Ioc P.j0 P.j1, (2 * P.ε P.j0 * P.πJ j + 12 * P.ε P.j0) :=
        Finset.sum_le_sum (fun j hj => term_le P hR j hj)
    _ = 2 * P.ε P.j0 * (∑ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j) +
          ((P.j1 - P.j0 : ℕ) : ℝ) * (12 * P.ε P.j0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    _ = 2 * P.ε P.j0 + ((P.j1 - P.j0 : ℕ) : ℝ) * (12 * P.ε P.j0) := by
        rw [psLevels_aux_pi_sum P hR, mul_one]
    _ ≤ 2 * P.ε P.j0 + (P.j1 : ℝ) * (12 * P.ε P.j0) := by
        linarith [mul_le_mul_of_nonneg_right hcast h12]
    _ = 2 * P.ε P.j0 * (1 + 6 * (P.j1 : ℝ)) := by ring
    _ ≤ P.c / (P.K : ℝ) := base_le P hP

end BcoDim.Persp.TeleAux
