/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Params

/-!
# The screen's level under `Valid`

`Q_β ≥ 2` (its term `2(H_M + 1/h) ≥ 2/h ≥ 2`, the others nonnegative), so `0 < δ_tr = (ω c/(3 K Q_β))² ≤ 1`,
`t = log(17/δ_tr) ≥ 0` and `e^{-t} = δ_tr/17`; and `H_M ≥ 0`.
-/

@[expose] public section

namespace BcoDim.Persp.ReadAux

variable (P : PSParams)

theorem param_K_pos (hP : P.Valid) : (0 : ℝ) < P.K := by
  have h := hP.K_ge
  have : (8 : ℝ) ≤ P.K := by exact_mod_cast h
  linarith

theorem param_HM_nonneg (hP : P.Valid) : 0 ≤ P.HM := by
  unfold PSParams.HM PSParams.AE
  have h1 := hP.CE_ge
  have h2 := hP.Cm_nonneg
  have h3 := hP.h_pos
  have h4 := hP.βB_nonneg
  have : 0 ≤ 5 / 2 * (P.CE + P.Cm) / P.h := div_nonneg (by linarith) h3.le
  linarith

theorem param_one_le_inv_h (hP : P.Valid) : 1 ≤ 1 / P.h := by
  rw [le_div_iff₀ hP.h_pos, one_mul]
  exact hP.h_le

theorem param_Qβ_ge (hP : P.Valid) : 2 ≤ P.Qβ := by
  have hh := hP.h_pos
  have hR : 0 ≤ P.R := by linarith [hP.R_ge]
  have hK := param_K_pos P hP
  have hCK : 0 ≤ P.CK := by linarith [hP.CK_ge]
  have hHM := param_HM_nonneg P hP
  have hih := param_one_le_inv_h P hP
  have t1 : 0 ≤ 2 * √15 * P.R / P.h := div_nonneg (by positivity) hh.le
  have t2 : 0 ≤ 2 * √15 * P.R * P.K / (P.h * √P.cρ) :=
    div_nonneg (by positivity) (mul_nonneg hh.le (Real.sqrt_nonneg _))
  have t4 : 0 ≤ 2 * √15 * P.R * P.CK * P.K / P.h := div_nonneg (by positivity) hh.le
  have hZ : 0 ≤ P.Z := by
    unfold PSParams.Z PSParams.lam PSParams.Δ0
    positivity
  have t5 : 0 ≤ P.Z * (P.K : ℝ) ^ (3 / 2 : ℝ) / √P.cσ * (P.HM + 1 / P.h) :=
    mul_nonneg (div_nonneg (mul_nonneg hZ (Real.rpow_nonneg hK.le _)) (Real.sqrt_nonneg _)) (by linarith)
  unfold PSParams.Qβ
  linarith

theorem param_δtr_pos (hP : P.Valid) : 0 < P.δtr := by
  unfold PSParams.δtr
  have hQ := param_Qβ_ge P hP
  have hK := param_K_pos P hP
  exact pow_pos (div_pos (mul_pos hP.ω_pos hP.c_pos) (by positivity)) 2

theorem param_δtr_le_one (hP : P.Valid) : P.δtr ≤ 1 := by
  unfold PSParams.δtr
  have hQ := param_Qβ_ge P hP
  have hK : (8 : ℝ) ≤ P.K := by exact_mod_cast hP.K_ge
  have hden : 1 ≤ 3 * (P.K : ℝ) * P.Qβ := by nlinarith
  have hnum : P.ω * P.c ≤ 1 := by
    have := mul_le_mul hP.ω_le hP.c_le hP.c_pos.le zero_le_one
    linarith
  have h0 : 0 ≤ P.ω * P.c / (3 * P.K * P.Qβ) := div_nonneg (mul_pos hP.ω_pos hP.c_pos).le (by linarith)
  have h1 : P.ω * P.c / (3 * P.K * P.Qβ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  exact pow_le_one₀ h0 h1

theorem param_t_nonneg (hP : P.Valid) : 0 ≤ P.t := by
  unfold PSParams.t
  apply Real.log_nonneg
  rw [le_div_iff₀ (param_δtr_pos P hP)]
  linarith [param_δtr_le_one P hP]

theorem param_exp_neg_t (hP : P.Valid) : Real.exp (-P.t) = P.δtr / 17 := by
  unfold PSParams.t
  rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) (param_δtr_pos P hP)), inv_div]

end BcoDim.Persp.ReadAux
