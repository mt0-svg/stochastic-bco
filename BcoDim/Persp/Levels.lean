/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Tele

/-!
# Monotonicity of the levels and the plays of Theorem "The solve"

The monotonicity paragraph of Lemma "The telescoping sum" and the plays bound of Theorem "The solve", for the parameters of
`BcoDim.Persp.PSParams`, under the standing hypotheses `Valid` and the regime `Regime`.

* The accuracies `ε_j = (1/2)^j` and the steps `η_j = ω ε_j/(4V)` are antitone in `j`, so are the products `ε_j L_j`,
  `ε_j L_j²` and `η_j L_j`, and `L_j = log(4Δ₀²/ε_j) + 1` is monotone. The inequalities (C_j), (G_j), (X_j), (D_j),
  (B_j) and `ε_j ≤ 1/K` of `PSLevelsSpec` therefore transfer from the base level `j₀` and the top level `j₁` to every
  level between them.
* The run lengths `N_j` are monotone on all of `ℕ`, and the expected plays satisfy
  `6 Σ_{j₀ < j ≤ j₁} π_j N_j ≤ 30 + 2688 j₁² L_{j₁} V K/(c ω²)` (`PSPlaysSpec`).

The proofs are elementary: real inequalities, the logarithm in base two, and a geometric sum.
-/

@[expose] public section

namespace BcoDim.Persp

/-- The logarithm of two lies in `[1/2, 1]`. -/
theorem psLevels_aux_log2 : (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  refine ⟨?_, ?_⟩
  · have h := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at h
    linarith
  · have h := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at h
    linarith

/-- The scale `K` is at least eight, as a real number. -/
theorem psLevels_aux_K_ge (P : PSParams) (hP : P.Valid) : (8 : ℝ) ≤ (P.K : ℝ) := by
  exact_mod_cast hP.K_ge

/-- The scale `K` is a positive real number. -/
theorem psLevels_aux_K_pos (P : PSParams) (hP : P.Valid) : (0 : ℝ) < (P.K : ℝ) := by
  linarith [psLevels_aux_K_ge P hP]

/-- The radius `Δ₀` is nonnegative. -/
theorem psLevels_aux_Δ0_nonneg (P : PSParams) : 0 ≤ P.Δ0 := by
  unfold PSParams.Δ0
  exact Real.sqrt_nonneg _

/-- `Δ₀² ≥ 16` under the standing hypotheses. -/
theorem psLevels_aux_Δ0_sq (P : PSParams) (hP : P.Valid) : 16 ≤ P.Δ0 ^ 2 := by
  have hω : 0 < P.ω := hP.ω_pos
  have hX : (16 : ℝ) ≤ (6 * P.Ca ^ 2 + 16) / P.ω := by
    rw [le_div_iff₀ hω]
    nlinarith [sq_nonneg P.Ca, hP.ω_le]
  unfold PSParams.Δ0
  rw [Real.sq_sqrt (le_trans (by norm_num : (0 : ℝ) ≤ 16) hX)]
  exact hX

/-- The floor `λ = 1/K` is positive. -/
theorem psLevels_aux_lam_pos (P : PSParams) (hP : P.Valid) : 0 < P.lam := by
  unfold PSParams.lam
  exact div_pos one_pos (psLevels_aux_K_pos P hP)

/-- `Z = λ + 3 Δ₀` is nonnegative. -/
theorem psLevels_aux_Z_nonneg (P : PSParams) (hP : P.Valid) : 0 ≤ P.Z := by
  have h1 := psLevels_aux_lam_pos P hP
  have h2 := psLevels_aux_Δ0_nonneg P
  unfold PSParams.Z
  linarith

/-- `A_E` is nonnegative. -/
theorem psLevels_aux_AE_nonneg (P : PSParams) (hP : P.Valid) : 0 ≤ P.AE := by
  unfold PSParams.AE
  have h : 0 ≤ P.CE + P.Cm := by linarith [hP.CE_ge, hP.Cm_nonneg]
  exact mul_nonneg (by norm_num) h

/-- `H_M` is nonnegative. -/
theorem psLevels_aux_HM_nonneg (P : PSParams) (hP : P.Valid) : 0 ≤ P.HM := by
  unfold PSParams.HM
  exact add_nonneg (div_nonneg (psLevels_aux_AE_nonneg P hP) hP.h_pos.le) hP.βB_nonneg

/-- The cap `H₁` is nonnegative. -/
theorem psLevels_aux_H1_nonneg (P : PSParams) (hP : P.Valid) : 0 ≤ P.H1 := by
  unfold PSParams.H1 PSParams.B2
  have hh := hP.h_pos
  have hγ : 0 ≤ P.γmax * P.h := mul_nonneg hP.γmax_nonneg hh.le
  have hs : 0 ≤ √P.t := Real.sqrt_nonneg _
  have hnum : 0 ≤ 5 / 2 * P.CE + 7 + 3 / 2 * √P.t + 1 + P.γmax * P.h := by
    linarith [hP.CE_ge]
  exact add_nonneg (div_nonneg hnum hh.le) hP.βB_nonneg

/-- The second moment bound `V` is positive. -/
theorem psLevels_aux_V_pos (P : PSParams) (hP : P.Valid) : 0 < P.V := by
  have hd : (0 : ℝ) < (P.d : ℝ) := by
    have : (64 : ℝ) ≤ (P.d : ℝ) := by exact_mod_cast hP.d_ge
    linarith
  have hh : 0 < P.h := hP.h_pos
  have hR : 0 < P.R := by linarith [hP.R_ge]
  have hcρ : 0 < P.cρ := hP.cρ_pos
  have hcσ : 0 < P.cσ := hP.cσ_pos
  have hK : (0 : ℝ) ≤ (P.K : ℝ) := Nat.cast_nonneg _
  have hZ := psLevels_aux_Z_nonneg P hP
  have hH1 := psLevels_aux_H1_nonneg P hP
  have hHM := psLevels_aux_HM_nonneg P hP
  have hΔ := psLevels_aux_Δ0_nonneg P
  unfold PSParams.V
  positivity

/-- The constant `Q_β` is positive. -/
theorem psLevels_aux_Qβ_pos (P : PSParams) (hP : P.Valid) : 0 < P.Qβ := by
  have hh : 0 < P.h := hP.h_pos
  have hR : 0 < P.R := by linarith [hP.R_ge]
  have hcρ : 0 < P.cρ := hP.cρ_pos
  have hcσ : 0 < P.cσ := hP.cσ_pos
  have hK : (0 : ℝ) ≤ (P.K : ℝ) := Nat.cast_nonneg _
  have hZ := psLevels_aux_Z_nonneg P hP
  have hHM := psLevels_aux_HM_nonneg P hP
  have hCK : 0 ≤ P.CK := by linarith [hP.CK_ge]
  unfold PSParams.Qβ
  positivity

/-- The bias is `β = ω c/(3K)`, since `δ_tr^{1/2} = ω c/(3 K Q_β)` and `Q_β > 0`. -/
theorem psLevels_aux_beta (P : PSParams) (hP : P.Valid) :
    P.β = P.ω * P.c / (3 * (P.K : ℝ)) := by
  have hQ := psLevels_aux_Qβ_pos P hP
  have hω : 0 < P.ω := hP.ω_pos
  have hc : 0 < P.c := hP.c_pos
  have hK := psLevels_aux_K_pos P hP
  have hQne : P.Qβ ≠ 0 := hQ.ne'
  have hKne : (P.K : ℝ) ≠ 0 := hK.ne'
  have hpos : 0 < P.ω * P.c / (3 * (P.K : ℝ) * P.Qβ) :=
    div_pos (mul_pos hω hc) (mul_pos (mul_pos (by norm_num) hK) hQ)
  unfold PSParams.β PSParams.δtr
  rw [Real.sqrt_sq hpos.le]
  field_simp

/-- The accuracy `ε_j` is positive. -/
theorem psLevels_aux_eps_pos (P : PSParams) (j : ℕ) : 0 < P.ε j := by
  unfold PSParams.ε
  positivity

/-- `ε_j 2^j = 1`. -/
theorem psLevels_aux_eps_pow (P : PSParams) (j : ℕ) : P.ε j * (2 : ℝ) ^ j = 1 := by
  unfold PSParams.ε
  rw [← mul_pow]
  norm_num

/-- The accuracy halves at each level. -/
theorem psLevels_aux_eps_succ (P : PSParams) (j : ℕ) : P.ε (j + 1) = P.ε j * (2 : ℝ)⁻¹ := by
  unfold PSParams.ε
  rw [pow_succ]

/-- The accuracy is antitone in the level. -/
theorem psLevels_aux_eps_anti (P : PSParams) : Antitone (fun j => P.ε j) := by
  apply antitone_nat_of_succ_le
  intro j
  show P.ε (j + 1) ≤ P.ε j
  rw [psLevels_aux_eps_succ]
  linarith [psLevels_aux_eps_pos P j]

/-- `log(4Δ₀²/ε_j) = log(4Δ₀²) + j log 2`. -/
theorem psLevels_aux_log_eps (P : PSParams) (hP : P.Valid) (j : ℕ) :
    Real.log (4 * P.Δ0 ^ 2 / P.ε j) = Real.log (4 * P.Δ0 ^ 2) + (j : ℝ) * Real.log 2 := by
  have h16 := psLevels_aux_Δ0_sq P hP
  have h4 : (4 * P.Δ0 ^ 2 : ℝ) ≠ 0 := by
    have : (0 : ℝ) < 4 * P.Δ0 ^ 2 := by linarith
    exact this.ne'
  unfold PSParams.ε
  rw [Real.log_div h4 (pow_ne_zero _ (by norm_num)), Real.log_pow, Real.log_inv]
  ring

/-- `log(4Δ₀²) ≥ 3`. -/
theorem psLevels_aux_L0 (P : PSParams) (hP : P.Valid) : 3 ≤ Real.log (4 * P.Δ0 ^ 2) := by
  have h64 : (64 : ℝ) ≤ 4 * P.Δ0 ^ 2 := by linarith [psLevels_aux_Δ0_sq P hP]
  have hlog : Real.log 64 ≤ Real.log (4 * P.Δ0 ^ 2) := Real.log_le_log (by norm_num) h64
  have h6 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have hl := psLevels_aux_log2
  linarith

/-- `L_j = log(4Δ₀²) + j log 2 + 1`. -/
theorem psLevels_aux_Lg_eq (P : PSParams) (hP : P.Valid) (j : ℕ) :
    P.Lg j = Real.log (4 * P.Δ0 ^ 2) + (j : ℝ) * Real.log 2 + 1 := by
  unfold PSParams.Lg
  rw [psLevels_aux_log_eps P hP j]

/-- `L_j ≥ 4`. -/
theorem psLevels_aux_Lg_ge (P : PSParams) (hP : P.Valid) (j : ℕ) : 4 ≤ P.Lg j := by
  rw [psLevels_aux_Lg_eq P hP j]
  have h3 := psLevels_aux_L0 P hP
  have hl := psLevels_aux_log2
  have : (0 : ℝ) ≤ (j : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg j) (by linarith)
  linarith

/-- `L_{j+1} = L_j + log 2`. -/
theorem psLevels_aux_Lg_succ (P : PSParams) (hP : P.Valid) (j : ℕ) :
    P.Lg (j + 1) = P.Lg j + Real.log 2 := by
  rw [psLevels_aux_Lg_eq P hP (j + 1), psLevels_aux_Lg_eq P hP j]
  push_cast
  ring

/-- `L_j` is monotone in the level. -/
theorem psLevels_aux_Lg_mono (P : PSParams) (hP : P.Valid) : Monotone (fun j => P.Lg j) := by
  apply monotone_nat_of_le_succ
  intro j
  show P.Lg j ≤ P.Lg (j + 1)
  rw [psLevels_aux_Lg_succ P hP]
  linarith [psLevels_aux_log2.1]

/-- One step of the product `ε_j L_j` does not increase. -/
theorem psLevels_aux_epsLg_succ (P : PSParams) (hP : P.Valid) (j : ℕ) :
    P.ε (j + 1) * P.Lg (j + 1) ≤ P.ε j * P.Lg j := by
  have hl := psLevels_aux_log2
  have hL := psLevels_aux_Lg_ge P hP j
  have he := psLevels_aux_eps_pos P j
  rw [psLevels_aux_eps_succ, psLevels_aux_Lg_succ P hP]
  nlinarith [mul_nonneg he.le (by linarith [hl.2] : (0 : ℝ) ≤ P.Lg j - Real.log 2)]

/-- One step of the product `ε_j L_j²` does not increase. -/
theorem psLevels_aux_epsLg2_succ (P : PSParams) (hP : P.Valid) (j : ℕ) :
    P.ε (j + 1) * P.Lg (j + 1) ^ 2 ≤ P.ε j * P.Lg j ^ 2 := by
  have hl := psLevels_aux_log2
  have hL := psLevels_aux_Lg_ge P hP j
  have he := psLevels_aux_eps_pos P j
  rw [psLevels_aux_eps_succ, psLevels_aux_Lg_succ P hP]
  have h1l : (0 : ℝ) ≤ 1 - Real.log 2 := by linarith [hl.2]
  have hl0 : (0 : ℝ) ≤ Real.log 2 := by linarith [hl.1]
  have hL0 : (0 : ℝ) ≤ P.Lg j := by linarith
  have h2 : (P.Lg j + Real.log 2) ^ 2 ≤ 2 * P.Lg j ^ 2 := by
    nlinarith [mul_nonneg hL0 h1l, mul_nonneg hl0 h1l,
      mul_nonneg (by linarith : (0 : ℝ) ≤ P.Lg j - 4) (by linarith : (0 : ℝ) ≤ P.Lg j + 2)]
  have := mul_le_mul_of_nonneg_left h2 he.le
  linarith

/-- The product `ε_j L_j` is antitone in the level. -/
theorem psLevels_aux_epsLg_anti (P : PSParams) (hP : P.Valid) :
    Antitone (fun j => P.ε j * P.Lg j) :=
  antitone_nat_of_succ_le (fun j => psLevels_aux_epsLg_succ P hP j)

/-- The product `ε_j L_j²` is antitone in the level. -/
theorem psLevels_aux_epsLg2_anti (P : PSParams) (hP : P.Valid) :
    Antitone (fun j => P.ε j * P.Lg j ^ 2) :=
  antitone_nat_of_succ_le (fun j => psLevels_aux_epsLg2_succ P hP j)

/-- The step is `η_j = (ω/(4V)) ε_j`. -/
theorem psLevels_aux_eta_eq (P : PSParams) (j : ℕ) : P.η j = P.ω / (4 * P.V) * P.ε j := by
  unfold PSParams.η
  ring

/-- The step `η_j` is nonnegative. -/
theorem psLevels_aux_eta_nonneg (P : PSParams) (hP : P.Valid) (j : ℕ) : 0 ≤ P.η j := by
  rw [psLevels_aux_eta_eq P j]
  exact mul_nonneg (div_nonneg hP.ω_pos.le (by linarith [psLevels_aux_V_pos P hP]))
    (psLevels_aux_eps_pos P j).le

/-- The step `η_j` is antitone in the level. -/
theorem psLevels_aux_eta_anti (P : PSParams) (hP : P.Valid) : Antitone (fun j => P.η j) := by
  intro j k hjk
  have hκ : 0 ≤ P.ω / (4 * P.V) := div_nonneg hP.ω_pos.le (by linarith [psLevels_aux_V_pos P hP])
  show P.η k ≤ P.η j
  rw [psLevels_aux_eta_eq P k, psLevels_aux_eta_eq P j]
  exact mul_le_mul_of_nonneg_left (psLevels_aux_eps_anti P hjk) hκ

/-- The product `η_j L_j` is antitone in the level. -/
theorem psLevels_aux_etaLg_anti (P : PSParams) (hP : P.Valid) :
    Antitone (fun j => P.η j * P.Lg j) := by
  intro j k hjk
  have hκ : 0 ≤ P.ω / (4 * P.V) := div_nonneg hP.ω_pos.le (by linarith [psLevels_aux_V_pos P hP])
  have hA : P.ε k * P.Lg k ≤ P.ε j * P.Lg j := psLevels_aux_epsLg_anti P hP hjk
  show P.η k * P.Lg k ≤ P.η j * P.Lg j
  rw [psLevels_aux_eta_eq P k, psLevels_aux_eta_eq P j]
  calc P.ω / (4 * P.V) * P.ε k * P.Lg k = P.ω / (4 * P.V) * (P.ε k * P.Lg k) := by ring
    _ ≤ P.ω / (4 * P.V) * (P.ε j * P.Lg j) := mul_le_mul_of_nonneg_left hA hκ
    _ = P.ω / (4 * P.V) * P.ε j * P.Lg j := by ring

/-- `2^n ≤ 2x` when `n < log₂ x + 1`. -/
theorem psLevels_aux_pow_le (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : (n : ℝ) < Real.logb 2 x + 1) :
    (2 : ℝ) ^ n ≤ 2 * x := by
  have hx2 : 0 < 2 * x := by linarith
  have h1 : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  have h2 : Real.logb 2 (2 * x) = 1 + Real.logb 2 x := by
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne',
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  have h3 : Real.logb 2 ((2 : ℝ) ^ n) < Real.logb 2 (2 * x) := by
    rw [h1, h2]
    linarith
  exact ((Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (pow_pos (by norm_num) n) hx2).1 h3).le

/-- `x ≤ 2^n` when `log₂ x ≤ n`. -/
theorem psLevels_aux_le_pow (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : Real.logb 2 x ≤ (n : ℝ)) :
    x ≤ (2 : ℝ) ^ n := by
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hx).1 hn
  rwa [Real.rpow_natCast] at h

/-- The base level satisfies `log₂ y ≤ j₀` for `y = 2 (1 + 6 j₁) K/c`. -/
theorem psLevels_aux_j0_ge (P : PSParams) :
    Real.logb 2 (2 * (1 + 6 * (P.j1 : ℝ)) * (P.K : ℝ) / P.c) ≤ (P.j0 : ℝ) := by
  unfold PSParams.j0
  exact Nat.le_ceil _

/-- The base level satisfies `j₀ < log₂ y + 1` for `y = 2 (1 + 6 j₁) K/c`. -/
theorem psLevels_aux_j0_lt (P : PSParams) (hP : P.Valid) :
    (P.j0 : ℝ) < Real.logb 2 (2 * (1 + 6 * (P.j1 : ℝ)) * (P.K : ℝ) / P.c) + 1 := by
  have hK := psLevels_aux_K_pos P hP
  have hc := hP.c_pos
  have hc1 := hP.c_le
  have hj1 : (0 : ℝ) ≤ P.j1 := Nat.cast_nonneg _
  have hy1 : (1 : ℝ) ≤ 2 * (1 + 6 * (P.j1 : ℝ)) * (P.K : ℝ) / P.c := by
    rw [le_div_iff₀ hc]
    nlinarith [mul_nonneg hj1 hK.le, psLevels_aux_K_ge P hP]
  have hnn := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hy1
  unfold PSParams.j0
  exact Nat.ceil_lt_add_one hnn

/-- The top level satisfies `2^{j₁} ≤ 2 (K/c)²`. -/
theorem psLevels_aux_pow_j1 (P : PSParams) (hP : P.Valid) :
    (2 : ℝ) ^ P.j1 ≤ 2 * ((P.K : ℝ) / P.c) ^ 2 := by
  have hc := hP.c_pos
  have hc1 := hP.c_le
  have hK := psLevels_aux_K_ge P hP
  have hq : 1 ≤ (P.K : ℝ) / P.c := by
    rw [le_div_iff₀ hc]
    linarith
  have hlog : Real.logb 2 (((P.K : ℝ) / P.c) ^ 2) = 2 * Real.logb 2 ((P.K : ℝ) / P.c) := by
    rw [Real.logb_pow]
    push_cast
    ring
  have hnn : 0 ≤ Real.logb 2 ((P.K : ℝ) / P.c) := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hq
  have hj1 : (P.j1 : ℝ) < 2 * Real.logb 2 ((P.K : ℝ) / P.c) + 1 := by
    unfold PSParams.j1
    exact Nat.ceil_lt_add_one (by linarith)
  have hq2 : 0 < ((P.K : ℝ) / P.c) ^ 2 := pow_pos (div_pos (psLevels_aux_K_pos P hP) hc) 2
  exact psLevels_aux_pow_le _ hq2 P.j1 (by rw [hlog]; exact hj1)

/-- The base level satisfies `2^{j₀} ≤ 4 (1 + 6 j₁) K/c`. -/
theorem psLevels_aux_pow_j0 (P : PSParams) (hP : P.Valid) :
    (2 : ℝ) ^ P.j0 ≤ 4 * (1 + 6 * (P.j1 : ℝ)) * (P.K : ℝ) / P.c := by
  have hK := psLevels_aux_K_pos P hP
  have hc := hP.c_pos
  have hj1 : (0 : ℝ) ≤ P.j1 := Nat.cast_nonneg _
  have hy0 : 0 < 2 * (1 + 6 * (P.j1 : ℝ)) * (P.K : ℝ) / P.c :=
    div_pos (mul_pos (mul_pos two_pos (by linarith)) hK) hc
  have h := psLevels_aux_pow_le _ hy0 P.j0 (psLevels_aux_j0_lt P hP)
  have e : 2 * (2 * (1 + 6 * (P.j1 : ℝ)) * (P.K : ℝ) / P.c) =
      4 * (1 + 6 * (P.j1 : ℝ)) * (P.K : ℝ) / P.c := by
    ring
  linarith

/-- The base level satisfies `K ≤ 2^{j₀}`. -/
theorem psLevels_aux_K_le_pow_j0 (P : PSParams) (hP : P.Valid) : (P.K : ℝ) ≤ (2 : ℝ) ^ P.j0 := by
  have hK := psLevels_aux_K_pos P hP
  have hc := hP.c_pos
  have hc1 := hP.c_le
  have hj1 : (0 : ℝ) ≤ P.j1 := Nat.cast_nonneg _
  have hyK : (P.K : ℝ) ≤ 2 * (1 + 6 * (P.j1 : ℝ)) * (P.K : ℝ) / P.c := by
    rw [le_div_iff₀ hc]
    nlinarith [mul_nonneg hj1 hK.le, mul_le_mul_of_nonneg_left hc1 hK.le]
  have hy0 : 0 < 2 * (1 + 6 * (P.j1 : ℝ)) * (P.K : ℝ) / P.c := lt_of_lt_of_le hK hyK
  exact le_trans hyK (psLevels_aux_le_pow _ hy0 P.j0 (psLevels_aux_j0_ge P))

/-- Every accuracy `ε_j` with `j₀ ≤ j` is at most `1/K`. -/
theorem psLevels_aux_eps_le_inv (P : PSParams) (hP : P.Valid) (j : ℕ) (hj0 : P.j0 ≤ j) :
    P.ε j ≤ 1 / (P.K : ℝ) := by
  have hK := psLevels_aux_K_pos P hP
  have h1 : P.ε j ≤ P.ε P.j0 := psLevels_aux_eps_anti P hj0
  have hpow := psLevels_aux_K_le_pow_j0 P hP
  have hE := psLevels_aux_eps_pow P P.j0
  have hε0 := psLevels_aux_eps_pos P P.j0
  rw [le_div_iff₀ hK]
  calc P.ε j * (P.K : ℝ) ≤ P.ε P.j0 * (P.K : ℝ) := mul_le_mul_of_nonneg_right h1 hK.le
    _ ≤ P.ε P.j0 * (2 : ℝ) ^ P.j0 := mul_le_mul_of_nonneg_left hpow hε0.le
    _ = 1 := hE

/-- The accuracy at the top level is at least `(c/K)²/2`. -/
theorem psLevels_aux_eps_j1 (P : PSParams) (hP : P.Valid) :
    ((P.c : ℝ) / (P.K : ℝ)) ^ 2 / 2 ≤ P.ε P.j1 := by
  have hc := hP.c_pos
  have hK := psLevels_aux_K_pos P hP
  have hc' : (P.c : ℝ) ≠ 0 := hc.ne'
  have hK' : (P.K : ℝ) ≠ 0 := hK.ne'
  have hpow := psLevels_aux_pow_j1 P hP
  have hE := psLevels_aux_eps_pow P P.j1
  have hε0 := psLevels_aux_eps_pos P P.j1
  have hA0 : 0 ≤ ((P.c : ℝ) / (P.K : ℝ)) ^ 2 / 2 := by positivity
  have hX : ((P.c : ℝ) / (P.K : ℝ)) ^ 2 / 2 * (2 * ((P.K : ℝ) / P.c) ^ 2) = 1 := by
    field_simp
  have h1 : 1 ≤ P.ε P.j1 * (2 * ((P.K : ℝ) / P.c) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hpow hε0.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left h1 hA0
  have h6 : P.ε P.j1 * (((P.c : ℝ) / (P.K : ℝ)) ^ 2 / 2 * (2 * ((P.K : ℝ) / P.c) ^ 2)) = P.ε P.j1 := by
    rw [hX, mul_one]
  linarith

/-- The bias satisfies `β² ≤ ω² ε_j/4` for every `j ≤ j₁`. -/
theorem psLevels_aux_beta_sq (P : PSParams) (hP : P.Valid) (j : ℕ) (hj1 : j ≤ P.j1) :
    P.β ^ 2 ≤ P.ω ^ 2 * P.ε j / 4 := by
  rw [psLevels_aux_beta P hP]
  have h1 := psLevels_aux_eps_j1 P hP
  have h2 : P.ε P.j1 ≤ P.ε j := psLevels_aux_eps_anti P hj1
  have hω2 : 0 ≤ P.ω ^ 2 := sq_nonneg _
  have key : (P.ω * P.c / (3 * (P.K : ℝ))) ^ 2 = P.ω ^ 2 * ((P.c : ℝ) / (P.K : ℝ)) ^ 2 / 9 := by
    ring
  rw [key]
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hω2
  have h4 : 0 ≤ P.ω ^ 2 * ((P.c : ℝ) / (P.K : ℝ)) ^ 2 := mul_nonneg hω2 (sq_nonneg _)
  linarith

/-- **Lemma "The telescoping sum", monotonicity.** Under `Valid` and `Regime`, every level `j₀ ≤ j ≤ j₁` satisfies the conditions of
`PSLevelsSpec`. -/
theorem psLevels : PSLevelsSpec := by
  unfold PSLevelsSpec
  intro P hP hR j hj0 hj1
  have hΓ : 0 ≤ P.Γ := by
    unfold PSParams.Γ
    exact Real.sqrt_nonneg _
  have hΔ := psLevels_aux_Δ0_nonneg P
  have hηj : P.η j ≤ P.η P.j0 := psLevels_aux_eta_anti P hP hj0
  have hη0 : 0 ≤ P.η j := psLevels_aux_eta_nonneg P hP j
  have hη00 : 0 ≤ P.η P.j0 := psLevels_aux_eta_nonneg P hP P.j0
  have hH1 := psLevels_aux_H1_nonneg P hP
  have hZ := psLevels_aux_Z_nonneg P hP
  have hF : 0 ≤ P.Z * (1 + (P.ell : ℝ) ^ 2 * P.H1) :=
    mul_nonneg hZ (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hH1))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc P.η j * P.Z * (1 + (P.ell : ℝ) ^ 2 * P.H1)
        = P.η j * (P.Z * (1 + (P.ell : ℝ) ^ 2 * P.H1)) := by ring
      _ ≤ P.η P.j0 * (P.Z * (1 + (P.ell : ℝ) ^ 2 * P.H1)) := mul_le_mul_of_nonneg_right hηj hF
      _ = P.η P.j0 * P.Z * (1 + (P.ell : ℝ) ^ 2 * P.H1) := by ring
      _ ≤ P.cσ * P.lam ^ 3 := hR.C_j0
  · calc P.η j * P.Γ ≤ P.η P.j0 * P.Γ := mul_le_mul_of_nonneg_right hηj hΓ
      _ ≤ P.Δ0 := hR.G_j0
  · have hC : P.η j * P.Lg j ≤ P.η P.j0 * P.Lg P.j0 := psLevels_aux_etaLg_anti P hP hj0
    have hB : P.ε j * P.Lg j ^ 2 ≤ P.ε P.j0 * P.Lg P.j0 ^ 2 := psLevels_aux_epsLg2_anti P hP hj0
    have hCnn : 0 ≤ P.η j * P.Lg j := mul_nonneg hη0 (by linarith [psLevels_aux_Lg_ge P hP j])
    have e1 : P.η j * (P.η j * P.Lg j) ≤ P.η P.j0 * (P.η P.j0 * P.Lg P.j0) :=
      mul_le_mul hηj hC hCnn hη00
    have f1 : 16 * (P.Γ * P.Δ0) * (P.η j * P.Lg j) ≤ 16 * (P.Γ * P.Δ0) * (P.η P.j0 * P.Lg P.j0) :=
      mul_le_mul_of_nonneg_left hC (by positivity)
    have f2 : P.Γ ^ 2 * (P.η j * (P.η j * P.Lg j)) ≤ P.Γ ^ 2 * (P.η P.j0 * (P.η P.j0 * P.Lg P.j0)) :=
      mul_le_mul_of_nonneg_left e1 (sq_nonneg _)
    have hX := hR.X_j0
    linarith [hB, f1, f2, hX]
  · have hA : P.ε j * P.Lg j ≤ P.ε P.j0 * P.Lg P.j0 := psLevels_aux_epsLg_anti P hP hj0
    have hLg : P.Lg j ≤ P.Lg P.j1 := psLevels_aux_Lg_mono P hP hj1
    have hβ0 : 0 ≤ P.β := by
      rw [psLevels_aux_beta P hP]
      exact div_nonneg (mul_nonneg hP.ω_pos.le hP.c_pos.le)
        (by linarith [psLevels_aux_K_pos P hP])
    have h9 : 0 ≤ 9 * P.β * P.Δ0 := mul_nonneg (mul_nonneg (by norm_num) hβ0) hΔ
    have e2 : 9 * P.β * P.Δ0 * P.Lg j / P.ω ≤ 9 * P.β * P.Δ0 * P.Lg P.j1 / P.ω :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLg h9) hP.ω_pos.le
    have hD := hR.D_j0
    linarith
  · exact psLevels_aux_beta_sq P hP j hj1
  · exact psLevels_aux_eps_le_inv P hP j hj0

/-- The geometric sum `Σ_{a < j ≤ b} (1/2)^(j-a)` equals `1 - (1/2)^(b-a)`. -/
theorem psLevels_aux_geom (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ Finset.Ioc a b, (2 : ℝ)⁻¹ ^ (j - a) = 1 - (2 : ℝ)⁻¹ ^ (b - a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top hn, ih]
    have e : n + 1 - a = (n - a) + 1 := by omega
    rw [e, pow_succ]
    ring

/-- The denominator `1 - (1/2)^(b-a)` of the law `π` is at least `1/2` when `a < b`. -/
theorem psLevels_aux_D (a b : ℕ) (hab : a < b) : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ ^ (b - a) := by
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
    (show 1 ≤ b - a by omega)
  rw [pow_one] at h
  linarith

/-- The law `π` of the telescoping level sums to one on `(j₀, j₁]`. -/
theorem psLevels_aux_pi_sum (P : PSParams) (hR : P.Regime) :
    ∑ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j = 1 := by
  have hD := psLevels_aux_D P.j0 P.j1 hR.j_lt
  have hpos : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ (P.j1 - P.j0) := by linarith
  unfold PSParams.πJ
  rw [← Finset.sum_div, psLevels_aux_geom P.j0 P.j1 hR.j_lt.le]
  exact div_self hpos.ne'

/-- The step count's real argument `log(4Δ₀²/ε_j)/(ω η_j)` equals `(log(4Δ₀²) + j log 2) (4V/ω²) 2^j`. -/
theorem psLevels_aux_g_eq (P : PSParams) (hP : P.Valid) (j : ℕ) :
    Real.log (4 * P.Δ0 ^ 2 / P.ε j) / (P.ω * P.η j) =
      (Real.log (4 * P.Δ0 ^ 2) + (j : ℝ) * Real.log 2) * (4 * P.V / P.ω ^ 2) * (2 : ℝ) ^ j := by
  have hω : P.ω ≠ 0 := hP.ω_pos.ne'
  have hV : P.V ≠ 0 := (psLevels_aux_V_pos P hP).ne'
  have hε : P.ε j = 1 / (2 : ℝ) ^ j := by
    unfold PSParams.ε
    rw [inv_pow, one_div]
  rw [psLevels_aux_log_eps P hP j, psLevels_aux_eta_eq P j, hε]
  field_simp

/-- The argument of the step count is monotone in the level. -/
theorem psLevels_aux_g_mono (P : PSParams) (hP : P.Valid) :
    Monotone (fun j : ℕ => Real.log (4 * P.Δ0 ^ 2 / P.ε j) / (P.ω * P.η j)) := by
  apply monotone_nat_of_le_succ
  intro j
  show Real.log (4 * P.Δ0 ^ 2 / P.ε j) / (P.ω * P.η j) ≤
    Real.log (4 * P.Δ0 ^ 2 / P.ε (j + 1)) / (P.ω * P.η (j + 1))
  rw [psLevels_aux_g_eq P hP j, psLevels_aux_g_eq P hP (j + 1)]
  have hl := psLevels_aux_log2
  have hL0 := psLevels_aux_L0 P hP
  have hκ : 0 ≤ 4 * P.V / P.ω ^ 2 :=
    div_nonneg (by linarith [psLevels_aux_V_pos P hP]) (sq_nonneg _)
  have hB : Real.log (4 * P.Δ0 ^ 2) + (j : ℝ) * Real.log 2 ≤
      Real.log (4 * P.Δ0 ^ 2) + ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
    push_cast
    linarith
  have hBnn : 0 ≤ (Real.log (4 * P.Δ0 ^ 2) + ((j + 1 : ℕ) : ℝ) * Real.log 2) * (4 * P.V / P.ω ^ 2) :=
    mul_nonneg (add_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) (by linarith))) hκ
  have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hB hκ) hpow (pow_nonneg (by norm_num) _) hBnn

/-- The run lengths `N_j = ⌈log(4Δ₀²/ε_j)/(ω η_j)⌉` are monotone in the level. -/
theorem psLevels_aux_Nst_mono (P : PSParams) (hP : P.Valid) : Monotone P.Nst := by
  intro j k hjk
  unfold PSParams.Nst
  exact Nat.ceil_mono (psLevels_aux_g_mono P hP hjk)

/-- The per-level bound `π_j N_j ≤ π_j + 8 V 2^{j₀} L_{j₁}/ω²` on `(j₀, j₁]`. -/
theorem psLevels_aux_term (P : PSParams) (hP : P.Valid) (hR : P.Regime) (j : ℕ)
    (hj0 : P.j0 ≤ j) (hj1 : j ≤ P.j1) :
    P.πJ j * (P.Nst j : ℝ) ≤ P.πJ j + 8 * P.V * 2 ^ P.j0 * P.Lg P.j1 / P.ω ^ 2 := by
  have hD := psLevels_aux_D P.j0 P.j1 hR.j_lt
  have hDpos : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ (P.j1 - P.j0) := by linarith
  have hπ0 : 0 ≤ P.πJ j := by
    unfold PSParams.πJ
    exact div_nonneg (pow_nonneg (by norm_num) _) hDpos.le
  have hV := psLevels_aux_V_pos P hP
  have hω : 0 < P.ω := hP.ω_pos
  have hκ : 0 ≤ 4 * P.V / P.ω ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  have hl := psLevels_aux_log2
  have hL' : 0 ≤ Real.log (4 * P.Δ0 ^ 2) + (j : ℝ) * Real.log 2 :=
    add_nonneg (by linarith [psLevels_aux_L0 P hP]) (mul_nonneg (Nat.cast_nonneg j) (by linarith))
  have hgeq := psLevels_aux_g_eq P hP j
  have hgnn : 0 ≤ Real.log (4 * P.Δ0 ^ 2 / P.ε j) / (P.ω * P.η j) := by
    rw [hgeq]
    exact mul_nonneg (mul_nonneg hL' hκ) (pow_nonneg (by norm_num) _)
  have hNst : (P.Nst j : ℝ) ≤
      (Real.log (4 * P.Δ0 ^ 2) + (j : ℝ) * Real.log 2) * (4 * P.V / P.ω ^ 2) * (2 : ℝ) ^ j + 1 := by
    have h1 : (P.Nst j : ℝ) < Real.log (4 * P.Δ0 ^ 2 / P.ε j) / (P.ω * P.η j) + 1 := by
      unfold PSParams.Nst
      exact Nat.ceil_lt_add_one hgnn
    rw [hgeq] at h1
    linarith
  have hL'le : Real.log (4 * P.Δ0 ^ 2) + (j : ℝ) * Real.log 2 ≤ P.Lg P.j1 := by
    rw [psLevels_aux_Lg_eq P hP P.j1]
    have hjj : (j : ℝ) ≤ (P.j1 : ℝ) := by exact_mod_cast hj1
    have : (j : ℝ) * Real.log 2 ≤ (P.j1 : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hjj (by linarith)
    linarith
  have hL1 : 0 ≤ P.Lg P.j1 := by linarith [psLevels_aux_Lg_ge P hP P.j1]
  have hpt : P.πJ j * (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ P.j0 := by
    have e1 : P.πJ j * (2 : ℝ) ^ j = (2 : ℝ) ^ P.j0 / (1 - (2 : ℝ)⁻¹ ^ (P.j1 - P.j0)) := by
      unfold PSParams.πJ
      have h2 : (2 : ℝ) ^ j = 2 ^ (j - P.j0) * 2 ^ P.j0 := by
        rw [← pow_add]
        congr 1
        omega
      have h3 : (2 : ℝ)⁻¹ ^ (j - P.j0) * 2 ^ (j - P.j0) = 1 := by
        rw [← mul_pow]
        norm_num
      rw [h2]
      calc (2 : ℝ)⁻¹ ^ (j - P.j0) / (1 - (2 : ℝ)⁻¹ ^ (P.j1 - P.j0)) * (2 ^ (j - P.j0) * 2 ^ P.j0)
          = ((2 : ℝ)⁻¹ ^ (j - P.j0) * 2 ^ (j - P.j0)) * 2 ^ P.j0 / (1 - (2 : ℝ)⁻¹ ^ (P.j1 - P.j0)) := by
            ring
        _ = (2 : ℝ) ^ P.j0 / (1 - (2 : ℝ)⁻¹ ^ (P.j1 - P.j0)) := by rw [h3, one_mul]
    rw [e1, div_le_iff₀ hDpos]
    nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) P.j0)
      (by linarith : (0 : ℝ) ≤ 2 * (1 - (2 : ℝ)⁻¹ ^ (P.j1 - P.j0)) - 1)]
  have hpt0 : 0 ≤ P.πJ j * (2 : ℝ) ^ j := mul_nonneg hπ0 (pow_nonneg (by norm_num) _)
  calc P.πJ j * (P.Nst j : ℝ)
      ≤ P.πJ j * ((Real.log (4 * P.Δ0 ^ 2) + (j : ℝ) * Real.log 2) * (4 * P.V / P.ω ^ 2) * (2 : ℝ) ^ j + 1) :=
        mul_le_mul_of_nonneg_left hNst hπ0
    _ = P.πJ j + (4 * P.V / P.ω ^ 2) * (P.πJ j * (2 : ℝ) ^ j) *
          (Real.log (4 * P.Δ0 ^ 2) + (j : ℝ) * Real.log 2) := by
        ring
    _ ≤ P.πJ j + (4 * P.V / P.ω ^ 2) * (P.πJ j * (2 : ℝ) ^ j) * P.Lg P.j1 := by
        have := mul_le_mul_of_nonneg_left hL'le (mul_nonneg hκ hpt0)
        linarith
    _ ≤ P.πJ j + (4 * P.V / P.ω ^ 2) * (2 * (2 : ℝ) ^ P.j0) * P.Lg P.j1 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpt hκ) hL1
        linarith
    _ = P.πJ j + 8 * P.V * 2 ^ P.j0 * P.Lg P.j1 / P.ω ^ 2 := by
        ring

/-- The sum of the expected run lengths over the law `π`. -/
theorem psLevels_aux_sum (P : PSParams) (hP : P.Valid) (hR : P.Regime) :
    ∑ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j * (P.Nst j : ℝ) ≤
      1 + ((P.j1 - P.j0 : ℕ) : ℝ) * (8 * P.V * 2 ^ P.j0 * P.Lg P.j1 / P.ω ^ 2) := by
  calc ∑ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j * (P.Nst j : ℝ)
      ≤ ∑ j ∈ Finset.Ioc P.j0 P.j1, (P.πJ j + 8 * P.V * 2 ^ P.j0 * P.Lg P.j1 / P.ω ^ 2) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_Ioc] at hj
        exact psLevels_aux_term P hP hR j hj.1.le hj.2
    _ = (∑ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j) +
          ((P.j1 - P.j0 : ℕ) : ℝ) * (8 * P.V * 2 ^ P.j0 * P.Lg P.j1 / P.ω ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    _ = 1 + ((P.j1 - P.j0 : ℕ) : ℝ) * (8 * P.V * 2 ^ P.j0 * P.Lg P.j1 / P.ω ^ 2) := by
        rw [psLevels_aux_pi_sum P hR]

/-- **Theorem "The solve", plays.** The run lengths are monotone, and the expected plays are within the bound. -/
theorem psPlays : PSPlaysSpec := by
  unfold PSPlaysSpec
  intro P hP hR
  refine ⟨psLevels_aux_Nst_mono P hP, ?_⟩
  have hS := psLevels_aux_sum P hP hR
  have hV := psLevels_aux_V_pos P hP
  have hω : 0 < P.ω := hP.ω_pos
  have hc : 0 < P.c := hP.c_pos
  have hK := psLevels_aux_K_pos P hP
  have hj1 : (1 : ℝ) ≤ P.j1 := by
    have h : 1 ≤ P.j1 := by
      have := hR.j_lt
      omega
    exact_mod_cast h
  have hj1cast : ((P.j1 - P.j0 : ℕ) : ℝ) ≤ (P.j1 : ℝ) := by
    exact_mod_cast Nat.sub_le P.j1 P.j0
  have hL1 : 0 ≤ P.Lg P.j1 := by linarith [psLevels_aux_Lg_ge P hP P.j1]
  have hpow := psLevels_aux_pow_j0 P hP
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 8 * P.V * 2 ^ P.j0 * P.Lg P.j1 / P.ω ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = P.V * (P.K : ℝ) * P.Lg P.j1 / (P.c * P.ω ^ 2) := ⟨_, rfl⟩
  rw [← hCdef] at hS
  have hCnn : 0 ≤ C := by
    rw [hCdef]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hV.le) (pow_nonneg (by norm_num) _)) hL1)
      (sq_nonneg _)
  have hQ0 : 0 ≤ Q := by
    rw [hQdef]
    exact div_nonneg (mul_nonneg (mul_nonneg hV.le hK.le) hL1) (mul_nonneg hc.le (sq_nonneg _))
  have hC' : C ≤ 32 * (1 + 6 * (P.j1 : ℝ)) * Q := by
    have h1 : 8 * P.V * 2 ^ P.j0 * P.Lg P.j1 / P.ω ^ 2 ≤
        8 * P.V * (4 * (1 + 6 * (P.j1 : ℝ)) * (P.K : ℝ) / P.c) * P.Lg P.j1 / P.ω ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hL1
      exact mul_le_mul_of_nonneg_left hpow (by linarith)
    have e : 8 * P.V * (4 * (1 + 6 * (P.j1 : ℝ)) * (P.K : ℝ) / P.c) * P.Lg P.j1 / P.ω ^ 2 =
        32 * (1 + 6 * (P.j1 : ℝ)) * Q := by
      rw [hQdef]
      ring
    rw [hCdef]
    linarith
  have hd : ((P.j1 - P.j0 : ℕ) : ℝ) * C ≤ (P.j1 : ℝ) * C :=
    mul_le_mul_of_nonneg_right hj1cast hCnn
  have h6 : 6 * ∑ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j * (P.Nst j : ℝ) ≤ 6 + 6 * (P.j1 : ℝ) * C := by
    linarith
  have h7 : 6 * (P.j1 : ℝ) * C ≤ 6 * (P.j1 : ℝ) * (32 * (1 + 6 * (P.j1 : ℝ)) * Q) :=
    mul_le_mul_of_nonneg_left hC' (by linarith)
  have hpoly : 192 * (P.j1 : ℝ) * (1 + 6 * (P.j1 : ℝ)) ≤ 2688 * (P.j1 : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hj1 (by linarith : (0 : ℝ) ≤ P.j1)]
  have h8 : 192 * (P.j1 : ℝ) * (1 + 6 * (P.j1 : ℝ)) * Q ≤ 2688 * (P.j1 : ℝ) ^ 2 * Q :=
    mul_le_mul_of_nonneg_right hpoly hQ0
  have hPB : P.playsBound = 30 + 2688 * (P.j1 : ℝ) ^ 2 * Q := by
    unfold PSParams.playsBound
    rw [hQdef]
    ring
  rw [hPB]
  linarith [h6, h7, h8]

end BcoDim.Persp
