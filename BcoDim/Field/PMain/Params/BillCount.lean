/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Params.BillSolve
public import BcoDim.Field.PMain.Params.Fail

/-!
# The count's expected level, and the point's scales as powers of `κ` and `ℓ`

* `levelB_le_of`: at the table's constants, for a valid count with `N ≤ 28 K`, `v_max ≤ 25` and `N p_st ≤ 1/10`, the
  bound `P̄/(c_A K²)` of the expected level is in `[0, 10⁵]` and `C_y ≤ 3·10⁵`: the growth `(1 + 17 p_st)^N ≤ e²`,
  the drift `μ ≤ 1/20` (the proviso gives `D_c ≤ 1/840`) and `c_{r0} ≤ 4·10⁵`.
* At the point, with `u = κ = D^{1/6}` and `ℓ = log(2D/G)` (`Shares.*`): `D = u⁶`, `K ≤ 10 ℓ u³`,
  `R ≤ A_R c_D ℓ⁸ u³`, `M ≤ 4ℓ`, and the solve's facts at the scale `s = 2ℓ` (`solveFacts_at`).

Junk values: none; `K ≥ 1`, `c_A = 4`.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

open BcoDim.PRun BcoDim.Persp

namespace PSAtF

/-- The expected level and the centres' level at the table's constants. -/
theorem levelB_le_of {P : PRun.PSParams} (hv : P.Valid) (hcA : P.cA = 4) (hck : P.ck = 1) (hCrun : P.Crun = 27)
    (hx : P.x = 1 / 10) (haAb : P.aAb = 12) (hCv : P.Cv = 30) (hcs : P.cs = 1 / 10 ^ 11) (hJub : P.Jub = 9 / 200)
    (hJxi0 : P.Jxi0 = 209 / 200) (hcxi0 : P.cxi0 = 121 / 50) (hvmax : P.vmax ≤ 25) (hN : (P.N : ℝ) ≤ 28 * P.K)
    (hNp : (P.N : ℝ) * P.pst ≤ 1 / 10) :
    0 ≤ P.levelB ∧ P.levelB ≤ 10 ^ 5 ∧ 0 ≤ P.Cy ∧ P.Cy ≤ 3 * 10 ^ 5 := by
  have hK := hv.K_ge
  have hK0 : 0 < P.K := by linarith only [hK]
  have hpst := hv.pst_nonneg
  have hN0 : (0 : ℝ) ≤ P.N := Nat.cast_nonneg _
  have hamax : P.amax = 32 := by simp only [PRun.PSParams.amax, hcA, hck, hCrun]; norm_num
  have hcbar : P.cbar = 210 := by
    simp only [PRun.PSParams.cbar, hamax, hck, haAb]; norm_num
  have hYmax : P.Ymax = 106105 / 1000 := by
    simp only [PRun.PSParams.Ymax, PRun.PSParams.Cxi, hcA, hck, hCrun, hCv, hcxi0]; norm_num
  have hcr1 : P.cr1 = 17 := by simp only [PRun.PSParams.cr1, hamax, hck, hcA]; norm_num
  have hcr0 : P.cr0 ≤ 4 * 10 ^ 5 := by
    simp only [PRun.PSParams.cr0, hamax, hck, hCv, hYmax, hJub]; norm_num
  have hcr00 : 0 ≤ P.cr0 := by
    simp only [PRun.PSParams.cr0, hamax, hck, hCv, hYmax, hJub]; norm_num
  -- the drift
  have hDc0 : 0 ≤ P.Dc := by
    have := hv.blead_nonneg
    have := hv.bSF_nonneg
    have := hv.bU_nonneg
    have := hv.Csg_nonneg
    simp only [PRun.PSParams.Dc, hamax, hck, haAb]
    positivity
  have hDc : P.Dc ≤ 1 / 840 := by
    have h := hv.proviso
    rw [hCrun, hx, hcbar, hcs] at h
    linarith only [h]
  have hdv : 5 ≤ P.dv := by unfold PRun.PSParams.dv; linarith only [hCv, hvmax]
  have hdv' : 1 / P.dv ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hdv
  have hdv0 : 0 ≤ 1 / P.dv := by positivity
  have hmu : P.muD ≤ 1 / 20 := by
    unfold PRun.PSParams.muD
    rw [hck, hJub, hcbar, hcs, hamax]
    nlinarith only [hDc, hdv']
  have hmu0 : 0 ≤ P.muD := by
    unfold PRun.PSParams.muD
    rw [hck, hJub, hcbar, hcs, hamax]
    nlinarith only [hDc0, hdv0]
  -- the growth
  have hrD0 : 0 ≤ P.rD := by unfold PRun.PSParams.rD; rw [hcr1]; positivity
  have hgrow : (1 + P.rD) ^ P.N ≤ exp 2 := by
    have a : (1 + P.rD) ^ P.N ≤ exp P.rD ^ P.N :=
      pow_le_pow_left₀ (by linarith only [hrD0]) (by linarith only [Real.add_one_le_exp P.rD]) _
    rw [← Real.exp_natCast_mul] at a
    refine a.trans (Real.exp_le_exp.2 ?_)
    unfold PRun.PSParams.rD
    rw [hcr1]
    linarith only [hNp]
  have he2 : exp 2 ≤ 8 := by
    have := Real.exp_one_lt_d9
    have e : exp 2 = exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [e]
    nlinarith only [this, Real.exp_pos 1]
  -- the bound of the expected potential
  have hcD : (P.N : ℝ) * P.cD ≤ 40002 * P.K ^ 2 := by
    unfold PRun.PSParams.cD
    have a : (P.N : ℝ) * (P.K * P.muD) ≤ 28 * P.K * (P.K * (1 / 20)) :=
      mul_le_mul hN (mul_le_mul_of_nonneg_left hmu hK0.le) (by positivity) (by positivity)
    have b : (P.N : ℝ) * (P.pst * (P.K ^ 2 * P.cr0)) ≤ 1 / 10 * (P.K ^ 2 * (4 * 10 ^ 5)) := by
      rw [← mul_assoc]
      exact mul_le_mul hNp (mul_le_mul_of_nonneg_left hcr0 (by positivity)) (by positivity) (by norm_num)
    nlinarith only [a, b]
  have hcD0 : 0 ≤ (P.N : ℝ) * P.cD := by
    unfold PRun.PSParams.cD
    positivity
  have hbr0 : 0 ≤ (P.cA * P.Jxi0 + 1 / 2) * P.K ^ 2 + P.N * P.cD := by
    rw [hcA, hJxi0]
    positivity
  have hbr : (P.cA * P.Jxi0 + 1 / 2) * P.K ^ 2 + P.N * P.cD ≤ 40007 * P.K ^ 2 := by
    rw [hcA, hJxi0]
    nlinarith only [hcD, sq_nonneg P.K]
  have hPbar0 : 0 ≤ P.Pbar := by
    unfold PRun.PSParams.Pbar
    exact mul_nonneg (pow_nonneg (by linarith only [hrD0]) _) hbr0
  have hPbar : P.Pbar ≤ 8 * (40007 * P.K ^ 2) := by
    unfold PRun.PSParams.Pbar
    exact mul_le_mul (hgrow.trans he2) hbr hbr0 (by norm_num)
  have hK2 : 0 < P.cA * P.K ^ 2 := by rw [hcA]; positivity
  have hL0 : 0 ≤ P.levelB := by unfold PRun.PSParams.levelB; exact div_nonneg hPbar0 hK2.le
  have hL : P.levelB ≤ 10 ^ 5 := by
    unfold PRun.PSParams.levelB
    rw [div_le_iff₀ hK2, hcA]
    nlinarith only [hPbar, sq_nonneg P.K]
  refine ⟨hL0, hL, ?_, ?_⟩
  · unfold PRun.PSParams.Cy
    positivity
  · unfold PRun.PSParams.Cy
    rw [hYmax]
    nlinarith only [hL]

variable {D : ℕ} {G : ℝ}

namespace Shares

variable (B : Base D G) (A : Absorb D G)
include B

omit B in
theorem D_eq_kap : (D : ℝ) = kap D ^ 6 := by
  unfold kap
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

theorem sqrtD_eq : √(D : ℝ) = kap D ^ 3 := by
  rw [D_eq_kap, show kap D ^ 6 = (kap D ^ 3) ^ 2 by ring, Real.sqrt_sq (by have := B.kap_pos; positivity)]

theorem one_le_ell : 1 ≤ ell D G := le_trans (by norm_num) B.ell_ge

include A

/-- `K ≤ 10 ℓ κ³`. -/
theorem K_le_poly : (K D G : ℝ) ≤ 10 * ell D G * kap D ^ 3 := by
  have h := Scales.K_le B A
  have hc := (Base.one_le_cR (D := D) (G := G))
  have hs := Scales.sqrtC0D_pos B
  have h1 : √(C0 D G * D) / cR D G ≤ √(C0 D G * D) := div_le_self hs.le hc
  have h2 : √(C0 D G * D) = 5 * √(ell D G) * kap D ^ 3 := by
    rw [show C0 D G * D = 5 ^ 2 * (ell D G * D) by unfold C0; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num), Real.sqrt_mul B.ell_pos.le, sqrtD_eq B]
    ring
  have h3 : √(ell D G) ≤ ell D G := by
    rw [Real.sqrt_le_left B.ell_pos.le]
    nlinarith [one_le_ell B]
  have hk : 0 ≤ kap D ^ 3 := by have := B.kap_pos; positivity
  have h4 : 5 * √(ell D G) * kap D ^ 3 ≤ 5 * ell D G * kap D ^ 3 := by gcongr
  linarith

omit A in
/-- `R ≤ A_R c_D ℓ⁸ κ³`. -/
theorem R_le_poly' : R D G ≤ AR * cD * ell D G ^ 8 * kap D ^ 3 := by
  have h := Scales.R_le_poly B
  rw [sqrtD_eq B] at h
  have : 0 ≤ AR * cD * ell D G ^ 8 * kap D ^ 3 := by
    have := AR_pos
    have := cD_pos
    have := B.ell_pos
    have := B.kap_pos
    positivity
  linarith

omit A in
/-- `M ≤ 4 ℓ`. -/
theorem M_le_ell : (M D G : ℝ) ≤ 4 * ell D G := by
  have h := M_le B
  have hD := B.D_pos
  have hℓ := B.ell_pos
  have hl := B.logD_le_ell
  have e : log (10 ^ 6 * C0 D G * D) = log (25 * 10 ^ 6) + log (ell D G) + log D := by
    rw [show 10 ^ 6 * C0 D G * D = 25 * 10 ^ 6 * ell D G * D by unfold C0; ring,
      Real.log_mul (by positivity) hD.ne', Real.log_mul (by norm_num) hℓ.ne']
  have h1 : log (25 * 10 ^ 6 : ℝ) ≤ 25 := by
    have := SolveRegimeAux.log_le_of_le_two_pow 25 (x := 25 * 10 ^ 6) (by norm_num) (by norm_num)
    exact_mod_cast this
  have h2 : log (ell D G) ≤ ell D G := (Real.log_le_sub_one_of_pos hℓ).trans (by linarith)
  have h3 := B.ell_ge
  linarith

/-- The solve's facts at the point, at the scale `s = 2ℓ`. -/
theorem solveFacts_at : SolveFacts (solve D G) (2 * ell D G) := by
  have hℓ := B.ell_ge
  have hD := B.D_pos
  have hl := B.logD_le_ell
  have hK1 : (1 : ℝ) ≤ K D G := le_trans (by norm_num) (Scales.eight_le_K B A)
  refine solveFacts (solve D G) (psPointAtF.solveConsts D G) (solve_valid B A) (by linarith) ?_ ?_ ?_
  · show log (K D G : ℝ) ≤ 20 * (2 * ell D G)
    have := Real.log_le_log (by linarith) (Scales.K_le_D B A)
    linarith
  · show log (R D G) ≤ 40 * (2 * ell D G)
    have h := Real.log_le_log (Scales.R_pos B) (Scales.R_le_sq B A)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  · show -log (h D G) ≤ 2 * ell D G
    have hh := B.h_pos
    have hG := B.G_pos
    have hκ := B.kap_ge_one
    have e : -log (h D G) = log (40 / (kap D * G)) := by
      rw [← Real.log_inv]
      congr 1
      show (kap D * G / 40)⁻¹ = _
      rw [inv_div]
    rw [e]
    have h1 : 40 / (kap D * G) ≤ 40 * (2 * D / G) := by
      rw [div_le_iff₀ (by positivity)]
      have : 2 * (D : ℝ) * kap D ≥ 1 := by nlinarith [B.one_le_D]
      rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hG]
      nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity)] at h2
    have h40 : log (40 : ℝ) ≤ 6 := SolveRegimeAux.log_le_of_le_two_pow 6 (by norm_num) (by norm_num)
    have : log (2 * D / G) = ell D G := rfl
    linarith

end Shares

end PSAtF

end BcoDim.PMain
