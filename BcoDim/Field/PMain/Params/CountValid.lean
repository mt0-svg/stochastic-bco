/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.PMain.Params.StageReg
public import BcoDim.PMain.SolveRegime

/-!
# The count's parameters at the point are valid

`PSAtF.Shares.count_valid`: under `Base` and `Absorb`, `(PSAtF.count D G).Valid`. The conditions that are about the
constants of the table of parameters of the paper are proved generically on a `PRun.PSParams` with those constants:

* `CJ_ge_of`: `2 J_ū + 2 (2 J_ū)^{1/2} C_ξ + C_ξ² + Y_max² = 189950.47 ≤ 190000 = C_J`;
* `grad_of`: `2 (2 J_good + Y_good²) ≤ 29.3 ≤ (a_ab - 1)² = 121`;
* `proviso_of`: `28 (D_c + c̄ c_s) ≤ 0.0253 ≤ x/3` when `b^S_F, b_U ≤ 10⁻⁶` and `β_lead ≤ 1.964·10⁻⁴`;
* `sign_of`: `(5/2)(b^S_F + 2 b_U) ≤ 7.5·10⁻⁶ ≤ min(b, 1)`;
* `blead_le`: `β_lead = b + (ω^{1/2} + ρ^{1/2} K/2)(144 + 2bλ + ωλ²)^{1/2} ≤ 1.964·10⁻⁴` at the solve's constants,
  `K ≥ 1`; `vmax_le`: `v_max ≤ 25`.

The shares, their signs and the stage's failure come from `Shares` (BcoDim/PMain/Params/Shares.lean).

Junk values: `λ = 1/K` with `K ≥ 1`; the square roots are of nonnegative reals.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

open BcoDim.PRun

namespace PSAtF

/-- `C_J ≥ 2 J_ū + 2 (2 J_ū)^{1/2} C_ξ + C_ξ² + Y_max²` at the table's constants. -/
theorem CJ_ge_of {P : PRun.PSParams} (hcA : P.cA = 4) (hck : P.ck = 1) (hCrun : P.Crun = 27) (hCv : P.Cv = 30)
    (hJub : P.Jub = 9 / 200) (hcxi0 : P.cxi0 = 121 / 50) (hCJ : P.CJ = 190000) :
    2 * P.Jub + 2 * √(2 * P.Jub) * P.Cxi + P.Cxi ^ 2 + P.Ymax ^ 2 ≤ P.CJ := by
  have hs : √(2 * P.Jub) = 3 / 10 := by
    rw [hJub, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  rw [hs]
  simp only [PRun.PSParams.Ymax, PRun.PSParams.Cxi, hcA, hck, hCrun, hCv, hJub, hcxi0, hCJ]
  norm_num

/-- The force bound on the good event at the table's constants. -/
theorem grad_of {P : PRun.PSParams} (hcA : P.cA = 4) (hck : P.ck = 1) (hCrun : P.Crun = 27) (hx : P.x = 1 / 10)
    (hJub : P.Jub = 9 / 200) (hJxi0 : P.Jxi0 = 209 / 200) (hcxi0 : P.cxi0 = 121 / 50) (haAb : P.aAb = 12) :
    2 * (2 * P.Jgood + P.Ygood ^ 2) ≤ (P.aAb - 1) ^ 2 := by
  simp only [PRun.PSParams.Jgood, PRun.PSParams.Ygood, PRun.PSParams.Vsq, hcA, hck, hCrun, hx, hJub, hJxi0,
    hcxi0, haAb]
  have h1 : √((27 : ℝ) + 1) ≤ 53 / 10 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2 : √(8 * (4 * (209 / 200 : ℝ) + 1 / 2 + 1 / 10 + (27 + 1) * 1 * (9 / 200)) / 4) ≤ 7 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h3 : √(4 * (1 / 10 : ℝ) / (9 * 4)) ≤ 11 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h0a := Real.sqrt_nonneg ((27 : ℝ) + 1)
  have h0b := Real.sqrt_nonneg (8 * (4 * (209 / 200 : ℝ) + 1 / 2 + 1 / 10 + (27 + 1) * 1 * (9 / 200)) / 4)
  have h0c := Real.sqrt_nonneg (4 * (1 / 10 : ℝ) / (9 * 4))
  set a := √((27 : ℝ) + 1)
  set b := √(8 * (4 * (209 / 200 : ℝ) + 1 / 2 + 1 / 10 + (27 + 1) * 1 * (9 / 200)) / 4)
  set c := √(4 * (1 / 10 : ℝ) / (9 * 4))
  have hab : a * (b + c) ≤ 53 / 10 * (7 / 2 + 11 / 100) := mul_le_mul h1 (by linarith) (by positivity) (by norm_num)
  have hY0 : 0 ≤ 1 / 4 * (2 + 121 / 50 + a * (b + c) / 2) := by positivity
  have hY : 1 / 4 * (2 + 121 / 50 + a * (b + c) / 2) ≤ 7 / 2 := by nlinarith
  have hY2 : (1 / 4 * (2 + 121 / 50 + a * (b + c) / 2)) ^ 2 ≤ (7 / 2) ^ 2 := pow_le_pow_left₀ hY0 hY 2
  norm_num at hY2 ⊢
  nlinarith

/-- The sign condition when the shares are at most `10⁻⁶`. -/
theorem sign_of {P : PRun.PSParams} (hCsg : P.Csg = 5 / 2) (hbp : P.bp = 1 / 10 ^ 4)
    (hSF : P.bSF ≤ 1 / 10 ^ 6) (hU : P.bU ≤ 1 / 10 ^ 6) :
    P.Csg * (P.bSF + 2 * P.bU) ≤ min P.bp 1 := by
  rw [hCsg, hbp]
  rw [show min (1 / 10 ^ 4 : ℝ) 1 = 1 / 10 ^ 4 by norm_num]
  nlinarith

/-- The proviso of Theorem "The count" (d) when the shares are at most `10⁻⁶` and `β_lead ≤ 1.964·10⁻⁴`. -/
theorem proviso_of {P : PRun.PSParams} (hcA : P.cA = 4) (hck : P.ck = 1) (hCrun : P.Crun = 27)
    (hx : P.x = 1 / 10) (haAb : P.aAb = 12) (hCsg : P.Csg = 5 / 2) (hcs : P.cs = 1 / 10 ^ 11)
    (hSF : P.bSF ≤ 1 / 10 ^ 6) (hU : P.bU ≤ 1 / 10 ^ 6)
    (hbl : P.blead ≤ 1964 / 10 ^ 7) :
    (P.Crun + 1) * (P.Dc + P.cbar * P.cs) ≤ P.x / 3 := by
  simp only [PRun.PSParams.Dc, PRun.PSParams.cbar, PRun.PSParams.amax, hcA, hck, hCrun, hx, haAb, hCsg, hcs]
  nlinarith

/-- `β_lead ≤ 1.964·10⁻⁴` at the solve's constants, `K ≥ 1`. -/
theorem blead_le {K : ℝ} (hK : 1 ≤ K) :
    bleadOf (1 / 10 ^ 4) ((8 / 10 ^ 6) ^ 2 / K ^ 2) ((4 / 10 ^ 6) ^ 2) (1 / K) K 12 ≤ 1964 / 10 ^ 7 := by
  have hK0 : 0 < K := by linarith
  have hlam0 : 0 < 1 / K := by positivity
  have hlam1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  unfold bleadOf
  have e1 : √((4 / 10 ^ 6 : ℝ) ^ 2) = 4 / 10 ^ 6 := Real.sqrt_sq (by norm_num)
  have e2 : √((8 / 10 ^ 6 : ℝ) ^ 2 / K ^ 2) * K / 2 = 4 / 10 ^ 6 := by
    rw [← div_pow, Real.sqrt_sq (by positivity)]
    field_simp
    norm_num
  rw [e1, e2]
  have hs : √((12 : ℝ) ^ 2 + 2 * (1 / 10 ^ 4) * (1 / K) + (4 / 10 ^ 6) ^ 2 * (1 / K) ^ 2) ≤ 241 / 20 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have : (1 / K) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  nlinarith [Real.sqrt_nonneg ((12 : ℝ) ^ 2 + 2 * (1 / 10 ^ 4) * (1 / K) + (4 / 10 ^ 6) ^ 2 * (1 / K) ^ 2)]

theorem blead_nonneg {K : ℝ} (hK : 1 ≤ K) :
    0 ≤ bleadOf (1 / 10 ^ 4) ((8 / 10 ^ 6) ^ 2 / K ^ 2) ((4 / 10 ^ 6) ^ 2) (1 / K) K 12 := by
  have hK0 : 0 < K := by linarith
  unfold bleadOf
  positivity

/-- `v_max ≤ 25` at the solve's constants, `K ≥ 1`. -/
theorem vmax_le {K : ℝ} (hK : 1 ≤ K) : vmaxOf (1 / 10 ^ 4) ((4 / 10 ^ 6) ^ 2) (1 / K) 12 ≤ 25 := by
  have hK0 : 0 < K := by linarith
  have hlam1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hlam0 : 0 < 1 / K := by positivity
  unfold vmaxOf
  have hs : √(2 * (1 / 10 ^ 4) * (1 / K) + (4 / 10 ^ 6) ^ 2 * (1 / K) ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have : (1 / K) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  linarith

theorem vmax_nonneg {K : ℝ} : 0 ≤ vmaxOf (1 / 10 ^ 4) ((4 / 10 ^ 6) ^ 2) (1 / K) 12 := by
  unfold vmaxOf
  positivity

variable {D : ℕ} {G : ℝ}

namespace Shares

variable (B : Base D G) (A : Absorb D G)
include B A

theorem one_le_K : (1 : ℝ) ≤ K D G := le_trans (by norm_num) (Scales.eight_le_K B A)

omit B A in
theorem pst_nonneg : 0 ≤ (stage D G).pst := by
  show 0 ≤ (stage D G).item3Fail + 3 * ((D : ℝ) ^ 2)⁻¹ + (stage D G).noiseFail
  have h1 : 0 ≤ (stage D G).item3Fail := by
    show 0 ≤ ((stage D G).Λq * (stage D G).m3 / ((stage D G).b3 * ((stage D G).γ * G / D1 D G))) ^ 24
    positivity
  have h2 : 0 ≤ (stage D G).noiseFail := by
    show 0 ≤ 180 / ((D : ℝ) * (stage D G).burn) + 20 * (D : ℝ) / (stage D G).burn
    positivity
  have h3 : 0 ≤ 3 * ((D : ℝ) ^ 2)⁻¹ := by positivity
  linarith

omit A in
theorem stagePlaysN_pos : (0 : ℝ) < (Count.stagePlaysN (stage D G).toOctParams : ℝ) := by
  have hM : 1 ≤ M D G := by
    have := one_le_M B
    exact_mod_cast this
  have hD : 1 ≤ D := B.one_le_Dn
  have : 0 < Count.stagePlaysN (stage D G).toOctParams := by
    show 0 < 4 * (4 * M D G * (⌈(stage D G).T⌉₊ + D))
    positivity
  exact_mod_cast this

omit B A in
theorem Lg_nonneg (P : Persp.PSParams) (hω : P.ω = (4 / 10 ^ 6) ^ 2) (hCa : P.Ca = 12) (j : ℕ) :
    0 ≤ P.Lg j := by
  have hΔ0 : P.Δ0 ^ 2 = 55 * 10 ^ 12 := by
    show √((6 * P.Ca ^ 2 + 16) / P.ω) ^ 2 = _
    rw [hCa, hω, Real.sq_sqrt (by norm_num)]
    norm_num
  have hε0 : 0 < P.ε j := by unfold Persp.PSParams.ε; positivity
  have hε1 : P.ε j ≤ 1 := by
    unfold Persp.PSParams.ε
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have := SolveRegimeAux.one_le_Lg (A := 4 * P.Δ0 ^ 2) (by rw [hΔ0]; norm_num) hε0 hε1
  unfold Persp.PSParams.Lg
  linarith

theorem Bsv_nonneg : 0 ≤ (solve D G).rate * (solve D G).playsBound := by
  have hK := one_le_K B A
  have hh := B.h_pos
  have hrate : 0 ≤ (solve D G).rate := by
    show 0 ≤ h D G * (3 / 2 + 1 + 4 + 3 * ((solve D G).ell : ℝ) * ((solve D G).Z + (solve D G).Δ0))
    have : 0 ≤ (solve D G).Z := by
      show 0 ≤ 1 / (K D G : ℝ) + 3 * (solve D G).Δ0
      have : 0 ≤ (solve D G).Δ0 := Real.sqrt_nonneg _
      positivity
    have : 0 ≤ (solve D G).Δ0 := Real.sqrt_nonneg _
    positivity
  have hLg := Lg_nonneg (solve D G) rfl rfl (solve D G).j1
  have hV : 0 ≤ (solve D G).V := by
    unfold Persp.PSParams.V
    have : (0 : ℝ) < (solve D G).cρ := by show (0 : ℝ) < (8 / 10 ^ 6) ^ 2; norm_num
    have : (0 : ℝ) < (solve D G).cσ := by show (0 : ℝ) < 1; norm_num
    positivity
  have hpl : 0 ≤ (solve D G).playsBound := by
    unfold Persp.PSParams.playsBound
    have : (0 : ℝ) < (solve D G).c := by show (0 : ℝ) < 1 / 10 ^ 11; norm_num
    have : (0 : ℝ) < (solve D G).ω := by show (0 : ℝ) < (4 / 10 ^ 6) ^ 2; norm_num
    positivity
  exact mul_nonneg hrate hpl

/-- **The count's parameters at the point are valid.** -/
theorem count_valid : (count D G).Valid := by
  have hK := one_le_K B A
  have hK0 : (0 : ℝ) ≤ K D G := by linarith
  have hSF0 := bFAt_nonneg B
  have hSF := bFAt_le B A
  have hU0 := bSAt_nonneg B
  have hU := bSAt_le B A
  have hbl := blead_le hK
  have hbl0 := blead_nonneg hK
  have hvm := vmax_le hK
  have hG := B.G_pos
  have hC0 := B.C0_pos
  have hP := stagePlaysN_pos B
  exact
    { K_ge := hK
      cA_pos := by show (0 : ℝ) < 4; norm_num
      ck_pos := by show (0 : ℝ) < 1; norm_num
      ck_sq := by show (1 : ℝ) ^ 2 ≤ 4 / 4; norm_num
      Crun_nonneg := by show (0 : ℝ) ≤ 27; norm_num
      N_ge := Nat.le_ceil _
      N_le := (Nat.ceil_lt_add_one (by positivity)).le
      aAb_ge := by show (1 : ℝ) ≤ 12; norm_num
      vmax_nonneg := vmax_nonneg
      vmax_lt := by show vmaxOf (1 / 10 ^ 4) ((4 / 10 ^ 6) ^ 2) (1 / (K D G : ℝ)) 12 < 30; linarith
      x_pos := by show (0 : ℝ) < 1 / 10; norm_num
      Jub_nonneg := by show (0 : ℝ) ≤ 9 / 200; norm_num
      Jub_le := by show (9 / 200 : ℝ) ≤ 209 / 200; norm_num
      cxi0_ge := by show (2 : ℝ) ≤ 121 / 50; norm_num
      CJ_ge := CJ_ge_of rfl rfl rfl rfl rfl rfl rfl
      pst_nonneg := le_max_of_le_left pst_nonneg
      bSF_nonneg := hSF0
      bU_nonneg := hU0
      Csg_nonneg := by show (0 : ℝ) ≤ 5 / 2; norm_num
      blead_nonneg := hbl0
      cs_nonneg := by show (0 : ℝ) ≤ 1 / 10 ^ 11; norm_num
      B0_nonneg := by
        show 0 ≤ (Count.stagePlaysN (stage D G).toOctParams : ℝ) * (29 / 60 * G / C0 D G)
        positivity
      B1_pos := by
        show 0 < (Count.stagePlaysN (stage D G).toOctParams : ℝ) * (11 / 5 * G)
        positivity
      Bsv_nonneg := Bsv_nonneg B A
      sign := sign_of rfl rfl hSF hU
      proviso := proviso_of rfl rfl rfl rfl rfl rfl rfl hSF hU hbl
      grad := grad_of rfl rfl rfl rfl rfl rfl rfl rfl }

end Shares

end PSAtF

end BcoDim.PMain
