/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Params.Scales

/-!
# The stage's shares at the point

The stage of `psPointAt D G` (`PSAt.stage`) read at the centre level `Λ = C_J K²`, under `Base` and `Absorb`
(Lemma G.1 of the paper, Lemma G.3 of the paper):

* the `W₂` bias: `W₂² ≤ 125 R⁴ G/(κ D²)` (`W2sq_le_gen`, the bound of `Main.shares_W2sq_le` with `G n ≤ R²` in
  place of `n ≤ R²`), so `b₅ = (D₁/R²) W₂ ≤ 125^{1/2} c_D ℓ² (G/κ)^{1/2} ≤ 10⁻⁷`;
* the relaxation times: `log(10⁶ C₀ D) ≤ M`, so `M ≥ log D ≥ 150` and `e^{-M} ≤ 1/(10⁶ C₀ D)`;
* `b₄ = 2^{1/2}/c_R`, `b₃ = 30 b₄`, `b_Lip ≤ 87/c_{R0}` (the width `w = 13 C_w L₁⁶ D` against
  `c_R D₁ ≥ c_{R0} max(1, C_w L₁⁶) D`, and the tail `(4 log D)^{1/2} ≤ 2 M^{1/2}`), the burn-in at the level `Λ` at
  most `1/c_{R0} + b₅`;
* `b_F(Λ) ≤ 10⁻⁶`, `b_S(Λ) ≤ 10⁻⁶`, `R e_N(Λ) ≤ G`, and at the level of (R'), `b_ng ≤ 1`, `b_norm ≤ 1`.

Junk values: none; every division is by a positive quantity under `Base`.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

/-- The squared `W₂` bias of a stage: with `h ≤ G/κ²`, `ν ≤ G/n`, `γ = R²/G`, `L_U ≤ 4κ/n^{1/2}`, `Λ ≤ 5κ`,
`C_L² = 2`, `G n ≤ R²` and `G κ ≤ c`, it is at most `(80/3 + 80 + 18c) R⁴ G/(κ n²)`. -/
theorem W2sq_le_gen {h ν γ LU Λ CL κ G R n c : ℝ} (hG : 0 < G) (hκ : 1 ≤ κ) (hn : 1 ≤ n)
    (hR : G * n ≤ R ^ 2) (hh0 : 0 ≤ h) (hh : h ≤ G / κ ^ 2) (hν0 : 0 ≤ ν) (hν : ν ≤ G / n)
    (hγ : γ = R ^ 2 / G) (hLU0 : 0 ≤ LU) (hLU : LU ≤ 4 * κ / √n) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 5 * κ)
    (hCL : CL ^ 2 = 2) (hGκ : G * κ ≤ c) :
    4 / 3 * h ^ 2 * ν * LU * Λ * γ + h ^ 2 * γ ^ 2 * (LU ^ 2 * ν * Λ + 9 * CL ^ 2 * κ ^ 4 * ν ^ 2) ≤
      (80 / 3 + 80 + 18 * c) * (R ^ 4 * G / (κ * n ^ 2)) := by
  have hκ0 : 0 < κ := by linarith
  have hn0 : 0 < n := by linarith
  have hsn : 0 < √n := Real.sqrt_pos.2 hn0
  have hsn2 : √n ^ 2 = n := Real.sq_sqrt hn0.le
  have hsn1 : 1 ≤ √n := by rw [Real.one_le_sqrt]; exact hn
  have hR0 : 0 < R ^ 2 := lt_of_lt_of_le (mul_pos hG hn0) hR
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  have hh2 : h ^ 2 ≤ (G / κ ^ 2) ^ 2 := pow_le_pow_left₀ hh0 hh 2
  have hLU2 : LU ^ 2 ≤ (4 * κ / √n) ^ 2 := pow_le_pow_left₀ hLU0 hLU 2
  have hν2 : ν ^ 2 ≤ (G / n) ^ 2 := pow_le_pow_left₀ hν0 hν 2
  have hA : 4 / 3 * h ^ 2 * ν * LU * Λ * γ ≤ 4 / 3 * (G / κ ^ 2) ^ 2 * (G / n) * (4 * κ / √n) * (5 * κ) * γ := by
    gcongr
  have hA' : 4 / 3 * (G / κ ^ 2) ^ 2 * (G / n) * (4 * κ / √n) * (5 * κ) * γ ≤
      80 / 3 * (R ^ 4 * G / (κ * n ^ 2)) := by
    rw [hγ]
    have e : 4 / 3 * (G / κ ^ 2) ^ 2 * (G / n) * (4 * κ / √n) * (5 * κ) * (R ^ 2 / G) =
        80 / 3 * (R ^ 4 * G / (κ * n ^ 2)) * (G * √n / (κ * R ^ 2)) := by
      field_simp
      rw [show √n ^ 2 = n from hsn2] at *
      nlinarith [hsn2]
    rw [e]
    have hle : G * √n / (κ * R ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : √n ≤ n := by nlinarith
      have : G * √n ≤ G * n := mul_le_mul_of_nonneg_left this hG.le
      nlinarith
    have h0 : 0 ≤ 80 / 3 * (R ^ 4 * G / (κ * n ^ 2)) := by positivity
    nlinarith
  have hB : h ^ 2 * γ ^ 2 * (LU ^ 2 * ν * Λ) ≤ (G / κ ^ 2) ^ 2 * γ ^ 2 * ((4 * κ / √n) ^ 2 * (G / n) * (5 * κ)) := by
    gcongr
  have hB' : (G / κ ^ 2) ^ 2 * γ ^ 2 * ((4 * κ / √n) ^ 2 * (G / n) * (5 * κ)) = 80 * (R ^ 4 * G / (κ * n ^ 2)) := by
    rw [hγ, div_pow (4 * κ) (√n), hsn2]
    field_simp
    ring
  have hC : h ^ 2 * γ ^ 2 * (9 * CL ^ 2 * κ ^ 4 * ν ^ 2) ≤ (G / κ ^ 2) ^ 2 * γ ^ 2 * (9 * 2 * κ ^ 4 * (G / n) ^ 2) := by
    rw [hCL]
    gcongr
  have hC' : (G / κ ^ 2) ^ 2 * γ ^ 2 * (9 * 2 * κ ^ 4 * (G / n) ^ 2) ≤ 18 * c * (R ^ 4 * G / (κ * n ^ 2)) := by
    rw [hγ]
    have e : (G / κ ^ 2) ^ 2 * (R ^ 2 / G) ^ 2 * (9 * 2 * κ ^ 4 * (G / n) ^ 2) =
        18 * (G * κ) * (R ^ 4 * G / (κ * n ^ 2)) := by
      field_simp
      ring
    rw [e]
    have h0 : 0 ≤ R ^ 4 * G / (κ * n ^ 2) := by positivity
    nlinarith
  have hsplit : h ^ 2 * γ ^ 2 * (LU ^ 2 * ν * Λ + 9 * CL ^ 2 * κ ^ 4 * ν ^ 2) =
      h ^ 2 * γ ^ 2 * (LU ^ 2 * ν * Λ) + h ^ 2 * γ ^ 2 * (9 * CL ^ 2 * κ ^ 4 * ν ^ 2) := by ring
  rw [hsplit]
  nlinarith [hA, hA', hB, hB', hC, hC']

namespace PSAt

variable {D : ℕ} {G : ℝ}

theorem stage_κ (D : ℕ) (G : ℝ) : (stage D G).κ = kap D := by
  show 1 / (1 / kap D) = kap D
  rw [one_div_one_div]

theorem stage_γ (D : ℕ) (G : ℝ) : (stage D G).γ = R D G ^ 2 / G := rfl

namespace Shares

variable (B : Base D G) (A : Absorb D G)
include B A

omit A in
theorem Gkap_le : G * kap D ≤ 1 := by
  have hl := B.h_le
  have e : h D G = kap D * G / 40 := rfl
  rw [e] at hl
  linarith

/-- The squared `W₂` bias of the stage at the point. -/
theorem W2sq_le : (stage D G).W2sq ≤ 125 * (R D G ^ 4 * G / (kap D * (D : ℝ) ^ 2)) := by
  have hκo := stage_κ D G
  have hG := B.G_pos
  have hG1 := B.G_le_one
  have hκ := B.kap_ge_one
  have hn : (10 ^ 6 : ℝ) ≤ D := B.D_ge
  have hC0 := B.C0_ge
  have hR := Scales.R_pos B
  have hGR := Scales.GD_le_R_sq B A
  have hsn : 0 < √(D : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsn1 : 1 ≤ √(D : ℝ) := by rw [Real.one_le_sqrt]; linarith
  have hsnn : √(D : ℝ) ≤ D := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hγ := stage_γ D G
  have hh : (stage D G).h = G / (C0 D G * kap D ^ 2) := by
    show (D : ℝ) * (G / (C0 D G * (stage D G).κ ^ 2 * D)) = _
    rw [hκo]
    field_simp
  have hh' : (stage D G).h ≤ G / (stage D G).κ ^ 2 := by
    rw [hh, hκo]
    exact div_le_div_of_nonneg_left hG.le (by positivity) (by nlinarith [pow_pos (by linarith : (0:ℝ) < kap D) 2])
  have hν : (stage D G).ν = G / (4 * C0 D G * D) := rfl
  have hν' : (stage D G).ν ≤ G / D := by
    rw [hν]
    exact div_le_div_of_nonneg_left hG.le (by positivity) (by nlinarith)
  have hpi : √(2 : ℝ) * √(2 / π) ≤ 6 / 5 := by
    rw [← Real.sqrt_mul (by norm_num), Real.sqrt_le_left (by norm_num)]
    have := Real.pi_gt_three
    rw [show (2 : ℝ) * (2 / π) = 4 / π by ring, div_le_iff₀ (by positivity)]
    nlinarith
  have hGR' : G / R D G ^ 2 ≤ 1 / D := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have hLU : (stage D G).LU ≤ 4 * (stage D G).κ / √(D : ℝ) := by
    show 5 / 2 * √2 * (stage D G).κ * √(2 / π) / √(D : ℝ) + 1 / (R D G ^ 2 / G) ≤ _
    rw [hκo, one_div_div]
    have h1 : 5 / 2 * √2 * kap D * √(2 / π) / √(D : ℝ) ≤ 3 * kap D / √(D : ℝ) := by
      apply div_le_div_of_nonneg_right _ hsn.le
      have : 5 / 2 * √2 * kap D * √(2 / π) = 5 / 2 * kap D * (√2 * √(2 / π)) := by ring
      rw [this]
      nlinarith
    have h2 : G / R D G ^ 2 ≤ kap D / √(D : ℝ) := by
      refine hGR'.trans ?_
      rw [div_le_div_iff₀ (by linarith) hsn]
      nlinarith
    have : 3 * kap D / √(D : ℝ) + kap D / √(D : ℝ) = 4 * kap D / √(D : ℝ) := by ring
    linarith
  have hLU0 : 0 ≤ (stage D G).LU := by
    show 0 ≤ 5 / 2 * √2 * (stage D G).κ * √(2 / π) / √(D : ℝ) + 1 / (R D G ^ 2 / G)
    rw [hκo]
    have : 0 < kap D := by linarith
    positivity
  have hΛ : (stage D G).Λ ≤ 5 * (stage D G).κ := by
    show 5 / 2 * √2 * (stage D G).κ + (D : ℝ) / (R D G ^ 2 / G) ≤ _
    rw [hκo]
    have hs2 : √(2 : ℝ) ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : (D : ℝ) / (R D G ^ 2 / G) ≤ 1 := by
      rw [div_div_eq_mul_div, div_le_one (by positivity)]
      nlinarith
    nlinarith
  have hΛ0 : 0 ≤ (stage D G).Λ := by
    show 0 ≤ 5 / 2 * √2 * (stage D G).κ + (D : ℝ) / (R D G ^ 2 / G)
    rw [hκo]
    have : 0 < kap D := by linarith
    positivity
  have hCL : (stage D G).CL ^ 2 = 2 := by
    show √2 ^ 2 = 2
    exact Real.sq_sqrt (by norm_num)
  have hh0 : 0 ≤ (stage D G).h := by
    rw [hh]
    exact div_nonneg hG.le (mul_nonneg (by linarith) (sq_nonneg _))
  have hν0 : 0 ≤ (stage D G).ν := by rw [hν]; positivity
  have key := W2sq_le_gen (h := (stage D G).h) (ν := (stage D G).ν) (γ := (stage D G).γ)
    (LU := (stage D G).LU) (Λ := (stage D G).Λ) (CL := (stage D G).CL) (κ := (stage D G).κ) (G := G)
    (R := R D G) (n := (D : ℝ)) (c := 1) hG (by rw [hκo]; exact hκ) (by linarith) hGR hh0 hh' hν0 hν' hγ
    hLU0 hLU hΛ0 hΛ hCL (by rw [hκo]; exact Gkap_le B)
  have key' : (stage D G).W2sq ≤ (80 / 3 + 80 + 18 * 1) * (R D G ^ 4 * G / ((stage D G).κ * (D : ℝ) ^ 2)) := key
  rw [hκo] at key'
  have h0 : 0 ≤ R D G ^ 4 * G / (kap D * (D : ℝ) ^ 2) := by
    have : 0 < kap D := by linarith
    positivity
  linarith

omit A in
theorem unitInv_eq : (stage D G).unitInv = D1 D G / R D G ^ 2 := by
  have hG := B.G_pos
  show D1 D G / (R D G ^ 2 / G * G) = _
  rw [div_mul_cancel₀ _ hG.ne']

omit A in
/-- `G/κ ≤ D^{-7/12}`. -/
theorem G_div_kap_le : G / kap D ≤ (D : ℝ) ^ (-(7 / 12 : ℝ)) := by
  have hD := B.D_pos
  have hκ := B.kap_pos
  rw [div_le_iff₀ hκ]
  have e : (D : ℝ) ^ (-(7 / 12 : ℝ)) * kap D = (D : ℝ) ^ (-(5 / 12 : ℝ)) := by
    unfold kap
    rw [← Real.rpow_add hD]
    norm_num
  rw [e]
  exact B.G_le

/-- **The share `b₅` at the point**: `b₅ ≤ 10⁻⁷`. -/
theorem b5_le : (stage D G).b5 ≤ 1 / 10 ^ 7 := by
  have hW := W2sq_le B A
  have hR := Scales.R_pos B
  have hD := B.D_pos
  have hκ := B.kap_pos
  have hG := B.G_pos
  have hD1 := Scales.D1_pos B
  have hb5 : (stage D G).b5 = D1 D G / R D G ^ 2 * √(stage D G).W2sq := by
    show (stage D G).unitInv * √(stage D G).W2sq = _
    rw [unitInv_eq B]
  set z := G / kap D with hzdef
  have hz0 : 0 ≤ z := div_nonneg hG.le hκ.le
  have e : 125 * (R D G ^ 4 * G / (kap D * (D : ℝ) ^ 2)) = (R D G ^ 2 / D) ^ 2 * (125 * z) := by
    rw [hzdef]
    field_simp
  have h1 : √(stage D G).W2sq ≤ R D G ^ 2 / D * √(125 * z) := by
    calc √(stage D G).W2sq ≤ √(125 * (R D G ^ 4 * G / (kap D * (D : ℝ) ^ 2))) := Real.sqrt_le_sqrt hW
      _ = R D G ^ 2 / D * √(125 * z) := by
          rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h2 : (stage D G).b5 ≤ D1 D G / D * √(125 * z) := by
    rw [hb5]
    calc D1 D G / R D G ^ 2 * √(stage D G).W2sq ≤ D1 D G / R D G ^ 2 * (R D G ^ 2 / D * √(125 * z)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = D1 D G / D * √(125 * z) := by field_simp
  have h3 : D1 D G / D ≤ cD * ell D G ^ 2 := by
    rw [div_le_iff₀ hD]
    linarith [B.D1_le]
  have h4 : D1 D G / D * √(125 * z) ≤ cD * ell D G ^ 2 * √(125 * z) :=
    mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
  have hcl : 0 ≤ cD * ell D G ^ 2 := mul_nonneg cD_pos.le (sq_nonneg _)
  have h5 : cD * ell D G ^ 2 * √(125 * z) ≤ 1 / 10 ^ 7 := by
    have e2 : cD * ell D G ^ 2 * √(125 * z) = √((cD * ell D G ^ 2) ^ 2 * (125 * z)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcl]
    rw [e2, Real.sqrt_le_left (by norm_num)]
    have hz : z ≤ (D : ℝ) ^ (-(7 / 12 : ℝ)) := G_div_kap_le B
    have hq : 0 < (D : ℝ) ^ (-(7 / 12 : ℝ)) := Real.rpow_pos_of_pos hD _
    have hp : (D : ℝ) ^ (7 / 12 : ℝ) * (D : ℝ) ^ (-(7 / 12 : ℝ)) = 1 := by
      rw [← Real.rpow_add hD]
      norm_num
    have ha := mul_le_mul_of_nonneg_right A.a4 hq.le
    rw [hp] at ha
    calc (cD * ell D G ^ 2) ^ 2 * (125 * z) ≤ (cD * ell D G ^ 2) ^ 2 * (125 * (D : ℝ) ^ (-(7 / 12 : ℝ))) := by
          gcongr
      _ = 125 * 10 ^ 14 * cD ^ 2 * ell D G ^ 4 * (D : ℝ) ^ (-(7 / 12 : ℝ)) / 10 ^ 14 := by ring
      _ ≤ 1 / 10 ^ 14 := by rw [div_le_div_iff_of_pos_right (by norm_num)]; exact ha
      _ = (1 / 10 ^ 7) ^ 2 := by norm_num
  linarith

/-! ### The relaxation times and the tail -/

omit B A in
theorem M_ge : log (10 ^ 6 * C0 D G * D) ≤ (M D G : ℝ) := Nat.le_ceil _

omit A in
theorem M_pos_arg : 0 < 10 ^ 6 * C0 D G * D := by
  have := B.C0_pos
  have := B.D_pos
  positivity

omit A in
theorem M_le : (M D G : ℝ) ≤ log (10 ^ 6 * C0 D G * D) + 1 := by
  have h0 : 0 ≤ log (10 ^ 6 * C0 D G * D) :=
    Real.log_nonneg (by nlinarith [B.C0_ge, B.one_le_D])
  exact (Nat.ceil_lt_add_one h0).le

omit A in
theorem logD_le_M : log (D : ℝ) ≤ M D G := by
  refine le_trans (Real.log_le_log B.D_pos ?_) M_ge
  nlinarith [B.C0_ge, B.D_pos]

omit A in
theorem M_ge150 : (150 : ℝ) ≤ M D G := B.logD.trans (logD_le_M B)

omit A in
theorem one_le_M : (1 : ℝ) ≤ M D G := le_trans (by norm_num) (M_ge150 B)

omit A in
theorem expM_le : exp (-(M D G : ℝ)) ≤ 1 / (10 ^ 6 * C0 D G * D) := by
  have h := (M_ge (D := D) (G := G))
  have hp := M_pos_arg B
  rw [one_div, ← Real.exp_log hp, ← Real.exp_neg]
  exact Real.exp_le_exp.2 (by linarith)

omit B A in
theorem tail_eq : (stage D G).tail = √(2 * log ((D : ℝ) ^ 2)) := by
  show √(2 * log (1 / ((D : ℝ) ^ 2)⁻¹)) = _
  rw [one_div, inv_inv]

omit A in
theorem tail_le : (stage D G).tail ≤ 2 * √(M D G : ℝ) := by
  rw [tail_eq]
  have e : 2 * √(M D G : ℝ) = √(4 * (M D G : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e]
  apply Real.sqrt_le_sqrt
  rw [Real.log_pow]
  have := logD_le_M B
  push_cast
  linarith

omit B A in
theorem tail_nonneg : 0 ≤ (stage D G).tail := Real.sqrt_nonneg _

/-! ### The factors of the shares -/

omit B A in
theorem sqrtMC0D : √((M D G : ℝ) * C0 D G * D) = √(M D G : ℝ) * √(C0 D G * D) := by
  rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg _)]

omit A in
theorem sqrtC0D_mul_R : √(C0 D G * D) * R D G = cR D G * D1 D G := by
  have hs := Scales.sqrtC0D_pos B
  unfold R
  field_simp

omit A in
theorem L0_eq : (stage D G).L0 = √5 * G / (2 * (√(M D G : ℝ) * (cR D G * D1 D G))) := by
  show √5 * G / (2 * √((M D G : ℝ) * C0 D G * D) * R D G) = _
  rw [sqrtMC0D, mul_assoc 2, mul_assoc (√(M D G : ℝ)), sqrtC0D_mul_R B]

omit A in
theorem sqrtM_pos : 0 < √(M D G : ℝ) := Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (one_le_M B))

omit A in
theorem one_le_sqrtM : 1 ≤ √(M D G : ℝ) := by rw [Real.one_le_sqrt]; exact one_le_M B

omit A in
theorem w_le : w D G * cR0 ≤ 13 * cR D G * D1 D G := by
  have h1 : wn D G ≤ max 1 (wn D G) := le_max_right _ _
  have h0 : 0 ≤ wn D G := B.wn_nonneg
  have hD := B.D1_ge
  have e : w D G = 13 * wn D G * D := by unfold w wn; ring
  have e2 : cR D G = cR0 * max 1 (wn D G) := rfl
  rw [e, e2]
  have := cR0_pos
  have hD0 := B.D_pos
  have hm : 0 ≤ max 1 (wn D G) := le_trans zero_le_one (le_max_left _ _)
  have : wn D G * D ≤ max 1 (wn D G) * D1 D G := mul_le_mul h1 hD hD0.le hm
  nlinarith

omit B A in
/-- The Gaussian share on the far body, `b_Lip ≤ 87/c_{R0}`, generic in the factors. -/
theorem bLip_gen {s5 pi w t D1 sM cR cR0 : ℝ} (hs5' : s5 ≤ 9 / 4) (hpi0 : 0 ≤ pi)
    (hpi : pi ≤ 16 / 5) (hw0 : 0 ≤ w) (hw : w * cR0 ≤ 13 * cR * D1) (ht0 : 0 ≤ t) (ht : t ≤ 2 * sM)
    (hD1 : 0 < D1) (hsM : 1 ≤ sM) (hcR0 : 0 < cR0) (hcR : cR0 ≤ cR) :
    s5 * (pi * w + 3 * D1 * t) / (2 * sM * cR * D1) ≤ 87 / cR0 := by
  have hcR' : 0 < cR := lt_of_lt_of_le hcR0 hcR
  rw [div_le_div_iff₀ (by positivity) hcR0]
  have hcD : 0 ≤ cR * D1 := by positivity
  have a1 : s5 * pi * (w * cR0) ≤ 9 / 4 * (16 / 5) * (13 * cR * D1) := by
    have : s5 * pi ≤ 9 / 4 * (16 / 5) := mul_le_mul hs5' hpi hpi0 (by norm_num)
    exact mul_le_mul this hw (by positivity) (by norm_num)
  have a2 : s5 * (3 * D1 * t) * cR0 ≤ 9 / 4 * (3 * D1 * (2 * sM)) * cR := by
    have h1 : 3 * D1 * t ≤ 3 * D1 * (2 * sM) := by gcongr
    have h2 : s5 * (3 * D1 * t) ≤ 9 / 4 * (3 * D1 * (2 * sM)) :=
      mul_le_mul hs5' h1 (by positivity) (by norm_num)
    exact mul_le_mul h2 hcR hcR0.le (by positivity)
  have a3 : cR * D1 ≤ sM * (cR * D1) := le_mul_of_one_le_left hcD hsM
  nlinarith

omit A in
theorem bLip_le : (stage D G).bLip ≤ 87 / cR0 := by
  have hL := L0_eq B
  have hG := B.G_pos
  have hsM := sqrtM_pos B
  have hD1 := Scales.D1_pos B
  have hcR := (Base.cR_pos (D := D) (G := G))
  have e : (stage D G).bLip = √5 * (π * w D G + 3 * D1 D G * (stage D G).tail) /
      (2 * √(M D G : ℝ) * cR D G * D1 D G) := by
    show (stage D G).L0 / G * (π * w D G + 3 * D1 D G * (stage D G).tail) = _
    rw [hL]
    field_simp
  rw [e]
  have hs5 : √(5 : ℝ) ≤ 9 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hw0 : 0 ≤ w D G := by
    unfold w
    have := Cw_nonneg
    have := B.L1_nonneg
    have := B.D_pos
    positivity
  exact bLip_gen hs5 Real.pi_pos.le (by linarith [Real.pi_lt_d2]) hw0 (w_le B)
    tail_nonneg (tail_le B) hD1 (one_le_sqrtM B) cR0_pos Base.cR_ge

omit A in
theorem b4_eq : (stage D G).b4 = √2 / cR D G := by
  have hR := Scales.R_pos B
  have hs := Scales.sqrtC0D_pos B
  have hcR := (Base.cR_pos (D := D) (G := G))
  have hD1 := Scales.D1_pos B
  have e1 : √(2 * R D G ^ 2 / (C0 D G * D)) = R D G * √2 / √(C0 D G * D) := by
    rw [show 2 * R D G ^ 2 / (C0 D G * D) = R D G ^ 2 * (2 / (C0 D G * D)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR.le, Real.sqrt_div (by norm_num)]
    ring
  show (stage D G).unitInv * √(2 * R D G ^ 2 / (C0 D G * D)) = _
  rw [unitInv_eq B, e1]
  have h := sqrtC0D_mul_R B
  field_simp
  rw [mul_comm (R D G) _, h]
  ring

omit A in
theorem b4_le : (stage D G).b4 ≤ 3 / 2 / cR0 := by
  rw [b4_eq B]
  have hs2 : √(2 : ℝ) ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc √2 / cR D G ≤ 3 / 2 / cR D G := div_le_div_of_nonneg_right hs2 (Base.cR_pos (D := D) (G := G)).le
    _ ≤ 3 / 2 / cR0 := div_le_div_of_nonneg_left (by norm_num) cR0_pos Base.cR_ge

omit A in
theorem b4_nonneg : 0 ≤ (stage D G).b4 := by
  rw [b4_eq B]
  exact div_nonneg (Real.sqrt_nonneg _) (Base.cR_pos (D := D) (G := G)).le

omit A in
theorem b5_nonneg : 0 ≤ (stage D G).b5 := by
  show 0 ≤ (stage D G).unitInv * √(stage D G).W2sq
  rw [unitInv_eq B]
  have := Scales.D1_pos B
  have := Scales.R_pos B
  positivity

omit A in
/-- The burn-in's factor: `(D₁/R²) (R²/(2C₀))^{1/2} ≤ D₁/R`. -/
theorem burn_first_le : D1 D G / R D G ^ 2 * √(R D G ^ 2 / (2 * C0 D G)) ≤ D1 D G / R D G := by
  have hR := Scales.R_pos B
  have hD1 := Scales.D1_pos B
  have h1 : √(R D G ^ 2 / (2 * C0 D G)) ≤ R D G := by
    rw [Real.sqrt_le_left hR.le]
    exact div_le_self (sq_nonneg _) (by linarith [B.C0_ge])
  calc D1 D G / R D G ^ 2 * √(R D G ^ 2 / (2 * C0 D G)) ≤ D1 D G / R D G ^ 2 * R D G :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = D1 D G / R D G := by field_simp

/-- **The burn-in at the centre level**: `b_bu(Λ) ≤ 1/c_{R0} + b₅`. -/
theorem bbuAt_le : (stage D G).bbuAt (Lam D G) ≤ 1 / cR0 + (stage D G).b5 := by
  have hR := Scales.R_pos B
  have hD1 := Scales.D1_pos B
  have hcR := (Base.cR_pos (D := D) (G := G))
  have hE := expM_le B
  have hE0 : 0 < exp (-(M D G : ℝ)) := Real.exp_pos _
  have hE1 : exp (-(M D G : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [one_le_M B])
  set r := D1 D G / R D G with hr
  have hr_eq : r = √(C0 D G * D) / cR D G := Scales.ratio B
  have hr8 : 8 ≤ r := by
    rw [hr_eq, le_div_iff₀ hcR]
    exact Scales.eight_cR_le B A
  have hK := Scales.K_le B A
  rw [← hr_eq] at hK
  have hK0 : (0 : ℝ) ≤ K D G := Nat.cast_nonneg _
  have hsΛ : √(2 * Lam D G) ≤ 1234 * r := by
    have e : √(2 * Lam D G) = √(2 * CJ) * K D G := by
      rw [show 2 * Lam D G = 2 * CJ * (K D G : ℝ) ^ 2 from by unfold Lam; ring,
        Real.sqrt_mul (by norm_num [CJ]), Real.sqrt_sq hK0]
    have h617 : √(2 * CJ) ≤ 617 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num [CJ]
    rw [e]
    nlinarith [Real.sqrt_nonneg (2 * CJ)]
  have hb5 := b5_nonneg B
  have hb5e : (stage D G).b5 = D1 D G / R D G ^ 2 * √(stage D G).W2sq := by
    show (stage D G).unitInv * √(stage D G).W2sq = _
    rw [unitInv_eq B]
  have hfirst := burn_first_le B
  have e : (stage D G).bbuAt (Lam D G) = exp (-(M D G : ℝ)) * (D1 D G / R D G ^ 2 * √(R D G ^ 2 / (2 * C0 D G)))
      + exp (-(M D G : ℝ)) * (r * √(2 * Lam D G)) + exp (-(M D G : ℝ)) * (stage D G).b5 := by
    show (stage D G).unitInv * (exp (-(M D G : ℝ)) * (√(R D G ^ 2 / (2 * C0 D G)) +
      √(2 * Lam D G) * R D G + √(stage D G).W2sq)) = _
    rw [hb5e, unitInv_eq B, hr]
    field_simp
  rw [e]
  have hr2 : r ^ 2 = C0 D G * D / cR D G ^ 2 := by
    rw [hr_eq, div_pow, Real.sq_sqrt (Scales.C0D_pos B).le]
  have hX : exp (-(M D G : ℝ)) * r ^ 2 ≤ 1 / (10 ^ 6 * cR D G ^ 2) := by
    rw [hr2]
    have hc := Scales.C0D_pos B
    calc exp (-(M D G : ℝ)) * (C0 D G * D / cR D G ^ 2) ≤ 1 / (10 ^ 6 * C0 D G * D) * (C0 D G * D / cR D G ^ 2) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
      _ = 1 / (10 ^ 6 * cR D G ^ 2) := by have h1 : C0 D G ≠ 0 := B.C0_pos.ne'; have h2 : (D : ℝ) ≠ 0 := B.D_pos.ne'; field_simp
  have hcR2 : cR0 ≤ cR D G ^ 2 := by
    have h1 := (Base.one_le_cR (D := D) (G := G))
    nlinarith [Base.cR_ge (D := D) (G := G)]
  have hY : 1 / (10 ^ 6 * cR D G ^ 2) ≤ 1 / (10 ^ 6 * cR0) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by have := cR0_pos; positivity)
    have := cR0_pos
    linarith
  have h1 : exp (-(M D G : ℝ)) * (D1 D G / R D G ^ 2 * √(R D G ^ 2 / (2 * C0 D G))) ≤
      exp (-(M D G : ℝ)) * r ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hE0.le
    refine hfirst.trans ?_
    rw [← hr]
    nlinarith
  have h2 : exp (-(M D G : ℝ)) * (r * √(2 * Lam D G)) ≤ 1234 * (exp (-(M D G : ℝ)) * r ^ 2) := by
    have := mul_le_mul_of_nonneg_left hsΛ (by linarith : (0 : ℝ) ≤ r)
    nlinarith
  have h3 : exp (-(M D G : ℝ)) * (stage D G).b5 ≤ (stage D G).b5 := mul_le_of_le_one_left hb5 hE1
  have hcR0 := cR0_pos
  have h4 : 1235 * (1 / (10 ^ 6 * cR0)) ≤ 1 / cR0 := by
    rw [show 1235 * (1 / (10 ^ 6 * cR0)) = (1235 / 10 ^ 6) * (1 / cR0) by field_simp]
    have : 0 < 1 / cR0 := by positivity
    nlinarith
  nlinarith

/-! ### The shares at the centre level -/

omit A in
theorem bbuAt_nonneg : 0 ≤ (stage D G).bbuAt (Lam D G) := by
  show 0 ≤ (stage D G).unitInv * (exp (-(M D G : ℝ)) * (√(R D G ^ 2 / (2 * C0 D G)) +
      √(2 * Lam D G) * R D G + √(stage D G).W2sq))
  rw [unitInv_eq B]
  have := Scales.D1_pos B
  have := Scales.R_pos B
  positivity

theorem bngAt_le : (stage D G).bngAt (Lam D G) ≤ 95 / 2 / cR0 + 2 / 10 ^ 7 := by
  have h3 := b4_le B
  have h5 := b5_le B A
  have hb := bbuAt_le B A
  show 30 * (stage D G).b4 + (stage D G).b4 + (stage D G).b5 + (stage D G).bbuAt (Lam D G) ≤ _
  have : 30 * (3 / 2 / cR0) + 3 / 2 / cR0 + 1 / cR0 = 95 / 2 / cR0 := by ring
  linarith

omit A in
theorem bngAt_nonneg : 0 ≤ (stage D G).bngAt (Lam D G) := by
  show 0 ≤ 30 * (stage D G).b4 + (stage D G).b4 + (stage D G).b5 + (stage D G).bbuAt (Lam D G)
  have := b4_nonneg B
  have := b5_nonneg B
  have := bbuAt_nonneg B
  linarith

omit A in
theorem bLip_nonneg : 0 ≤ (stage D G).bLip := by
  show 0 ≤ (stage D G).L0 / G * (π * w D G + 3 * D1 D G * (stage D G).tail)
  rw [L0_eq B]
  have := Scales.D1_pos B
  have := (Base.cR_pos (D := D) (G := G))
  have := B.G_pos
  have := tail_nonneg (D := D) (G := G)
  have hw0 : 0 ≤ w D G := by
    unfold w
    have := Cw_nonneg
    have := B.L1_nonneg
    have := B.D_pos
    positivity
  have := Real.pi_pos
  positivity

/-- **The stage's share on `S` at the centre level**: `b_F(Λ) ≤ 10⁻⁶`. -/
theorem bFAt_le : (stage D G).bFAt (Lam D G) ≤ 1 / 10 ^ 6 := by
  have h1 := bLip_le B
  have h2 := bngAt_le B A
  show (stage D G).bLip + 3 * (stage D G).bngAt (Lam D G) ≤ _
  have : 87 / cR0 + 3 * (95 / 2 / cR0 + 2 / 10 ^ 7) ≤ 1 / 10 ^ 6 := by norm_num [cR0]
  linarith

omit A in
theorem bFAt_nonneg : 0 ≤ (stage D G).bFAt (Lam D G) := by
  show 0 ≤ (stage D G).bLip + 3 * (stage D G).bngAt (Lam D G)
  have := bLip_nonneg B
  have := bngAt_nonneg B
  linarith

omit B A in
/-- The first term of `b_S`, generic in the factors. -/
theorem bS_first_gen {s5 pi t sM cR cR0 : ℝ} (hs5' : s5 ≤ 9 / 4) (hpi0 : 0 ≤ pi)
    (hpi : pi ≤ 16 / 5) (ht0 : 0 ≤ t) (ht : t ≤ 2 * sM) (hsM : 1 ≤ sM) (hcR0 : 0 < cR0) (hcR : cR0 ≤ cR) :
    s5 * (pi / 2 + t) / (2 * sM * cR) ≤ 5 / cR0 := by
  have hcR' : 0 < cR := lt_of_lt_of_le hcR0 hcR
  rw [div_le_div_iff₀ (by positivity) hcR0]
  have a1 : pi / 2 + t ≤ 2 * sM + 2 * sM := by linarith
  have a2 : s5 * (pi / 2 + t) ≤ 9 / 4 * (4 * sM) := mul_le_mul hs5' (by linarith) (by positivity) (by norm_num)
  have a3 : s5 * (pi / 2 + t) * cR0 ≤ 9 / 4 * (4 * sM) * cR := mul_le_mul a2 hcR hcR0.le (by positivity)
  nlinarith

omit A in
theorem bS_first_le : D1 D G * (stage D G).L0 * (π / 2 * √((1 : ℕ) : ℝ) + (stage D G).tail) / G ≤ 5 / cR0 := by
  have hL := L0_eq B
  have hG := B.G_pos
  have hsM := sqrtM_pos B
  have hD1 := Scales.D1_pos B
  have hcR := (Base.cR_pos (D := D) (G := G))
  have e : D1 D G * (stage D G).L0 * (π / 2 * √((1 : ℕ) : ℝ) + (stage D G).tail) / G =
      √5 * (π / 2 + (stage D G).tail) / (2 * √(M D G : ℝ) * cR D G) := by
    rw [hL, Nat.cast_one, Real.sqrt_one, mul_one]
    field_simp
  rw [e]
  have hs5 : √(5 : ℝ) ≤ 9 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  exact bS_first_gen hs5 Real.pi_pos.le (by linarith [Real.pi_lt_d2]) tail_nonneg
    (tail_le B) (one_le_sqrtM B) cR0_pos Base.cR_ge

/-- **The stage's share on the held line at the centre level**: `b_S(Λ) ≤ 10⁻⁶`. -/
theorem bSAt_le : (stage D G).bSAt (Lam D G) ≤ 1 / 10 ^ 6 := by
  have h1 := bS_first_le B
  have h2 := bngAt_le B A
  show D1 D G * (stage D G).L0 * (π / 2 * √((1 : ℕ) : ℝ) + (stage D G).tail) / G + (stage D G).bngAt (Lam D G) ≤ _
  have : 5 / cR0 + (95 / 2 / cR0 + 2 / 10 ^ 7) ≤ 1 / 10 ^ 6 := by norm_num [cR0]
  linarith

omit A in
theorem bSAt_nonneg : 0 ≤ (stage D G).bSAt (Lam D G) := by
  show 0 ≤ D1 D G * (stage D G).L0 * (π / 2 * √((1 : ℕ) : ℝ) + (stage D G).tail) / G + (stage D G).bngAt (Lam D G)
  have := bngAt_nonneg B
  have hL := L0_eq B
  have := Scales.D1_pos B
  have := (Base.cR_pos (D := D) (G := G))
  have := B.G_pos
  have := tail_nonneg (D := D) (G := G)
  have := sqrtM_pos B
  have := Real.pi_pos
  have : 0 ≤ D1 D G * (stage D G).L0 * (π / 2 * √((1 : ℕ) : ℝ) + (stage D G).tail) / G := by
    rw [hL]
    positivity
  linarith

/-! ### The error in norm and the regime's bounds -/

omit A in
theorem sqrtC0D_ge : 61 * √(D : ℝ) ≤ √(C0 D G * D) := by
  rw [Real.sqrt_mul B.C0_pos.le]
  have h61 : (61 : ℝ) ≤ √(C0 D G) := by
    calc (61 : ℝ) = √(61 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √(C0 D G) := Real.sqrt_le_sqrt (by linarith [B.C0_ge])
  exact mul_le_mul_of_nonneg_right h61 (Real.sqrt_nonneg _)

omit B A in
/-- The Gaussian part of the error in norm, generic in the factors. -/
theorem normQ_gen {s5 pi G sD t sM sC : ℝ} (hs5' : s5 ≤ 9 / 4) (hpi0 : 0 ≤ pi)
    (hpi : pi ≤ 16 / 5) (hG : 0 < G) (hsD : 1 ≤ sD) (ht0 : 0 ≤ t) (ht : t ≤ 2 * sM) (hsM : 1 ≤ sM)
    (hsC : 61 * sD ≤ sC) :
    s5 * G / (2 * (sM * sC)) * (pi / 2 * sD + t) ≤ G / 10 := by
  have hsC0 : 0 < sC := by linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have a1 : pi / 2 * sD + t ≤ 8 / 5 * sD + 2 * sM := by nlinarith
  have a2 : s5 * (pi / 2 * sD + t) ≤ 9 / 4 * (8 / 5 * sD + 2 * sM) :=
    mul_le_mul hs5' a1 (by positivity) (by norm_num)
  have a3 : sM * sC ≥ 61 * sD := by nlinarith
  have a4 : sM * sC ≥ 61 * sM := by nlinarith
  have a5 : s5 * G * (pi / 2 * sD + t) ≤ G * (9 / 4 * (8 / 5 * sD + 2 * sM)) := by nlinarith
  nlinarith

omit A in
theorem normQ_le : R D G * (stage D G).L0 * (π / 2 * √(D : ℝ) + (stage D G).tail) ≤ G / 10 := by
  have hR := Scales.R_pos B
  have e : R D G * (stage D G).L0 = √5 * G / (2 * (√(M D G : ℝ) * √(C0 D G * D))) := by
    show R D G * (√5 * G / (2 * √((M D G : ℝ) * C0 D G * D) * R D G)) = _
    rw [sqrtMC0D]
    field_simp
  rw [e]
  have hs5 : √(5 : ℝ) ≤ 9 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsD : 1 ≤ √(D : ℝ) := by rw [Real.one_le_sqrt]; exact B.one_le_D
  exact normQ_gen hs5 Real.pi_pos.le (by linarith [Real.pi_lt_d2]) B.G_pos hsD tail_nonneg
    (tail_le B) (one_le_sqrtM B) (sqrtC0D_ge B)

/-- **The stage's error in norm at the centre level**: `R e_N(Λ) ≤ G`. -/
theorem eNorm_le : R D G * (stage D G).eNormAt (Lam D G) ≤ G := by
  have hQ := normQ_le B
  have hR := Scales.R_pos B
  have hD1 := Scales.D1_pos B
  have hRD := Scales.R_le_D1 B A
  have hG := B.G_pos
  have hb := bngAt_le B A
  have hb0 := bngAt_nonneg B
  have hb1 : (stage D G).bngAt (Lam D G) ≤ 1 / 2 := by
    have : 95 / 2 / cR0 + 2 / 10 ^ 7 ≤ (1 : ℝ) / 2 := by norm_num [cR0]
    linarith
  have e : R D G * (stage D G).eNormAt (Lam D G) = R D G * (stage D G).L0 * (π / 2 * √(D : ℝ) + (stage D G).tail) +
      (stage D G).bngAt (Lam D G) * G * (R D G / D1 D G) := by
    show R D G * ((stage D G).L0 * (π / 2 * √(D : ℝ) + (stage D G).tail) +
      (stage D G).bngAt (Lam D G) * G / D1 D G) = _
    field_simp
  rw [e]
  have hr : R D G / D1 D G ≤ 1 := (div_le_one hD1).2 hRD
  have h2 : (stage D G).bngAt (Lam D G) * G * (R D G / D1 D G) ≤ 1 / 2 * G * 1 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right hb1 hG.le) hr (by positivity) (by positivity)
  linarith

/-- The burn-in at the regime's level: `b_bu ≤ 1/c_{R0} + b₅`. -/
theorem bbu_le : (stage D G).bbu ≤ 1 / cR0 + (stage D G).b5 := by
  have hR := Scales.R_pos B
  have hD1 := Scales.D1_pos B
  have hcR := (Base.cR_pos (D := D) (G := G))
  have hE := expM_le B
  have hE0 : 0 < exp (-(M D G : ℝ)) := Real.exp_pos _
  have hE1 : exp (-(M D G : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [one_le_M B])
  set r := D1 D G / R D G with hr
  have hr_eq : r = √(C0 D G * D) / cR D G := Scales.ratio B
  have hr8 : 8 ≤ r := by
    rw [hr_eq, le_div_iff₀ hcR]
    exact Scales.eight_cR_le B A
  have hb5 := b5_nonneg B
  have hb5e : (stage D G).b5 = D1 D G / R D G ^ 2 * √(stage D G).W2sq := by
    show (stage D G).unitInv * √(stage D G).W2sq = _
    rw [unitInv_eq B]
  have hs : √(R D G ^ 2 / (2 * C0 D G) + 16 * R D G ^ 2) ≤ 5 * R D G := by
    rw [Real.sqrt_le_left (by linarith)]
    have : R D G ^ 2 / (2 * C0 D G) ≤ R D G ^ 2 :=
      div_le_self (sq_nonneg _) (by linarith [B.C0_ge])
    nlinarith
  have e : (stage D G).bbu = exp (-(M D G : ℝ)) * (D1 D G / R D G ^ 2 *
      √(R D G ^ 2 / (2 * C0 D G) + 16 * R D G ^ 2)) + exp (-(M D G : ℝ)) * (stage D G).b5 := by
    show (stage D G).unitInv * (exp (-(M D G : ℝ)) * (√(R D G ^ 2 / (2 * C0 D G) + 16 * R D G ^ 2) +
      √(stage D G).W2sq)) = _
    rw [hb5e, unitInv_eq B]
    ring
  rw [e]
  have h1 : D1 D G / R D G ^ 2 * √(R D G ^ 2 / (2 * C0 D G) + 16 * R D G ^ 2) ≤ 5 * r := by
    calc D1 D G / R D G ^ 2 * √(R D G ^ 2 / (2 * C0 D G) + 16 * R D G ^ 2) ≤ D1 D G / R D G ^ 2 * (5 * R D G) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 5 * r := by rw [hr]; field_simp
  have hr2 : r ^ 2 = C0 D G * D / cR D G ^ 2 := by
    rw [hr_eq, div_pow, Real.sq_sqrt (Scales.C0D_pos B).le]
  have hX : exp (-(M D G : ℝ)) * r ^ 2 ≤ 1 / (10 ^ 6 * cR D G ^ 2) := by
    rw [hr2]
    have hc := Scales.C0D_pos B
    calc exp (-(M D G : ℝ)) * (C0 D G * D / cR D G ^ 2) ≤ 1 / (10 ^ 6 * C0 D G * D) * (C0 D G * D / cR D G ^ 2) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
      _ = 1 / (10 ^ 6 * cR D G ^ 2) := by
          have h1 : C0 D G ≠ 0 := B.C0_pos.ne'
          have h2 : (D : ℝ) ≠ 0 := B.D_pos.ne'
          field_simp
  have hcR2 : cR0 ≤ cR D G ^ 2 := by
    have h1 := (Base.one_le_cR (D := D) (G := G))
    nlinarith [Base.cR_ge (D := D) (G := G)]
  have hY : 1 / (10 ^ 6 * cR D G ^ 2) ≤ 1 / (10 ^ 6 * cR0) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by have := cR0_pos; positivity)
    have := cR0_pos
    linarith
  have h2 : exp (-(M D G : ℝ)) * (D1 D G / R D G ^ 2 * √(R D G ^ 2 / (2 * C0 D G) + 16 * R D G ^ 2)) ≤
      5 * (exp (-(M D G : ℝ)) * r ^ 2) := by
    have ha := mul_le_mul_of_nonneg_left h1 hE0.le
    have hrr : r ≤ r ^ 2 := by nlinarith
    have hb := mul_le_mul_of_nonneg_left hrr hE0.le
    linarith
  have h3 : exp (-(M D G : ℝ)) * (stage D G).b5 ≤ (stage D G).b5 := mul_le_of_le_one_left hb5 hE1
  have hcR0 := cR0_pos
  have h4 : 5 * (1 / (10 ^ 6 * cR0)) ≤ 1 / cR0 := by
    rw [show 5 * (1 / (10 ^ 6 * cR0)) = (5 / 10 ^ 6) * (1 / cR0) by field_simp]
    have : 0 < 1 / cR0 := by positivity
    nlinarith
  nlinarith

/-- The non-Gaussian part at the regime's level is at most `1`. -/
theorem bng_le : (stage D G).bng ≤ 1 := by
  have h3 := b4_le B
  have h5 := b5_le B A
  have hb := bbu_le B A
  show 30 * (stage D G).b4 + (stage D G).b4 + (stage D G).b5 + (stage D G).bbu ≤ 1
  have : 30 * (3 / 2 / cR0) + 3 / 2 / cR0 + 1 / 10 ^ 7 + (1 / cR0 + 1 / 10 ^ 7) ≤ 1 := by norm_num [cR0]
  linarith

omit A in
/-- The Gaussian error in norm, in units of `R`, is at most `1/10`. -/
theorem bNorm_le : (stage D G).bNorm ≤ 1 / 10 := by
  have hQ := normQ_le B
  have hR := Scales.R_pos B
  have hG := B.G_pos
  have e : (stage D G).bNorm = R D G * (stage D G).L0 * (π / 2 * √(D : ℝ) + (stage D G).tail) / G := by
    show R D G ^ 2 / G * (stage D G).L0 * (π / 2 * √(D : ℝ) + (stage D G).tail) / R D G = _
    field_simp
  rw [e, div_le_iff₀ hG]
  linarith

end Shares

end PSAt

end BcoDim.PMain
