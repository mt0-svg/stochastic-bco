/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.PMain.Params.Shares

/-!
# The stage's regime (R') at the point

`PSAtF.stage_regime`: under `Base` and `Absorb`, the stage of `psPointAtF D G` is in the regime (R')
(`StageParams.Regime'`): the conditions of the items (`RegimeCore`) and the shares' bound `3 + b_ng + b_norm ≤ 12`.

* the lag `κ = D^{1/6} ≤ D^{1/4}`; `R ≤ D₁`; `C₀ = 25 log(2D/G) ≥ 25 log(250 · 2^{1/2} R/(G D^{1/2}))` from
  `250 · 2^{1/2} R ≤ 2 D^{3/2}`; `M ≥ log(10⁶ C₀ D) ≥ log(4·10⁴ D₁/R)`;
* the step `h = B₀ η = G/(C₀ κ²)` and `L_U ≤ 4κ/D^{1/2}`, so `16 h L_U ≤ 64/C₀ ≤ 1`;
* `T_B = R² C₀ κ²/G² ≥ C₀ ≥ 10`; `432 C_L² = 864 ≤ D`; `4 ≤ B₀ = D`.

Junk values: none beyond those of `Base`.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

namespace PSAtF

variable {D : ℕ} {G : ℝ}

namespace Shares

variable (B : Base D G) (A : Absorb D G)
include B

theorem stage_h_eq : (stage D G).h = G / (C0 D G * kap D ^ 2) := by
  have hκo := stage_κ D G
  have := B.C0_pos
  have := B.kap_pos
  have := B.D_pos
  show (D : ℝ) * (G / (C0 D G * (stage D G).κ ^ 2 * D)) = _
  rw [hκo]
  field_simp

include A

theorem stage_LU_le : (stage D G).LU ≤ 4 * kap D / √(D : ℝ) := by
  have hκo := stage_κ D G
  have hG := B.G_pos
  have hκ := B.kap_ge_one
  have hn : (10 ^ 6 : ℝ) ≤ D := B.D_ge
  have hR := Scales.R_pos B
  have hGR := Scales.GD_le_R_sq B A
  have hsn : 0 < √(D : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsnn : √(D : ℝ) ≤ D := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hpi : √(2 : ℝ) * √(2 / π) ≤ 6 / 5 := by
    rw [← Real.sqrt_mul (by norm_num), Real.sqrt_le_left (by norm_num)]
    have := Real.pi_gt_three
    rw [show (2 : ℝ) * (2 / π) = 4 / π by ring, div_le_iff₀ (by positivity)]
    nlinarith
  have hGR' : G / R D G ^ 2 ≤ 1 / D := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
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

/-- **The stage's regime (R') at the point.** -/
theorem stage_regime : (stage D G).Regime' := by
  have hD := B.D_pos
  have hD1 := B.one_le_D
  have hG := B.G_pos
  have hG1 := B.G_le_one
  have hκ := B.kap_ge_one
  have hκ0 := B.kap_pos
  have hC0 := B.C0_ge
  have hR := Scales.R_pos B
  have hR1 := Scales.one_le_R B A
  have hD1p := Scales.D1_pos B
  have hcR := (Base.cR_pos (D := D) (G := G))
  have hsD : 0 < √(D : ℝ) := Real.sqrt_pos.2 hD
  have hsD1 : 1 ≤ √(D : ℝ) := by rw [Real.one_le_sqrt]; exact hD1
  have hDn : 864 ≤ D := by
    have : (864 : ℝ) ≤ D := le_trans (by norm_num) B.D_ge
    exact_mod_cast this
  refine
    { pos_n := by show 1 ≤ D; omega
      pos_G := hG
      G_le := hG1
      pos_s := by show 0 < 1 / kap D; positivity
      s_le := by show 1 / kap D ≤ 1; exact (div_le_one hκ0).2 hκ
      lag := by
        show 1 / (1 / kap D) ≤ (D : ℝ) ^ (1 / 4 : ℝ)
        rw [one_div_one_div]
        exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      pos_R := hR
      R_le_D := Scales.R_le_D1 B A
      CL_pos := by show 0 < √2; positivity
      C0_ge := ⟨?_, by show 25 ≤ C0 D G; linarith⟩
      M_ge := ⟨by
        have h6 : (6 : ℝ) ≤ (M D G : ℝ) := by linarith [M_ge150 B]
        show 6 ≤ M D G
        exact_mod_cast h6, ?_⟩
      B0_ge := by show 4 ≤ D; omega
      B0_le := le_rfl
      hLU_le := ?_
      TB_ge := ?_
      CL_n := ?_
      Cpad_zero := rfl
      p_pos := by show 1 ≤ 24; norm_num
      Λq_pos := lt_of_lt_of_le one_pos (le_max_left _ _)
      δ'_pos := by show 0 < ((D : ℝ) ^ 2)⁻¹; positivity
      δ'_lt := by
        show ((D : ℝ) ^ 2)⁻¹ < 1
        apply inv_lt_one_of_one_lt₀
        nlinarith [B.D_ge]
      c3_pos := by show (0 : ℝ) < 30; norm_num
      dS_pos := le_rfl
      w_nonneg := by
        show 0 ≤ w D G
        unfold w
        have := Cw_nonneg
        have := B.L1_nonneg
        positivity
      norm_le := by
        have h1 := bng_le B A
        have h2 := bNorm_le B
        linarith
      p_even := by show (24 : ℕ) = 2 * (24 / 2); norm_num
      Λq_mom := ?_ }
  · -- `C₀ ≥ 25 log(250 C_L R/(G √n))`
    show 25 * log (250 * √2 * R D G / (G * √(D : ℝ))) ≤ 25 * ell D G
    have h := Scales.R250_le B A
    have hpos : 0 < 250 * √2 * R D G / (G * √(D : ℝ)) := by positivity
    have hle : 250 * √2 * R D G / (G * √(D : ℝ)) ≤ 2 * D / G := by
      rw [div_le_div_iff₀ (by positivity) hG]
      nlinarith
    have := Real.log_le_log hpos hle
    unfold ell
    linarith
  · -- `log(4·10⁴ D₁/R) ≤ M`
    show log (40000 * (D1 D G / R D G)) ≤ (M D G : ℝ)
    refine le_trans ?_ (M_ge (D := D) (G := G))
    have hr : D1 D G / R D G = √(C0 D G * D) / cR D G := Scales.ratio B
    have hr0 : 0 < D1 D G / R D G := by positivity
    apply Real.log_le_log (by positivity)
    have h1 : D1 D G / R D G ≤ √(C0 D G * D) := by
      rw [hr]; exact div_le_self (Real.sqrt_nonneg _) (Base.one_le_cR (D := D) (G := G))
    have h2 : √(C0 D G * D) ≤ C0 D G * D := by
      rw [Real.sqrt_le_left (by positivity)]
      have : 1 ≤ C0 D G * D := by nlinarith
      nlinarith
    nlinarith
  · -- `16 h L_U ≤ 1`
    show 16 * (stage D G).h * (stage D G).LU ≤ 1
    rw [stage_h_eq B]
    have hLU := stage_LU_le B A
    have hLU0 : 0 ≤ (stage D G).LU := by
      show 0 ≤ 5 / 2 * √2 * (stage D G).κ * √(2 / π) / √(D : ℝ) + 1 / (R D G ^ 2 / G)
      rw [stage_κ]
      positivity
    have hh0 : 0 ≤ G / (C0 D G * kap D ^ 2) := by positivity
    calc 16 * (G / (C0 D G * kap D ^ 2)) * (stage D G).LU ≤ 16 * (G / (C0 D G * kap D ^ 2)) * (4 * kap D / √(D : ℝ)) :=
          mul_le_mul_of_nonneg_left hLU (by positivity)
      _ = 64 * G / (C0 D G * kap D * √(D : ℝ)) := by field_simp; ring
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : 1 ≤ kap D * √(D : ℝ) := by nlinarith
          have : C0 D G ≤ C0 D G * (kap D * √(D : ℝ)) := le_mul_of_one_le_right (by linarith) this
          nlinarith
  · -- `T_B ≥ 10`
    show (10 : ℝ) ≤ R D G ^ 2 / G / (G / (C0 D G * (stage D G).κ ^ 2 * D)) / D
    rw [stage_κ]
    have e : R D G ^ 2 / G / (G / (C0 D G * kap D ^ 2 * D)) / D = R D G ^ 2 * C0 D G * kap D ^ 2 / G ^ 2 := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have h1 : 1 ≤ R D G ^ 2 := one_le_pow₀ hR1
    have h2 : 1 ≤ kap D ^ 2 := one_le_pow₀ hκ
    have h3 : G ^ 2 ≤ 1 := by nlinarith
    have h4 : 1 ≤ R D G ^ 2 * kap D ^ 2 := by nlinarith
    nlinarith
  · -- `432 C_L² ≤ n`
    show 432 * √2 ^ 2 ≤ (D : ℝ)
    rw [Real.sq_sqrt (by norm_num)]
    have : (864 : ℝ) ≤ D := by exact_mod_cast hDn
    linarith
  · show Stage.Mom.momK (24 / 2) ≤ (max 1 (Stage.Mom.momK 12)) ^ 24
    have h1 : (1 : ℝ) ≤ max 1 (Stage.Mom.momK 12) := le_max_left _ _
    exact (le_max_right _ _).trans (le_self_pow₀ h1 (by norm_num))

end Shares

end PSAtF

end BcoDim.PMain
