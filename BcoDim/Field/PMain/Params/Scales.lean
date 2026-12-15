/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.PMain.Params.Base
public import BcoDim.PMain.LearnerKR

/-!
# The scales `K` and `R` of the point at every large dimension

`PSAtF.Absorb D G`: the absorptions of the powers of `ℓ = log(2D/G) ≤ 32 D^{1/30}` that the scales use, each an
instance of `Asymp.eventually_polylog_le` (`eventually12_absorb`):

* `64 A_R² ℓ¹² ≤ D`, so `8 c_R ≤ (C₀ D)^{1/2}` (`K ≥ 8`, `R ≤ D₁`, the proviso of the window of Proposition "The regime of the solve");
* `25 ℓ ≤ D^{5/12}`, so `R² ≥ D/C₀ ≥ D^{7/12} ≥ G D` and `R ≥ 1`;
* `100 A_R c_D ℓ⁸ ≤ D`, so `R ≤ A_R c_D ℓ⁸ D^{1/2}/5`: `250 · 2^{1/2} R ≤ 2 D^{3/2}`, `R ≤ D²`, `K ≤ D`;
* `125·10¹⁴ c_D² ℓ⁴ ≤ D^{7/12}` (the share `b₅`), `2^{100}·1280 ℓ⁴ ≤ D^{1/6}` (link 1's centre),
  `2500 ℓ² ≤ D^{1/10}` (`K² ≤ D^{1/10} R²`).

The scales (`Scales.*`, from `Base` and `Absorb`): `(C₀ D)^{1/2}/c_R ≤ K ≤ 2 (C₀ D)^{1/2}/c_R`, `K ≥ 8`,
`D₁ ≤ K R ≤ 2 D₁`, `1 ≤ R ≤ D₁`, `G D ≤ R²`, `R ≤ D²`, `K ≤ D`, `K² ≤ D^{1/10} R²`, and
`250 · 2^{1/2} R ≤ 2 D^{3/2}`.

Junk values: none; `√(C₀ D)` is the square root of a positive real under `Base`.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

namespace PSAtF

/-- The absorptions of the powers of `ℓ` that the scales and the shares use. -/
structure Absorb (D : ℕ) (G : ℝ) : Prop where
  a1 : 64 * AR ^ 2 * ell D G ^ 12 ≤ D
  a2 : 25 * ell D G ≤ (D : ℝ) ^ (5 / 12 : ℝ)
  a3 : 100 * AR * cD * ell D G ^ 8 ≤ D
  a4 : 125 * 10 ^ 14 * cD ^ 2 * ell D G ^ 4 ≤ (D : ℝ) ^ (7 / 12 : ℝ)
  a5 : 2 ^ 100 * 1280 * ell D G ^ 4 ≤ (D : ℝ) ^ (1 / 6 : ℝ)
  a6 : 2500 * ell D G ^ 2 ≤ (D : ℝ) ^ (1 / 10 : ℝ)

/-- `K ℓ^j ≤ D^β` at every large `D`, uniformly in `G` in the range, when `j/30 < β`. -/
theorem eventually12_polylog (K β : ℝ) (j : ℕ) (hlt : (j : ℝ) * (1 / 30) < β) :
    Eventually12 fun D G => K * ell D G ^ j ≤ (D : ℝ) ^ β := by
  obtain ⟨D0, h0⟩ := Asymp.eventually_polylog_le K 32 0 β (1 / 30) j (by linarith)
  obtain ⟨D1, h1⟩ := eventually12_base
  refine ⟨max D0 D1, fun D hD G hG => ?_⟩
  have B := h1 D (le_of_max_le_right hD) G hG
  have h := h0 D (le_of_max_le_left hD) (ell D G) B.ell_pos.le B.ell_le
  rwa [Real.rpow_zero, mul_one] at h

theorem eventually12_absorb : Eventually12 Absorb := by
  have e1 := (eventually12_polylog (64 * AR ^ 2) 1 12 (by norm_num)).and
    (eventually12_polylog 25 (5 / 12) 1 (by norm_num))
  have e2 := (eventually12_polylog (100 * AR * cD) 1 8 (by norm_num)).and
    (eventually12_polylog (125 * 10 ^ 14 * cD ^ 2) (7 / 12) 4 (by norm_num))
  have e3 := (eventually12_polylog (2 ^ 100 * 1280) (1 / 6) 4 (by norm_num)).and
    (eventually12_polylog 2500 (1 / 10) 2 (by norm_num))
  refine ((e1.and e2).and e3).mono fun D G h => ?_
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := h
  rw [Real.rpow_one] at h1 h3
  rw [pow_one] at h2
  exact ⟨h1, h2, h3, h4, h5, h6⟩

namespace Scales

variable {D : ℕ} {G : ℝ} (B : Base D G) (A : Absorb D G)
include B

theorem C0D_pos : 0 < C0 D G * D := mul_pos B.C0_pos B.D_pos

theorem sqrtC0D_pos : 0 < √(C0 D G * D) := Real.sqrt_pos.2 (C0D_pos B)

theorem D1_pos : 0 < D1 D G := lt_of_lt_of_le B.D_pos B.D1_ge

theorem ratio : D1 D G / R D G = √(C0 D G * D) / cR D G :=
  learnerKR_ratio B.C0_pos B.D_pos (Base.cR_pos (D := D) (G := G)) (D1_pos B)

theorem R_pos : 0 < R D G := by
  unfold R
  have := D1_pos B
  have := (Base.cR_pos (D := D) (G := G))
  have := sqrtC0D_pos B
  positivity

theorem K_ge : √(C0 D G * D) / cR D G ≤ K D G :=
  learnerKR_le_K B.C0_pos B.D_pos (Base.cR_pos (D := D) (G := G)) (D1_pos B)

include A

theorem eight_cR_le : 8 * cR D G ≤ √(C0 D G * D) := by
  have h1 := B.cR_le
  have h0 := (Base.cR_pos (D := D) (G := G))
  have hℓ := B.ell_pos
  have h2 : (8 * cR D G) ^ 2 ≤ 64 * AR ^ 2 * ell D G ^ 12 := by
    have h3 : cR D G ^ 2 ≤ (AR * ell D G ^ 6) ^ 2 := pow_le_pow_left₀ h0.le h1 2
    nlinarith
  have h4 : (D : ℝ) ≤ C0 D G * D := le_mul_of_one_le_left B.D_pos.le (le_trans (by norm_num) B.C0_ge)
  have h5 : (8 * cR D G) ^ 2 ≤ C0 D G * D := by linarith [A.a1]
  calc 8 * cR D G = √((8 * cR D G) ^ 2) := (Real.sqrt_sq (by linarith)).symm
    _ ≤ √(C0 D G * D) := Real.sqrt_le_sqrt h5

theorem cR_le_sqrt : cR D G ≤ √(C0 D G * D) := by
  have := eight_cR_le B A
  have := (Base.cR_pos (D := D) (G := G))
  linarith

theorem K_le : (K D G : ℝ) ≤ 2 * (√(C0 D G * D) / cR D G) :=
  learnerKR_K_le B.C0_pos B.D_pos (Base.cR_pos (D := D) (G := G)) (D1_pos B) (cR_le_sqrt B A)

theorem eight_le_K : (8 : ℝ) ≤ K D G := by
  refine le_trans ?_ (K_ge B)
  rw [le_div_iff₀ (Base.cR_pos (D := D) (G := G))]
  exact eight_cR_le B A

theorem R_le_D1 : R D G ≤ D1 D G := by
  have hs := sqrtC0D_pos B
  have h := cR_le_sqrt B A
  have hD1 := D1_pos B
  unfold R
  rw [div_le_iff₀ hs]
  nlinarith

omit A in
theorem D1_le_KR : D1 D G ≤ K D G * R D G := by
  have hR := R_pos B
  have h := Nat.le_ceil (D1 D G / R D G)
  rw [div_le_iff₀ hR] at h
  exact h

theorem KR_le : K D G * R D G ≤ 2 * D1 D G := by
  have hR := R_pos B
  have h := K_le B A
  rw [← ratio B] at h
  have := mul_le_mul_of_nonneg_right h hR.le
  rwa [mul_assoc, div_mul_cancel₀ _ hR.ne'] at this

omit A in
theorem R_sq_ge : D / C0 D G ≤ R D G ^ 2 := by
  have h := learnerKR_R_sq_ge B.C0_pos B.D_pos (Base.cR_pos (D := D) (G := G)) B.D1_ge
  have h1 : (1 : ℝ) ≤ cR D G ^ 2 := one_le_pow₀ (Base.one_le_cR (D := D) (G := G))
  have h2 : (D : ℝ) / C0 D G ≤ cR D G ^ 2 * D / C0 D G := by
    apply div_le_div_of_nonneg_right _ B.C0_pos.le
    nlinarith [B.D_pos]
  exact h2.trans h

/-- `D^{7/12} ≤ D/C₀`. -/
theorem rpow_le_div_C0 : (D : ℝ) ^ (7 / 12 : ℝ) ≤ D / C0 D G := by
  have hD := B.D_pos
  rw [le_div_iff₀ B.C0_pos]
  have e : (D : ℝ) = (D : ℝ) ^ (7 / 12 : ℝ) * (D : ℝ) ^ (5 / 12 : ℝ) := by
    rw [← Real.rpow_add hD]
    norm_num
  have h := A.a2
  have h0 : 0 ≤ (D : ℝ) ^ (7 / 12 : ℝ) := Real.rpow_nonneg hD.le _
  calc (D : ℝ) ^ (7 / 12 : ℝ) * C0 D G = (D : ℝ) ^ (7 / 12 : ℝ) * (25 * ell D G) := rfl
    _ ≤ (D : ℝ) ^ (7 / 12 : ℝ) * (D : ℝ) ^ (5 / 12 : ℝ) := mul_le_mul_of_nonneg_left h h0
    _ = D := e.symm

omit A in
theorem GD_le_rpow : G * D ≤ (D : ℝ) ^ (7 / 12 : ℝ) := by
  have hD := B.D_pos
  have h := mul_le_mul_of_nonneg_right B.G_le hD.le
  have e : (D : ℝ) ^ (-(5 / 12 : ℝ)) * D = (D : ℝ) ^ (7 / 12 : ℝ) := by
    calc (D : ℝ) ^ (-(5 / 12 : ℝ)) * D = (D : ℝ) ^ (-(5 / 12 : ℝ)) * (D : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = (D : ℝ) ^ (-(5 / 12 : ℝ) + 1) := by rw [← Real.rpow_add hD]
      _ = (D : ℝ) ^ (7 / 12 : ℝ) := by norm_num
  linarith

theorem GD_le_R_sq : G * D ≤ R D G ^ 2 :=
  (GD_le_rpow B).trans ((rpow_le_div_C0 B A).trans (R_sq_ge B))

theorem one_le_R : 1 ≤ R D G := by
  have h1 : (1 : ℝ) ≤ (D : ℝ) ^ (7 / 12 : ℝ) := one_le_rpow B.one_le_D (by norm_num)
  have h2 := (rpow_le_div_C0 B A).trans (R_sq_ge B)
  have hR := R_pos B
  nlinarith

omit A in
theorem R_le_poly : R D G ≤ AR * cD * ell D G ^ 8 * √(D : ℝ) / 5 := by
  have hD := B.D_pos
  have hs5 : 5 * √(D : ℝ) ≤ √(C0 D G * D) := by
    have e : 5 * √(D : ℝ) = √(25 * D) := by
      rw [Real.sqrt_mul (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_trans (by norm_num) B.C0_ge) hD.le)
  have hsD : 0 < √(D : ℝ) := Real.sqrt_pos.2 hD
  have hnum : cR D G * D1 D G ≤ AR * ell D G ^ 6 * (cD * D * ell D G ^ 2) :=
    mul_le_mul B.cR_le B.D1_le (D1_pos B).le (mul_nonneg AR_pos.le (pow_nonneg B.ell_pos.le 6))
  have hss : √(D : ℝ) * √(D : ℝ) = D := Real.mul_self_sqrt hD.le
  unfold R
  rw [div_le_iff₀ (sqrtC0D_pos B)]
  have hX : 0 ≤ AR * cD * ell D G ^ 8 * √(D : ℝ) / 5 := by
    have := AR_pos
    have := cD_pos
    have := B.ell_pos
    positivity
  calc cR D G * D1 D G ≤ AR * ell D G ^ 6 * (cD * D * ell D G ^ 2) := hnum
    _ = AR * cD * ell D G ^ 8 * (√(D : ℝ) * √(D : ℝ)) := by rw [hss]; ring
    _ = AR * cD * ell D G ^ 8 * √(D : ℝ) / 5 * (5 * √(D : ℝ)) := by ring
    _ ≤ AR * cD * ell D G ^ 8 * √(D : ℝ) / 5 * √(C0 D G * D) := mul_le_mul_of_nonneg_left hs5 hX

theorem R250_le : 250 * √2 * R D G ≤ 2 * (D * √(D : ℝ)) := by
  have h := R_le_poly B
  have hs2 : √(2 : ℝ) ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsD : 0 ≤ √(D : ℝ) := Real.sqrt_nonneg _
  have hR := R_pos B
  have ha3 := A.a3
  have hX : 0 ≤ AR * cD * ell D G ^ 8 := by
    have := AR_pos
    have := cD_pos
    have := B.ell_pos
    positivity
  have h1 : 250 * √2 * R D G ≤ 375 * R D G := by nlinarith
  have h2 : 375 * R D G ≤ 75 * (AR * cD * ell D G ^ 8) * √(D : ℝ) := by nlinarith
  have h3 : 75 * (AR * cD * ell D G ^ 8) * √(D : ℝ) ≤ 2 * (D * √(D : ℝ)) := by nlinarith
  linarith

theorem R_le_sq : R D G ≤ (D : ℝ) ^ 2 := by
  have h := R250_le B A
  have hD := B.D_pos
  have hs : √(D : ℝ) ≤ D := by
    rw [Real.sqrt_le_left hD.le]
    nlinarith [B.one_le_D]
  have hs2 : 1 ≤ √(2 : ℝ) := by rw [Real.one_le_sqrt]; norm_num
  have hR := R_pos B
  nlinarith

theorem K_le_D : (K D G : ℝ) ≤ D := by
  have h := K_le B A
  have hc := (Base.one_le_cR (D := D) (G := G))
  have hs := sqrtC0D_pos B
  have hℓ1 : 100 * ell D G ≤ D := by
    have h8 : ell D G ≤ ell D G ^ 8 := le_self_pow₀ (le_trans (by norm_num) B.ell_ge) (by norm_num)
    have hARcD : 1 ≤ AR * cD := by
      have : cR0 ≤ AR := by
        unfold AR
        have := Cw_nonneg
        nlinarith [cR0_pos]
      have h2 : (1 : ℝ) ≤ cR0 := by norm_num [cR0]
      have h3 : (1 : ℝ) ≤ cD := by norm_num [cD]
      nlinarith
    have := A.a3
    have hℓ := B.ell_pos
    nlinarith
  have h1 : √(C0 D G * D) / cR D G ≤ √(C0 D G * D) := div_le_self hs.le hc
  have h2 : √(C0 D G * D) ≤ D / 2 := by
    rw [Real.sqrt_le_left (by linarith [B.D_pos])]
    have : C0 D G * D = 25 * ell D G * D := rfl
    nlinarith [B.D_pos, B.one_le_D]
  linarith

theorem K_sq_le : (K D G : ℝ) ^ 2 ≤ (D : ℝ) ^ (1 / 10 : ℝ) * R D G ^ 2 := by
  have h := learnerKR_K_sq_le_R_sq B.C0_pos B.D_pos (Base.cR_pos (D := D) (G := G)) B.D1_ge (cR_le_sqrt B A)
  have hc4 : 1 ≤ cR D G ^ 4 := one_le_pow₀ (Base.one_le_cR (D := D) (G := G))
  have hC : 4 * C0 D G ^ 2 / cR D G ^ 4 ≤ (D : ℝ) ^ (1 / 10 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    have e : 4 * C0 D G ^ 2 = 2500 * ell D G ^ 2 := by unfold C0; ring
    have h0 : 0 ≤ (D : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_nonneg B.D_pos.le _
    rw [e]
    nlinarith [A.a6]
  exact h.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))

end Scales

end PSAtF

end BcoDim.PMain
