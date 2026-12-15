/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.PMain.Params.Defs
public import BcoDim.PMain.Range
public import BcoDim.Main.Orders.Depth
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The orders of the point's parameters at every large dimension

`PSAtF.Base D G`: the facts on `(D, G)` that every field of `PSPoint.Valid` at `psPointAtF D G` is derived from by
algebra and by the absorption of the powers of `ℓ = log(2D/G)`:

* `D ≥ 10⁶`, `log D ≥ 150`, `G` in the middle range (`0 < G ≤ D^{-5/12}`), `ℓ ≤ 32 D^{1/30}`;
* link 1's horizon at the level `h/2`: `n₁ ≥ 2` and `log n₁ ≤ 20 ℓ` (`Main.Orders.depth_horizon_real`);
* its depth: `D ≤ D₁ ≤ c_D D ℓ²` with `c_D = 2·10¹⁰ ≥ (16000 C_F m³)^{1/2}` at `kStar`
  (`Main.Orders.depth_depth_real`);
* its logarithm `L₁ = log(2D/(h/2))`: `0 ≤ L₁ ≤ 2ℓ`.

`eventually12_base`: `Base` holds at every large `D`, uniformly in `G` in the range. The derived facts (`Base.*`):
`log D ≤ ℓ`, `κ ≥ 1`, `0 < h ≤ 1/40`, `C₀ ≥ 3750`, `c_{R0} ≤ c_R ≤ A_R ℓ⁶` with `A_R = c_{R0} (1 + 64 C_w)`.

Junk values: none; `log(D/G)` and `log(2D/G)` are read at `D ≥ 10⁶`, `G > 0`.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

open BcoDim.Anchor

namespace PSAtF

/-- The depth constant `c_D = 2·10¹⁰`. -/
noncomputable def cD : ℝ := 2 * 10 ^ 10

/-- The constant of `c_R ≤ A_R ℓ⁶`, `A_R = c_{R0} (1 + 64 C_w)`. -/
noncomputable def AR : ℝ := cR0 * (1 + 64 * Cw)

theorem cD_pos : 0 < cD := by norm_num [cD]

theorem cR0_pos : 0 < cR0 := by norm_num [cR0]

theorem AR_pos : 0 < AR := by
  have := Cw_nonneg
  unfold AR
  have := cR0_pos
  positivity

theorem sqrt_depth_le : √(16000 * (10 ^ 8 : ℝ) * ((400 : ℕ) : ℝ) ^ 3) ≤ cD := by
  rw [Real.sqrt_le_left cD_pos.le]
  norm_num [cD]

theorem D1_eq (D : ℕ) (G : ℝ) : D1 D G =
    √(2 * ((10 ^ 8 : ℝ) * (D : ℝ) ^ 2 * log (max (max 2 (n1 D G : ℝ)) (max (D : ℝ) √(D : ℝ)) ^ (400 : ℕ)) ^ 3)) := by
  simp only [D1, LGPar.D1, LGPar.Fmax, LGPar.LP, LGPar.cP, anchorPar, kStar_CF, kStar_m]

theorem n1_eq (D : ℕ) (G : ℝ) :
    n1 D G = ⌈kStar.Chor * (D : ℝ) ^ 3 * log (2 * D / (h D G / 2)) ^ 8 / (h D G / 2) ^ 2⌉₊ := rfl

/-- The facts on `(D, G)` the point's fields are derived from. -/
structure Base (D : ℕ) (G : ℝ) : Prop where
  D_ge : (10 ^ 6 : ℝ) ≤ D
  logD : 150 ≤ log (D : ℝ)
  G_pos : 0 < G
  G_le : G ≤ (D : ℝ) ^ (-(5 / 12 : ℝ))
  ell_le : ell D G ≤ 32 * (D : ℝ) ^ (1 / 30 : ℝ)
  n1_ge : 2 ≤ n1 D G
  n1_log : log (n1 D G : ℝ) ≤ 20 * ell D G
  D1_ge : (D : ℝ) ≤ D1 D G
  D1_le : D1 D G ≤ cD * D * ell D G ^ 2
  L1_nonneg : 0 ≤ L1 D G
  L1_le : L1 D G ≤ 2 * ell D G

namespace Base

variable {D : ℕ} {G : ℝ} (B : Base D G)
include B

theorem D_pos : (0 : ℝ) < D := lt_of_lt_of_le (by norm_num) B.D_ge

theorem one_le_D : (1 : ℝ) ≤ D := le_trans (by norm_num) B.D_ge

theorem one_le_Dn : 1 ≤ D := by exact_mod_cast B.one_le_D

theorem G_le_one : G ≤ 1 :=
  B.G_le.trans (rpow_le_one_of_one_le_of_nonpos B.one_le_D (by norm_num))

theorem logD_le_ell : log (D : ℝ) ≤ ell D G := by
  unfold ell
  apply Real.log_le_log B.D_pos
  rw [le_div_iff₀ B.G_pos]
  nlinarith [B.G_le_one, B.D_pos]

theorem ell_ge : 150 ≤ ell D G := B.logD.trans B.logD_le_ell

theorem ell_pos : 0 < ell D G := lt_of_lt_of_le (by norm_num) B.ell_ge

theorem kap_ge_one : 1 ≤ kap D := one_le_rpow B.one_le_D (by norm_num)

theorem kap_pos : 0 < kap D := lt_of_lt_of_le one_pos B.kap_ge_one

theorem h_pos : 0 < h D G := by
  unfold h
  have := B.kap_pos
  have := B.G_pos
  positivity


theorem h_le : h D G ≤ 1 / 40 := by
  have h1 : kap D * G ≤ kap D * (D : ℝ) ^ (-(5 / 12 : ℝ)) := mul_le_mul_of_nonneg_left B.G_le B.kap_pos.le
  have h2 : kap D * (D : ℝ) ^ (-(5 / 12 : ℝ)) = (D : ℝ) ^ (-(1 / 4 : ℝ)) := by
    unfold kap
    rw [← rpow_add B.D_pos]
    norm_num
  have h3 : (D : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos B.one_le_D (by norm_num)
  unfold h
  linarith

theorem C0_ge : 3750 ≤ C0 D G := by unfold C0; linarith [B.ell_ge]

theorem C0_pos : 0 < C0 D G := lt_of_lt_of_le (by norm_num) B.C0_ge

theorem wn_nonneg : 0 ≤ wn D G := mul_nonneg Cw_nonneg (pow_nonneg B.L1_nonneg 6)

theorem wn_le : wn D G ≤ 64 * Cw * ell D G ^ 6 := by
  have h6 : L1 D G ^ 6 ≤ (2 * ell D G) ^ 6 := pow_le_pow_left₀ B.L1_nonneg B.L1_le 6
  calc wn D G = Cw * L1 D G ^ 6 := rfl
    _ ≤ Cw * (2 * ell D G) ^ 6 := mul_le_mul_of_nonneg_left h6 Cw_nonneg
    _ = 64 * Cw * ell D G ^ 6 := by ring

omit B in
theorem cR_ge : cR0 ≤ cR D G :=
  le_mul_of_one_le_right cR0_pos.le (le_max_left _ _)

omit B in
theorem cR_pos : 0 < cR D G := lt_of_lt_of_le cR0_pos cR_ge

omit B in
theorem one_le_cR : 1 ≤ cR D G := le_trans (by norm_num [cR0]) cR_ge

theorem cR_le : cR D G ≤ AR * ell D G ^ 6 := by
  have hℓ6 : 1 ≤ ell D G ^ 6 := one_le_pow₀ (le_trans (by norm_num) B.ell_ge)
  have hCw := Cw_nonneg
  have hmax : max 1 (wn D G) ≤ (1 + 64 * Cw) * ell D G ^ 6 := by
    refine max_le ?_ ?_
    · nlinarith
    · have := B.wn_le
      nlinarith
  calc cR D G = cR0 * max 1 (wn D G) := rfl
    _ ≤ cR0 * ((1 + 64 * Cw) * ell D G ^ 6) := mul_le_mul_of_nonneg_left hmax cR0_pos.le
    _ = AR * ell D G ^ 6 := by unfold AR; ring

end Base

/-- `log 80 + log 2 + log 2^200 ≤ 150`, the constant of the horizon's bound. -/
theorem horizon_const_le : log 2 + log kStar.Chor - 2 * log 1 + 2 * log (2 * 40) ≤ 150 := by
  have h80 : log (2 * 40 : ℝ) ≤ 7 * log 2 := by
    have e : (7 : ℝ) * log 2 = log (2 ^ 7) := by rw [Real.log_pow]; norm_num
    rw [e]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hC : log kStar.Chor = 200 * log 2 := by
    rw [kStar_Chor, Real.log_pow]
    norm_num
  have h2 := Real.log_two_lt_d9
  rw [hC, Real.log_one]
  nlinarith

/-- **The orders of the point's parameters**, at every large `D`, uniformly in `G` in the middle range. -/
theorem eventually12_base : Eventually12 Base := by
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → (10 ^ 6 : ℝ) ≤ D ∧ 150 ≤ log (D : ℝ) := by
    refine ⟨⌈exp 150⌉₊ + 10 ^ 6, fun D hD => ?_⟩
    have hc : (⌈exp 150⌉₊ : ℝ) + 10 ^ 6 ≤ D := by exact_mod_cast hD
    have h1 := Nat.le_ceil (exp 150)
    have h2 := exp_pos 150
    refine ⟨by linarith, ?_⟩
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  refine ⟨D0, fun D hD G hG => ?_⟩
  obtain ⟨hD6, hlogD⟩ := hD0 D hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hDr1 : (1 : ℝ) ≤ D := by linarith
  have hD1 : 1 ≤ D := by exact_mod_cast hDr1
  have hGpos := hG.G_pos
  have hG1 := hG.G_le_one hD1
  have hκ1 : 1 ≤ kap D := one_le_rpow hDr1 (by norm_num)
  have hκ0 : 0 < kap D := by linarith
  have hh : h D G = kap D * G / 40 := rfl
  have hhle : h D G ≤ 1 / 40 := hG.level_le_one hD1
  have hhpos : 0 < h D G := by rw [hh]; positivity
  set ℓ' := log ((D : ℝ) / G) with hℓ'
  have hDG : (D : ℝ) ≤ D / G := le_div_self hDpos.le hGpos hG1
  have hlogℓ' : log (D : ℝ) ≤ ℓ' := Real.log_le_log hDpos hDG
  have hℓ'ℓ : ℓ' ≤ ell D G :=
    Real.log_le_log (div_pos hDpos hGpos) (div_le_div_of_nonneg_right (by linarith) hGpos.le)
  have hℓ'1 : 1 ≤ ℓ' := by linarith
  have hL1eq : 2 * (D : ℝ) / (h D G / 2) = 160 * ((D : ℝ) / G) / kap D := by
    rw [hh]
    field_simp
    ring
  have hlogκ : log (kap D) = 1 / 6 * log (D : ℝ) := by
    unfold kap
    rw [Real.log_rpow hDpos]
  have hL1val : log (2 * (D : ℝ) / (h D G / 2)) = log 160 + ℓ' - log (kap D) := by
    rw [hL1eq, Real.log_div (by positivity) hκ0.ne', Real.log_mul (by norm_num) (div_pos hDpos hGpos).ne']
  have h160 : log (160 : ℝ) ≤ 8 * log 2 := by
    have e : (8 : ℝ) * log 2 = log (2 ^ 8) := by rw [Real.log_pow]; norm_num
    rw [e]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h2lt := Real.log_two_lt_d9
  have h160pos : 0 ≤ log (160 : ℝ) := Real.log_nonneg (by norm_num)
  have hlogκ0 : 0 ≤ log (kap D) := Real.log_nonneg hκ1
  have hL2 : ℓ' / 2 ≤ log (2 * (D : ℝ) / (h D G / 2)) := by
    rw [hL1val, hlogκ]
    linarith
  have hL3 : log (2 * (D : ℝ) / (h D G / 2)) ≤ 2 * ℓ' := by
    rw [hL1val]
    linarith
  have hChor : 0 < kStar.Chor := by rw [kStar_Chor]; positivity
  have hcn : 128 ≤ kStar.Chor * D := by
    rw [kStar_Chor]
    have : (128 : ℝ) ≤ 2 ^ 200 := by norm_num
    nlinarith
  have hlow : 1 * G / (2 * 40) ≤ h D G / 2 := by
    rw [hh]
    nlinarith
  obtain ⟨hn12, hn1log⟩ := Main.Orders.depth_horizon_real kStar.Chor 1 40 G D (h D G / 2) ℓ' hChor one_pos
    (by norm_num) hGpos hDr1 hcn hlow (by linarith) hℓ' hlogℓ' hℓ'1 hL2 hL3
    (horizon_const_le.trans (by linarith))
  have hn1R : (2 : ℝ) ≤ (n1 D G : ℝ) := by
    rw [n1_eq]
    exact_mod_cast hn12
  have hTn : max 1 (1 / (2 * (10 ^ 8 : ℝ))) ≤ log (D : ℝ) := max_le (by linarith) (by linarith)
  obtain ⟨hD1lo, hD1hi⟩ := Main.Orders.depth_depth_real (10 ^ 8) 400 D ℓ' (n1 D G) (by norm_num) (by norm_num)
    hDr1 hℓ'1 hlogℓ' hTn hn1R (by rw [n1_eq]; exact hn1log)
  have hℓ'0 : 0 ≤ ℓ' := by linarith
  refine
    { D_ge := hD6
      logD := hlogD
      G_pos := hGpos
      G_le := hG.G_le_pow
      ell_le := hG.ell_le hD1
      n1_ge := by rw [n1_eq]; exact hn12
      n1_log := by rw [n1_eq]; linarith
      D1_ge := by rw [D1_eq]; exact hD1lo
      D1_le := ?_
      L1_nonneg := by unfold L1; linarith
      L1_le := by unfold L1; linarith }
  rw [D1_eq]
  refine hD1hi.trans ?_
  have hsq : ℓ' ^ 2 ≤ ell D G ^ 2 := pow_le_pow_left₀ hℓ'0 hℓ'ℓ 2
  have := sqrt_depth_le
  have h0 : 0 ≤ √(16000 * (10 ^ 8 : ℝ) * ((400 : ℕ) : ℝ) ^ 3) := Real.sqrt_nonneg _
  calc √(16000 * (10 ^ 8 : ℝ) * ((400 : ℕ) : ℝ) ^ 3) * D * ℓ' ^ 2 ≤ cD * D * ℓ' ^ 2 := by gcongr
    _ ≤ cD * D * ell D G ^ 2 := by gcongr; exact mul_nonneg cD_pos.le hDpos.le

end PSAtF

end BcoDim.PMain
