/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Params.Fail

/-!
# The solve's plays and bill, bounded at a logarithmic scale

At the solve's constants (`SolveConsts`) and under its standing hypotheses, when `log K ≤ 20 s`,
`log R ≤ 40 s` and `-log h ≤ s` for some `s ≥ 1`:

* `V ≤ 10²⁸ (d R² + K² R² + K³) s⁴/h²` (`V_le_gen`, from `Δ₀² = 55·10¹²`, `Z ≤ 3·10⁷`, `H_M + 1/h ≤ 12/h`,
  `H₁ h ≤ 706 s` and `ℓ ≤ 1416 s` of BcoDim/PMain/SolveRegime);
* the bound on the expected plays `30 + 2688 j₁² L_{j₁} V K/(c ω²) ≤ 10⁴⁶ s³ V K` (`j₁ ≤ 185 s`, `L_{j₁} ≤ 164 s`);
* the per-play rate `h (β_B + γ_max + 4 + 3 ℓ Z₊) ≤ 2·10¹¹ s h`;
* the length of a run at the top level `N_{j₁} ≤ 6·10⁴⁶ s V K² + 1`.

The statements: `solveFacts` (the facts of the regime proof at the scale `s`), `solve_V_le`, `solve_plays_le`,
`solve_rate_le`, `solve_Nst_le`.

At the point, `s = 2 log(2D/G)` (BcoDim/PMain/Params/Bill.lean), so every factor is a power of `log(2D/G)`; the solve's
own regime proof reads the same bounds at `s = D^{1/20}`.

Junk values: none; `V > 0`, `c ω² > 0`, `ε_{j₁} > 0` under `Valid`.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

open BcoDim.Persp BcoDim.PMain.SolveRegimeAux

/-- The second moment of a step at the constants, generic in its factors. -/
theorem V_le_gen {Δ0 Ca d R h K Z H1 CK cρ cσ L M s : ℝ} (hΔ0 : Δ0 ^ 2 = 55 * 10 ^ 12) (hΔ00 : 0 ≤ Δ0)
    (hCa : Ca = 12) (hd : 1 ≤ d) (hR : 1 ≤ R) (hh : 0 < h) (hh1 : h ≤ 1) (hK : 1 ≤ K) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ 3 * 10 ^ 7) (hH0 : 0 ≤ H1) (hH1 : H1 * h ≤ 706 * s) (hCK : CK = 1) (hcρ : cρ = (8 / 10 ^ 6) ^ 2)
    (hcσ : cσ = 1) (hL0 : 0 ≤ L) (hL : L ≤ 1416 * s) (hM0 : 0 ≤ M) (hM : M ≤ 12 / h) (hs : 1 ≤ s) :
    2 * (3 * Δ0 + Ca) ^ 2 + 120 * d * R ^ 2 / h ^ 2 + 18 * Δ0 ^ 2 + 120 * K ^ 2 * R ^ 2 / (cρ * h ^ 2) +
        4 * ((Z + 1) ^ 2 + (2 + 4 * H1) ^ 2 + 4 * M ^ 2 + 60 * CK ^ 2 * K ^ 2 * R ^ 2 / h ^ 2) +
        2 * Z ^ 2 * K ^ 3 / cσ * (M ^ 2 + (2 + 2 * L * H1) ^ 2) ≤
      10 ^ 29 * (d * R ^ 2 + K ^ 2 * R ^ 2 + K ^ 3) * s ^ 4 / h ^ 2 := by
  subst hCa hCK hcρ hcσ
  have hΔ0le : Δ0 ≤ 8 * 10 ^ 6 := by nlinarith only [hΔ0, hΔ00]
  have hh2 : 0 < h ^ 2 := by positivity
  have hh21 : h ^ 2 ≤ 1 := by nlinarith only [hh, hh1]
  have hih2 : 1 ≤ 1 / h ^ 2 := by rw [le_div_iff₀ hh2]; linarith only [hh21]
  have hs4 : 1 ≤ s ^ 4 := one_le_pow₀ hs
  have hs24 : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hdR : 1 ≤ d * R ^ 2 := one_le_mul_of_one_le_of_one_le hd hR2
  have hKR : 1 ≤ K ^ 2 * R ^ 2 := one_le_mul_of_one_le_of_one_le hK2 hR2
  have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = d * R ^ 2 + K ^ 2 * R ^ 2 + K ^ 3 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = s ^ 4 / h ^ 2 := ⟨_, rfl⟩
  have hYh : 1 / h ^ 2 ≤ Y := by
    rw [hY, div_le_div_iff_of_pos_right hh2]; exact hs4
  have hY1 : 1 ≤ Y := hih2.trans hYh
  have hY0 : 0 ≤ Y := by linarith only [hY1]
  have hW1 : 1 ≤ W := by rw [hW]; linarith only [hdR, hKR, hK3]
  have hX1 : 1 ≤ W * Y := one_le_mul_of_one_le_of_one_le hW1 hY1
  have hWY0 : 0 ≤ W * Y := by linarith only [hX1]
  have hdW : d * R ^ 2 ≤ W := by rw [hW]; linarith only [hKR, hK3]
  have hKW : K ^ 2 * R ^ 2 ≤ W := by rw [hW]; linarith only [hdR, hK3]
  have hK3W : K ^ 3 ≤ W := by rw [hW]; linarith only [hdR, hKR]
  have hYW : Y ≤ W * Y := le_mul_of_one_le_left hY0 hW1
  -- a quantity `A ≤ W` over `h²` is at most `W Y`
  have key : ∀ A : ℝ, 0 ≤ A → A ≤ W → A / h ^ 2 ≤ W * Y := fun A hA hAW => by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hAW hYh (by positivity) (by linarith only [hW1])
  have c15 : (10 : ℝ) ^ 15 ≤ 10 ^ 15 * (W * Y) := le_mul_of_one_le_right (by norm_num) hX1
  have t1 : 2 * (3 * Δ0 + 12) ^ 2 ≤ 2 * 10 ^ 15 * (W * Y) := by
    have a : (3 * Δ0 + 12) ^ 2 ≤ (3 * (8 * 10 ^ 6) + 12) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hΔ00]) (by linarith only [hΔ0le]) 2
    have b : (3 * (8 * 10 ^ 6) + 12 : ℝ) ^ 2 ≤ 10 ^ 15 := by norm_num
    linarith only [a, b, c15]
  have t2 : 120 * d * R ^ 2 / h ^ 2 ≤ 120 * (W * Y) := by
    rw [mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (key _ (by positivity) hdW) (by norm_num)
  have t3 : 18 * Δ0 ^ 2 ≤ 10 ^ 15 * (W * Y) := by
    rw [hΔ0]
    have b : (18 * (55 * 10 ^ 12) : ℝ) ≤ 10 ^ 15 := by norm_num
    linarith only [b, c15]
  have t4 : 120 * K ^ 2 * R ^ 2 / ((8 / 10 ^ 6) ^ 2 * h ^ 2) ≤ 2 * 10 ^ 12 * (W * Y) := by
    have e : 120 * K ^ 2 * R ^ 2 / ((8 / 10 ^ 6) ^ 2 * h ^ 2) = 120 / (8 / 10 ^ 6) ^ 2 * (K ^ 2 * R ^ 2 / h ^ 2) := by
      field_simp
    rw [e]
    have b : (120 : ℝ) / (8 / 10 ^ 6) ^ 2 ≤ 2 * 10 ^ 12 := by norm_num
    exact mul_le_mul b (key _ (by positivity) hKW) (by positivity) (by norm_num)
  have hZ1 : (Z + 1) ^ 2 ≤ (3 * 10 ^ 7 + 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hZ0]) (by linarith only [hZ]) 2
  have hH1' : 2 + 4 * H1 ≤ 2826 * s / h := by
    rw [le_div_iff₀ hh]
    nlinarith only [hH1, hh, hh1, hs, hH0]
  have hs2Y : s ^ 2 / h ^ 2 ≤ Y := by rw [hY]; exact div_le_div_of_nonneg_right hs24 hh2.le
  have hH1'' : (2 + 4 * H1) ^ 2 ≤ 2826 ^ 2 * (W * Y) := by
    have a : (2 + 4 * H1) ^ 2 ≤ (2826 * s / h) ^ 2 := pow_le_pow_left₀ (by linarith only [hH0]) hH1' 2
    have e : (2826 * s / h) ^ 2 = 2826 ^ 2 * (s ^ 2 / h ^ 2) := by ring
    rw [e] at a
    have b := mul_le_mul_of_nonneg_left (hs2Y.trans hYW) (by norm_num : (0 : ℝ) ≤ 2826 ^ 2)
    linarith only [a, b]
  have hMY : M ^ 2 ≤ 144 * Y := by
    have c : M ^ 2 ≤ (12 / h) ^ 2 := pow_le_pow_left₀ hM0 hM 2
    have e : (12 / h) ^ 2 = 144 * (1 / h ^ 2) := by ring
    rw [e] at c
    linarith only [c, mul_le_mul_of_nonneg_left hYh (by norm_num : (0 : ℝ) ≤ 144)]
  have hM2 : M ^ 2 ≤ 144 * (W * Y) := by
    linarith only [hMY, mul_le_mul_of_nonneg_left hYW (by norm_num : (0 : ℝ) ≤ 144)]
  have hKRh : 60 * 1 ^ 2 * K ^ 2 * R ^ 2 / h ^ 2 ≤ 60 * (W * Y) := by
    have e : 60 * 1 ^ 2 * K ^ 2 * R ^ 2 / h ^ 2 = 60 * (K ^ 2 * R ^ 2 / h ^ 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (key _ (by positivity) hKW) (by norm_num)
  have t5 : 4 * ((Z + 1) ^ 2 + (2 + 4 * H1) ^ 2 + 4 * M ^ 2 + 60 * 1 ^ 2 * K ^ 2 * R ^ 2 / h ^ 2) ≤
      5 * 10 ^ 15 * (W * Y) := by
    have c1 : (3 * 10 ^ 7 + 1 : ℝ) ^ 2 ≤ 10 ^ 15 := by norm_num
    have c3 : (2826 : ℝ) ^ 2 * (W * Y) ≤ 10 ^ 7 * (W * Y) := mul_le_mul_of_nonneg_right (by norm_num) hWY0
    have c4 : (10 : ℝ) ^ 7 * (W * Y) ≤ 10 ^ 15 * (W * Y) := mul_le_mul_of_nonneg_right (by norm_num) hWY0
    linarith only [hZ1, hH1'', hM2, hKRh, c1, c15, c3, c4, hWY0]
  -- the multiplier's term
  have hLH : 2 + 2 * L * H1 ≤ 2833000 * s ^ 2 / h := by
    rw [le_div_iff₀ hh]
    have a : L * (H1 * h) ≤ 1416 * s * (706 * s) := mul_le_mul hL hH1 (by positivity) (by linarith only [hs])
    have b : 2 * h ≤ 2 * s ^ 2 := by nlinarith only [hh1, hs]
    nlinarith only [a, b]
  have hbr : M ^ 2 + (2 + 2 * L * H1) ^ 2 ≤ 9 * 10 ^ 12 * Y := by
    have a : (2 + 2 * L * H1) ^ 2 ≤ (2833000 * s ^ 2 / h) ^ 2 := pow_le_pow_left₀ (by positivity) hLH 2
    have e1 : (2833000 * s ^ 2 / h) ^ 2 = 2833000 ^ 2 * Y := by rw [hY]; ring
    rw [e1] at a
    have hc : (144 + 2833000 ^ 2 : ℝ) ≤ 9 * 10 ^ 12 := by norm_num
    have b := mul_le_mul_of_nonneg_right hc hY0
    linarith only [a, hMY, b]
  have t6 : 2 * Z ^ 2 * K ^ 3 / 1 * (M ^ 2 + (2 + 2 * L * H1) ^ 2) ≤ 2 * 10 ^ 28 * (W * Y) := by
    rw [div_one]
    have hZ2 : Z ^ 2 ≤ (3 * 10 ^ 7) ^ 2 := pow_le_pow_left₀ hZ0 hZ 2
    have a : 2 * Z ^ 2 * K ^ 3 ≤ 2 * (3 * 10 ^ 7) ^ 2 * K ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith only [hZ2]) (by positivity)
    have b := mul_le_mul a hbr (by positivity) (by positivity)
    have c : K ^ 3 * Y ≤ W * Y := mul_le_mul_of_nonneg_right hK3W hY0
    have e : 2 * (3 * 10 ^ 7) ^ 2 * K ^ 3 * (9 * 10 ^ 12 * Y) = 162 * 10 ^ 26 * (K ^ 3 * Y) := by ring
    rw [e] at b
    have d1 := mul_le_mul_of_nonneg_left c (by norm_num : (0 : ℝ) ≤ 162 * 10 ^ 26)
    have d2 : (162 * 10 ^ 26 : ℝ) * (W * Y) ≤ 2 * 10 ^ 28 * (W * Y) := mul_le_mul_of_nonneg_right (by norm_num) hWY0
    linarith only [b, d1, d2]
  have e : 10 ^ 29 * (d * R ^ 2 + K ^ 2 * R ^ 2 + K ^ 3) * s ^ 4 / h ^ 2 = 10 ^ 29 * (W * Y) := by
    rw [hW, hY]; ring
  rw [e]
  have c29 : (2 * 10 ^ 15 + 120 + 10 ^ 15 + 2 * 10 ^ 12 + 5 * 10 ^ 15 + 2 * 10 ^ 28 : ℝ) * (W * Y) ≤
      10 ^ 29 * (W * Y) := mul_le_mul_of_nonneg_right (by norm_num) hWY0
  linarith only [t1, t2, t3, t4, t5, t6, c29]

/-- What the bill's bounds read of the solve at a logarithmic scale `s`. -/
structure SolveFacts (P : PSParams) (s : ℝ) : Prop where
  K1 : (1 : ℝ) ≤ P.K
  h0 : 0 < P.h
  hle : P.h ≤ 1
  R1 : 1 ≤ P.R
  d1 : (1 : ℝ) ≤ P.d
  Δ0sq : P.Δ0 ^ 2 = 55 * 10 ^ 12
  Δ00 : 0 ≤ P.Δ0
  Δ0hi : P.Δ0 ≤ 8 * 10 ^ 6
  Z0 : 0 ≤ P.Z
  Zhi : P.Z ≤ 3 * 10 ^ 7
  M0 : 0 ≤ P.HM + 1 / P.h
  Mhi : P.HM + 1 / P.h ≤ 12 / P.h
  H0 : 0 ≤ P.H1
  H1h : P.H1 * P.h ≤ 706 * s
  ellhi : (P.ell : ℝ) ≤ 1416 * s

/-- The solve's facts at a logarithmic scale `s`. -/
theorem solveFacts (P : PSParams) (hC : SolveConsts P) (hV : P.Valid) {s : ℝ} (hs1 : 1 ≤ s)
    (hlogK : log P.K ≤ 20 * s) (hlogR : log P.R ≤ 40 * s) (hlogh : -log P.h ≤ s) : SolveFacts P s := by
  obtain ⟨htab, hcσ, hCK, hCE, hCm, hβB, hγ⟩ := hC
  have hω := htab.ω_eq
  have hc := htab.c_eq
  have hcρ := htab.cρ_eq
  have hCa := htab.Ca_eq
  have hK8 : (8 : ℝ) ≤ P.K := by exact_mod_cast hV.K_ge
  have hK1 : (1 : ℝ) ≤ P.K := by linarith
  have hK0 : (0 : ℝ) < P.K := by linarith
  have hR1 := hV.R_ge
  have hh0 := hV.h_pos
  have hh1 := hV.h_le
  have hΔ0e : P.Δ0 = √(55 * 10 ^ 12) := by
    show √((6 * P.Ca ^ 2 + 16) / P.ω) = _
    rw [hCa, hω]
    norm_num
  have hΔ0sq : P.Δ0 ^ 2 = 55 * 10 ^ 12 := by rw [hΔ0e, Real.sq_sqrt (by norm_num)]
  have hΔ00 : 0 ≤ P.Δ0 := by rw [hΔ0e]; positivity
  have hΔ01 : 1 ≤ P.Δ0 := by rw [hΔ0e, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hΔ0hi : P.Δ0 ≤ 8 * 10 ^ 6 := by
    rw [hΔ0e, Real.sqrt_le_left (by norm_num)]; norm_num
  have hZe : P.Z = 1 / (P.K : ℝ) + 3 * P.Δ0 := rfl
  have hlam0 : 0 < 1 / (P.K : ℝ) := one_div_pos.2 hK0
  have hlam1 : 1 / (P.K : ℝ) ≤ 1 := by rw [div_le_one hK0]; exact hK1
  have hZ0 : 0 ≤ P.Z := by rw [hZe]; positivity
  have hZ1 : 1 ≤ P.Z := by rw [hZe]; linarith only [hlam0, hΔ01]
  have hZ2 : P.Z ≤ 3 * 10 ^ 7 := by rw [hZe]; linarith only [hlam1, hΔ0hi]
  have hMe : P.HM + 1 / P.h = 35 / 4 / P.h + 3 / 2 + 1 / P.h := by
    show 5 / 2 * (P.CE + P.Cm) / P.h + P.βB + 1 / P.h = _
    rw [hCE, hCm, hβB]
    norm_num
  have h1h : 1 ≤ 1 / P.h := by rw [le_div_iff₀ hh0]; linarith
  have hM1 : 1 ≤ P.HM + 1 / P.h := by
    rw [hMe]
    have : 0 < 35 / 4 / P.h := by positivity
    linarith only [this, h1h]
  have hM : P.HM + 1 / P.h ≤ 12 / P.h := by
    rw [hMe]
    have e : 12 / P.h = 35 / 4 / P.h + 1 / P.h + 9 / 4 * (1 / P.h) := by ring
    rw [e]
    linarith only [h1h]
  have hk32 : (P.K : ℝ) ^ (3 / 2 : ℝ) ≤ (P.K : ℝ) ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num : (3 / 2 : ℝ) ≤ 2)
    rwa [Real.rpow_two] at this
  have hk0 : 0 ≤ (P.K : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hK0.le _
  have hsρ : √P.cρ = 8 / 10 ^ 6 := by rw [hcρ, Real.sqrt_sq (by norm_num)]
  have hsσ : √P.cσ = 1 := by rw [hcσ, Real.sqrt_one]
  have hQ : 1 ≤ P.Qβ ∧ P.Qβ ≤ 10 ^ 9 * P.R * (P.K : ℝ) ^ 2 / P.h :=
    qβ_bounds hR1 hK1 hh0 hZ0 hZ2 hM1 hM hk0 hk32 hCK hsρ hsσ
  have ht : 1 ≤ P.t ∧ P.t ≤ 460 * s :=
    t_bounds hω hc hK1 hQ.1 hQ.2 hR1 hh0 hlogK hlogR hlogh hs1
  have hH := H1_bounds (B2 := P.B2) (H1 := P.H1) hCE hγ hβB rfl rfl hh0 hh1 ht.1 ht.2 hlogh hs1
  have hell := ell_bounds (H1 := P.H1) (ell := P.ell) rfl hH.1
  exact
    { K1 := hK1
      h0 := hh0
      hle := hh1
      R1 := hR1
      d1 := by
        have : (64 : ℝ) ≤ P.d := by exact_mod_cast hV.d_ge
        linarith
      Δ0sq := hΔ0sq
      Δ00 := hΔ00
      Δ0hi := hΔ0hi
      Z0 := hZ0
      Zhi := hZ2
      M0 := by linarith only [hM1]
      Mhi := hM
      H0 := by linarith only [hH.1]
      H1h := hH.2.1.trans hH.2.2.1
      ellhi := by linarith only [hH.2.2.2, hell.2, hs1] }

/-- The second moment of a step at a logarithmic scale `s`. -/
theorem solve_V_le (P : PSParams) (hC : SolveConsts P) {s : ℝ} (hs1 : 1 ≤ s) (F : SolveFacts P s) :
    P.V ≤ 10 ^ 29 * (P.d * P.R ^ 2 + (P.K : ℝ) ^ 2 * P.R ^ 2 + (P.K : ℝ) ^ 3) * s ^ 4 / P.h ^ 2 :=
  V_le_gen (Δ0 := P.Δ0) (Ca := P.Ca) (d := P.d) (R := P.R) (h := P.h) (K := P.K) (Z := P.Z) (H1 := P.H1)
    (CK := P.CK) (cρ := P.cρ) (cσ := P.cσ) (L := P.ell) (M := P.HM + 1 / P.h) F.Δ0sq F.Δ00 hC.table.Ca_eq F.d1
    F.R1 F.h0 F.hle F.K1 F.Z0 F.Zhi F.H0 F.H1h hC.CK_eq hC.table.cρ_eq hC.cσ_eq (Nat.cast_nonneg _) F.ellhi F.M0
    F.Mhi hs1

theorem solve_V_ge_one (P : PSParams) (hV : P.Valid) {s : ℝ} (F : SolveFacts P s) : 1 ≤ P.V := by
  have hVge : 120 * (P.d : ℝ) * P.R ^ 2 / P.h ^ 2 ≤ P.V :=
    V_ge (Δ0 := P.Δ0) (Ca := P.Ca) (d := P.d) (R := P.R) (h := P.h) (K := P.K) (Z := P.Z) (H1 := P.H1)
      (CK := P.CK) (cρ := P.cρ) (cσ := P.cσ) (L := P.ell) (M := P.HM + 1 / P.h) hV.cρ_pos hV.cσ_pos
      (by linarith only [F.K1])
  refine le_trans ?_ hVge
  have hh0 := F.h0
  rw [le_div_iff₀ (by positivity)]
  have a : P.h ^ 2 ≤ 1 := by nlinarith only [F.h0, F.hle]
  have b : 1 ≤ P.R ^ 2 := one_le_pow₀ F.R1
  have c : 1 ≤ (P.d : ℝ) * P.R ^ 2 := one_le_mul_of_one_le_of_one_le F.d1 b
  nlinarith only [a, c]

/-- The levels at a logarithmic scale: `j₁ ≤ 229 s`, `1 ≤ L_{j₁} ≤ 164 s`, `1/ε_{j₁} ≤ 2 (K/c)²`. -/
theorem solve_levels (P : PSParams) (hC : SolveConsts P) (hV : P.Valid) {s : ℝ} (hs1 : 1 ≤ s)
    (hlogK : log P.K ≤ 20 * s) (F : SolveFacts P s) :
    (P.j1 : ℝ) ≤ 229 * s ∧ 1 ≤ P.Lg P.j1 ∧ P.Lg P.j1 ≤ 164 * s ∧ 1 / P.ε P.j1 ≤ 2 * (P.K / P.c) ^ 2 := by
  have hc := hC.table.c_eq
  have hK1 := F.K1
  have hK0 : (0 : ℝ) < P.K := by linarith only [hK1]
  have hK8 : (8 : ℝ) ≤ P.K := by exact_mod_cast hV.K_ge
  have hu : (2 : ℝ) ^ 20 ≤ P.K / P.c := by
    rw [hc, le_div_iff₀ (by norm_num)]; norm_num; linarith only [hK8]
  obtain ⟨-, -, hj1⟩ := levels (K := (P.K : ℝ)) (c := P.c) hu (j1 := P.j1) (j0 := P.j0) rfl rfl
  have hLgle : P.Lg P.j1 ≤ 124 + 2 * log P.K := Lg_top F.Δ0sq hc hK1 hj1
  have hε0 : 0 < P.ε P.j1 := by show 0 < (2 : ℝ)⁻¹ ^ P.j1; positivity
  have hε1 : P.ε P.j1 ≤ 1 := by
    show (2 : ℝ)⁻¹ ^ P.j1 ≤ 1; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hA : (1 : ℝ) ≤ 4 * P.Δ0 ^ 2 := by rw [F.Δ0sq]; norm_num
  have hLg1 : 1 ≤ P.Lg P.j1 := SolveRegimeAux.one_le_Lg hA hε0 hε1
  have hKc1 : 1 ≤ P.K / P.c := le_trans (by norm_num) hu
  have hlogc : log (P.K / P.c) ≤ 20 * s + 37 := by
    rw [hc, div_div_eq_mul_div, div_one, Real.log_mul hK0.ne' (by norm_num)]
    have : log ((10 : ℝ) ^ 11) ≤ 37 := log_le_of_le_two_pow 37 (by norm_num) (by norm_num)
    linarith only [this, hlogK]
  have hlc0 : 0 ≤ log (P.K / P.c) := Real.log_nonneg hKc1
  have hb : Real.logb 2 (P.K / P.c) ≤ 2 * (20 * s + 37) := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have h2 := log_two_ge_half
    nlinarith only [hlogc, hlc0, hs1, h2]
  have hb0 : 0 ≤ Real.logb 2 (P.K / P.c) := Real.logb_nonneg (by norm_num) hKc1
  have hc1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * Real.logb 2 (P.K / P.c) by linarith only [hb0])
  have hj : (P.j1 : ℝ) < 2 * Real.logb 2 (P.K / P.c) + 1 := hc1
  refine ⟨by linarith only [hj, hb, hs1], hLg1, by linarith only [hLgle, hlogK, hs1], ?_⟩
  show 1 / (2 : ℝ)⁻¹ ^ P.j1 ≤ _
  rw [inv_pow, one_div, inv_inv]
  exact hj1

/-- The bound on the expected plays at a logarithmic scale: `≤ 10⁴⁶ s³ V K`. -/
theorem solve_plays_le (P : PSParams) (hC : SolveConsts P) (hV : P.Valid) {s : ℝ} (hs1 : 1 ≤ s)
    (hlogK : log P.K ≤ 20 * s) (F : SolveFacts P s) : P.playsBound ≤ 10 ^ 46 * s ^ 3 * P.V * P.K := by
  obtain ⟨hj1s, hLg1, hLg, -⟩ := solve_levels P hC hV hs1 hlogK F
  have hV1 := solve_V_ge_one P hV F
  have hK1 := F.K1
  have hj10 : (0 : ℝ) ≤ P.j1 := Nat.cast_nonneg _
  show 30 + 2688 * (P.j1 : ℝ) ^ 2 * P.Lg P.j1 * P.V * P.K / (P.c * P.ω ^ 2) ≤ 10 ^ 46 * s ^ 3 * P.V * P.K
  rw [hC.table.c_eq, hC.table.ω_eq]
  have hj2 : (P.j1 : ℝ) ^ 2 ≤ (229 * s) ^ 2 := pow_le_pow_left₀ hj10 hj1s 2
  have hVK : 1 ≤ P.V * P.K := one_le_mul_of_one_le_of_one_le hV1 hK1
  have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs1
  have a : (P.j1 : ℝ) ^ 2 * P.Lg P.j1 ≤ (229 * s) ^ 2 * (164 * s) :=
    mul_le_mul hj2 hLg (by linarith only [hLg1]) (by positivity)
  have e : 2688 * (P.j1 : ℝ) ^ 2 * P.Lg P.j1 * P.V * P.K / (1 / 10 ^ 11 * ((4 / 10 ^ 6) ^ 2) ^ 2) =
      2688 * 10 ^ 11 * (10 ^ 6 / 4) ^ 4 * ((P.j1 : ℝ) ^ 2 * P.Lg P.j1) * (P.V * P.K) := by
    field_simp
  rw [e]
  have b := mul_le_mul_of_nonneg_right a (by linarith only [hVK] : (0 : ℝ) ≤ P.V * P.K)
  have e2 : (229 * s) ^ 2 * (164 * s) * (P.V * P.K) = 229 ^ 2 * 164 * (s ^ 3 * (P.V * P.K)) := by ring
  rw [e2] at b
  have hX : 1 ≤ s ^ 3 * (P.V * P.K) := one_le_mul_of_one_le_of_one_le hs3 hVK
  have c : 2688 * 10 ^ 11 * (10 ^ 6 / 4) ^ 4 * (229 ^ 2 * 164) + 30 ≤ (10 : ℝ) ^ 46 := by norm_num
  have d := mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℝ) ≤ 2688 * 10 ^ 11 * (10 ^ 6 / 4) ^ 4)
  have e3 : 10 ^ 46 * s ^ 3 * P.V * P.K = 10 ^ 46 * (s ^ 3 * (P.V * P.K)) := by ring
  rw [e3]
  have f := mul_le_mul_of_nonneg_right c (by linarith only [hX] : (0 : ℝ) ≤ s ^ 3 * (P.V * P.K))
  linarith only [d, f, hX]

/-- The per-play rate at a logarithmic scale: `≤ 2·10¹¹ s h`. -/
theorem solve_rate_le (P : PSParams) (hC : SolveConsts P) {s : ℝ} (hs1 : 1 ≤ s) (F : SolveFacts P s) :
    P.rate ≤ 2 * 10 ^ 11 * s * P.h := by
  show P.h * (P.βB + P.γmax + 4 + 3 * P.ell * P.Zp) ≤ 2 * 10 ^ 11 * s * P.h
  rw [hC.βB_eq, hC.γmax_eq]
  have hZp : P.Zp ≤ 4 * 10 ^ 7 := by show P.Z + P.Δ0 ≤ _; linarith only [F.Zhi, F.Δ0hi]
  have hZp0 : 0 ≤ P.Zp := by show 0 ≤ P.Z + P.Δ0; linarith only [F.Z0, F.Δ00]
  have a : (P.ell : ℝ) * P.Zp ≤ 1416 * s * (4 * 10 ^ 7) := mul_le_mul F.ellhi hZp hZp0 (by linarith only [hs1])
  have b : 3 / 2 + 1 + 4 + 3 * (P.ell : ℝ) * P.Zp ≤ 2 * 10 ^ 11 * s := by linarith only [a, hs1]
  calc P.h * (3 / 2 + 1 + 4 + 3 * (P.ell : ℝ) * P.Zp) ≤ P.h * (2 * 10 ^ 11 * s) :=
        mul_le_mul_of_nonneg_left b F.h0.le
    _ = 2 * 10 ^ 11 * s * P.h := by ring

/-- The length of the top level's run at a logarithmic scale: `N_{j₁} ≤ 6·10⁴⁶ s V K² + 1`. -/
theorem solve_Nst_le (P : PSParams) (hC : SolveConsts P) (hV : P.Valid) {s : ℝ} (hs1 : 1 ≤ s)
    (hlogK : log P.K ≤ 20 * s) (F : SolveFacts P s) :
    (P.Nst P.j1 : ℝ) ≤ 6 * 10 ^ 46 * s * P.V * (P.K : ℝ) ^ 2 + 1 := by
  obtain ⟨-, hLg1, hLg, hinv⟩ := solve_levels P hC hV hs1 hlogK F
  have hV1 := solve_V_ge_one P hV F
  have hω := hC.table.ω_eq
  have hω0 : 0 < P.ω := hV.ω_pos
  have hε0 : 0 < P.ε P.j1 := by show 0 < (2 : ℝ)⁻¹ ^ P.j1; positivity
  have hLd : P.Lg P.j1 = log (4 * P.Δ0 ^ 2 / P.ε P.j1) + 1 := rfl
  have hlog : log (4 * P.Δ0 ^ 2 / P.ε P.j1) ≤ 164 * s := by linarith only [hLd, hLg]
  have hlog0 : 0 ≤ log (4 * P.Δ0 ^ 2 / P.ε P.j1) := by linarith only [hLd, hLg1]
  have hVpos : 0 < P.V := by linarith only [hV1]
  have hη : 0 < P.η P.j1 := by show 0 < P.ω * P.ε P.j1 / (4 * P.V); positivity
  have hNle := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ log (4 * P.Δ0 ^ 2 / P.ε P.j1) / (P.ω * P.η P.j1) by
    positivity)).le
  have hN : (P.Nst P.j1 : ℝ) = (⌈log (4 * P.Δ0 ^ 2 / P.ε P.j1) / (P.ω * P.η P.j1)⌉₊ : ℝ) := rfl
  rw [hN]
  suffices hS : log (4 * P.Δ0 ^ 2 / P.ε P.j1) / (P.ω * P.η P.j1) ≤ 6 * 10 ^ 46 * s * P.V * (P.K : ℝ) ^ 2 by
    linarith only [hNle, hS]
  have e : log (4 * P.Δ0 ^ 2 / P.ε P.j1) / (P.ω * P.η P.j1) =
      4 * P.V / P.ω ^ 2 * log (4 * P.Δ0 ^ 2 / P.ε P.j1) * (1 / P.ε P.j1) := by
    show log (4 * P.Δ0 ^ 2 / P.ε P.j1) / (P.ω * (P.ω * P.ε P.j1 / (4 * P.V))) = _
    field_simp
  rw [e, hω]
  rw [hC.table.c_eq] at hinv
  have h1 : 4 * P.V / ((4 / 10 ^ 6) ^ 2) ^ 2 * log (4 * P.Δ0 ^ 2 / P.ε P.j1) ≤
      4 * P.V / ((4 / 10 ^ 6) ^ 2) ^ 2 * (164 * s) := mul_le_mul_of_nonneg_left hlog (by positivity)
  have h2 := mul_le_mul h1 hinv (by positivity) (by positivity)
  have e2 : 4 * P.V / ((4 / 10 ^ 6) ^ 2) ^ 2 * (164 * s) * (2 * (P.K / (1 / 10 ^ 11)) ^ 2) =
      4 * 164 * 2 * (10 ^ 6 / 4) ^ 4 * 10 ^ 22 * (s * P.V * (P.K : ℝ) ^ 2) := by
    field_simp
  rw [e2] at h2
  have hX : 0 ≤ s * P.V * (P.K : ℝ) ^ 2 := by
    have := F.K1
    positivity
  have c : (4 * 164 * 2 * (10 ^ 6 / 4) ^ 4 * 10 ^ 22 : ℝ) ≤ 6 * 10 ^ 46 := by norm_num
  have d := mul_le_mul_of_nonneg_right c hX
  have e3 : 6 * 10 ^ 46 * s * P.V * (P.K : ℝ) ^ 2 = 6 * 10 ^ 46 * (s * P.V * (P.K : ℝ) ^ 2) := by ring
  rw [e3]
  linarith only [h2, d]

end BcoDim.PMain
