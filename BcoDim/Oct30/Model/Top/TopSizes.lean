/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Top.TopParams
public import BcoDim.Oct30.Interfaces.Stage.BatchUla

@[expose] public section

/-!
# The sizes of the top octave in `D` and `ℓ = log(2D/G)`

Upper bounds on the quantities of the top octave (the depth `D₁`, the padding `R₀`, the horizons `n₁`, `n₂`, the
constants `C₀`, `M`, the counts `K`, `N_tot`, the stage plays and the final length) by explicit constants times powers
of `D` and of `ℓ = log(2D/G)`, on `G < D^{-7/15}`.
-/

open Real

namespace BcoDim.Oct30.TopOct

open BcoDim.Oct30.Anchor BcoDim.Oct30.Count

variable {k : LGConst} {C : ℝ} {a : ℕ} {D : ℕ} {G : ℝ}

/-- `A_D = 2 C_F (8 kAh)³`. -/
noncomputable def topAD (k : LGConst) : ℝ := 2 * k.CF * (8 * kAh k) ^ 3

/-- `A_R = C_pad (3 C⁺ 8^a 167.5 + 3.2 A_D)/5 + 1`. -/
noncomputable def topAR (k : LGConst) (C : ℝ) (a : ℕ) : ℝ :=
  topCpad * (3 * max C 0 * 8 ^ a * 167.5 + 3.2 * topAD k) / 5 + 1

/-- `A_C = 25 + 25 (log⁺(250 √2 A_R) + a + 5)`. -/
noncomputable def topAC (k : LGConst) (C : ℝ) (a : ℕ) : ℝ :=
  25 + 25 * (max 0 (log (250 * √2 * topAR k C a)) + a + 5)

/-- `A_M = 11 + log⁺(40000 A_D)`. -/
noncomputable def topAM (k : LGConst) : ℝ := 11 + max 0 (log (40000 * topAD k))

lemma topSizes_kAh_pos (hk : k.Valid) : 0 < kAh k := by
  unfold kAh
  have hm : (6 : ℝ) ≤ k.m := by exact_mod_cast hk.R3
  have hl0 : 0 ≤ log (max 1 (4 * k.Chor)) := Real.log_nonneg (le_max_left _ _)
  exact mul_pos (by linarith) (by linarith)

lemma topSizes_AD_pos (hk : k.Valid) : 0 < topAD k := by
  unfold topAD
  have h1 := topSizes_kAh_pos hk
  have h2 : (1 : ℝ) ≤ k.CF := hk.pos.2.2
  exact mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos (by linarith) 3)

lemma topSizes_AD_nonneg (hk : k.Valid) : 0 ≤ topAD k := (topSizes_AD_pos hk).le

lemma topSizes_AR_one (hk : k.Valid) : 1 ≤ topAR k C a := by
  have hAD := topSizes_AD_nonneg hk
  have hc : (0 : ℝ) ≤ max C 0 := le_max_right C 0
  have h8 : (0 : ℝ) ≤ 8 ^ a := by positivity
  have hCp : (0 : ℝ) ≤ topCpad := by unfold topCpad; norm_num
  have h1 : 0 ≤ topCpad * (3 * max C 0 * 8 ^ a * 167.5 + 3.2 * topAD k) / 5 :=
    div_nonneg (mul_nonneg hCp (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc) h8)
      (by norm_num)) (mul_nonneg (by norm_num) hAD))) (by norm_num)
  unfold topAR
  linarith

lemma topSizes_H1_le_one (hD : 1 ≤ D) (hG : 0 < G) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) :
    topH1 D G ≤ 1 :=
  (topH1_bounds hD hG hGD).2.trans (by norm_num)

lemma topSizes_H2_le_one (hD : 1 ≤ D) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) :
    topH2 D G ≤ 1 := by
  obtain ⟨hc1, -⟩ := frameCE_bounds'
  have hk2 := (kappa_G_le hD hGD).2
  unfold topH2
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma topSizes_D_le_ratio (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) : (D : ℝ) ≤ 2 * D / G := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  rw [le_div_iff₀ hG]
  have := mul_le_mul_of_nonneg_left hG1 hD0.le
  linarith

lemma topSizes_inv_aux (hH : k.HorizonOK) (hD : 1 ≤ D) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    1 / (anchorHorizon k D h : ℝ) ≤ 256 * h ^ 2 / (k.Chor * (D : ℝ) ^ 3) := by
  have hC := chor_pos hH
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hCD : 0 < k.Chor * (D : ℝ) ^ 3 := mul_pos hC (pow_pos hD0 3)
  have hL : (1 : ℝ) / 2 ≤ log (2 * (D : ℝ) / h) := half_le_logRatio hD hh0 hh1
  have hL8 : ((1 : ℝ) / 2) ^ 8 ≤ log (2 * (D : ℝ) / h) ^ 8 := pow_le_pow_left₀ (by norm_num) hL 8
  have hY : k.Chor * (D : ℝ) ^ 3 / (256 * h ^ 2) ≤
      k.Chor * (D : ℝ) ^ 3 * log (2 * (D : ℝ) / h) ^ 8 / h ^ 2 := by
    have e : k.Chor * (D : ℝ) ^ 3 / (256 * h ^ 2) = k.Chor * (D : ℝ) ^ 3 * ((1 : ℝ) / 2) ^ 8 / h ^ 2 := by
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL8 hCD.le) (sq_nonneg h)
  have hYpos : 0 < k.Chor * (D : ℝ) ^ 3 / (256 * h ^ 2) :=
    div_pos hCD (mul_pos (by norm_num) (pow_pos hh0 2))
  calc 1 / (anchorHorizon k D h : ℝ) ≤ 1 / (k.Chor * (D : ℝ) ^ 3 / (256 * h ^ 2)) :=
        one_div_le_one_div_of_le hYpos (hY.trans (horizon_ge k D h))
    _ = 256 * h ^ 2 / (k.Chor * (D : ℝ) ^ 3) := one_div_div _ _

lemma topSizes_N_aux (hH : k.HorizonOK) (hD : 1 ≤ D) {h m : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hm : log (2 * (D : ℝ) / h) ≤ m) :
    (anchorHorizon k D h : ℝ) ≤ 2 * (k.Chor * (D : ℝ) ^ 3 * m ^ 8 / h ^ 2) := by
  have hb := horizon_le hH hD hh0 hh1
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hL0 : 0 ≤ log (2 * (D : ℝ) / h) := Real.log_nonneg (by linarith [two_le_ratio hD hh0 hh1])
  have hpow : log (2 * (D : ℝ) / h) ^ 8 ≤ m ^ 8 := pow_le_pow_left₀ hL0 hm 8
  have hC := chor_pos hH
  have hCD : 0 ≤ k.Chor * (D : ℝ) ^ 3 := mul_nonneg hC.le (pow_nonneg (by linarith) 3)
  have key : k.Chor * (D : ℝ) ^ 3 * log (2 * (D : ℝ) / h) ^ 8 / h ^ 2 ≤
      k.Chor * (D : ℝ) ^ 3 * m ^ 8 / h ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCD) (sq_nonneg h)
  linarith

section Sizes

variable (hk : k.Valid) (hH : k.HorizonOK) (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1)
  (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) (hl : 1 ≤ log (2 * D / G))

include hk hH hD hG hG1 hGD in
lemma topD1_le_ell : topD1 k D G ≤ topAD k * D * log (2 * D / G) ^ 3 := by
  have hh0 : 0 < topH1 D G := topH1_pos hD hG
  have hh1 : topH1 D G ≤ 1 := topSizes_H1_le_one hD hG hGD
  have hb := (D1_bounds hk hH hD hh0 hh1).2
  have hL := logH1_le hD hG hG1 hGD
  have hL0 : 0 ≤ log (2 * D / topH1 D G) := topL1_nonneg hD hG hGD
  have hA := kAh_nonneg k
  have hCF : 0 ≤ k.CF := le_trans zero_le_one hk.pos.2.2
  have hD0 : (0 : ℝ) ≤ 2 * k.CF * D := mul_nonneg (mul_nonneg (by norm_num) hCF) (Nat.cast_nonneg D)
  have hkL : kAh k * log (2 * D / topH1 D G) ≤ 8 * kAh k * log (2 * D / G) := by
    calc kAh k * log (2 * D / topH1 D G) ≤ kAh k * (8 * log (2 * D / G)) :=
          mul_le_mul_of_nonneg_left hL hA
      _ = 8 * kAh k * log (2 * D / G) := by ring
  have h1 : (kAh k * log (2 * D / topH1 D G)) ^ 3 ≤ (8 * kAh k * log (2 * D / G)) ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg hA hL0) hkL 3
  calc topD1 k D G ≤ 2 * k.CF * D * (kAh k * log (2 * D / topH1 D G)) ^ 3 := hb
    _ ≤ 2 * k.CF * D * (8 * kAh k * log (2 * D / G)) ^ 3 := mul_le_mul_of_nonneg_left h1 hD0
    _ = topAD k * D * log (2 * D / G) ^ 3 := by unfold topAD; ring

include hk hH hD hG hG1 hGD hl in
lemma topR0_le_ell : topR0 k C a D G ≤ topAR k C a * (D : ℝ) ^ (4 / 5 : ℝ) * log (2 * D / G) ^ (a + 3) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hAR : topAR k C a = topCpad * (3 * max C 0 * 8 ^ a * 167.5 + 3.2 * topAD k) / 5 + 1 := rfl
  have hL0 : 0 ≤ topL1 D G := topL1_nonneg hD hG hGD
  have hLle : topL1 D G ≤ 8 * log (2 * D / G) := logH1_le hD hG hG1 hGD
  have hDD := topD1_le_ell hk hH hD hG hG1 hGD
  have hAD := topSizes_AD_nonneg hk
  have hc : (0 : ℝ) ≤ max C 0 := le_max_right C 0
  have hCp : (0 : ℝ) ≤ topCpad := by unfold topCpad; norm_num
  have hℓ1 : (1 : ℝ) ≤ log (2 * D / G) := hl
  have hℓ0 : (0 : ℝ) ≤ log (2 * D / G) := by linarith
  have hs1 : (1 : ℝ) ≤ (D : ℝ) ^ (3 / 10 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
  have hQpos : 0 < √(D : ℝ) := Real.sqrt_pos.2 hD0
  have hQQ : √(D : ℝ) * √(D : ℝ) = D := Real.mul_self_sqrt hD0.le
  have hsQ : (D : ℝ) ^ (3 / 10 : ℝ) * √(D : ℝ) = (D : ℝ) ^ (4 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hD0]; norm_num
  have hP0 : 0 < (D : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hu1 : (1 : ℝ) ≤ log (2 * D / G) ^ (a + 3) := one_le_pow₀ hℓ1
  have hu0 : (0 : ℝ) ≤ log (2 * D / G) ^ (a + 3) := by linarith
  have hLa : topL1 D G ^ a ≤ 8 ^ a * log (2 * D / G) ^ (a + 3) := by
    calc topL1 D G ^ a ≤ (8 * log (2 * D / G)) ^ a := pow_le_pow_left₀ hL0 hLle a
      _ = 8 ^ a * log (2 * D / G) ^ a := mul_pow _ _ _
      _ ≤ 8 ^ a * log (2 * D / G) ^ (a + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hℓ1 (by omega)) (by positivity)
  have hDℓ : topD1 k D G ≤ topAD k * D * log (2 * D / G) ^ (a + 3) := by
    have h3 : log (2 * D / G) ^ 3 ≤ log (2 * D / G) ^ (a + 3) := pow_le_pow_right₀ hℓ1 (by omega)
    calc topD1 k D G ≤ topAD k * D * log (2 * D / G) ^ 3 := hDD
      _ ≤ topAD k * D * log (2 * D / G) ^ (a + 3) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hAD (Nat.cast_nonneg D))
  unfold topR0
  rw [hAR]
  set s : ℝ := (D : ℝ) ^ (3 / 10 : ℝ) with hs_def
  set Q : ℝ := √(D : ℝ) with hQ_def
  set P : ℝ := (D : ℝ) ^ (4 / 5 : ℝ) with hP_def
  set u : ℝ := log (2 * (D : ℝ) / G) ^ (a + 3) with hu_def
  set c : ℝ := max C 0 with hc_def
  set AD : ℝ := topAD k with hAD_def
  set L : ℝ := topL1 D G with hL_def
  set D1 : ℝ := topD1 k D G with hD1_def
  have hE1 : c * L ^ a * (7.5 + 160 * s) * (D : ℝ) ≤ c * (8 ^ a * u) * (167.5 * s) * (D : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ hD0.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hLa hc) (by linarith) (by linarith)
      (mul_nonneg hc (mul_nonneg (by positivity) hu0))
  have hinner : 3 * (c * L ^ a * (7.5 + 160 * s) * (D : ℝ)) + 3.2 * D1 ≤
      (3 * (167.5 * c * 8 ^ a) + 3.2 * AD) * s * (D : ℝ) * u := by
    have hpos : 0 ≤ AD * (D : ℝ) * u := mul_nonneg (mul_nonneg hAD (Nat.cast_nonneg _)) hu0
    have hE2 : 3.2 * D1 ≤ 3.2 * (AD * (D : ℝ) * u * s) :=
      mul_le_mul_of_nonneg_left (hDℓ.trans (le_mul_of_one_le_right hpos hs1)) (by norm_num)
    have hE1' : 3 * (c * L ^ a * (7.5 + 160 * s) * (D : ℝ)) ≤
        3 * (c * (8 ^ a * u) * (167.5 * s) * (D : ℝ)) :=
      mul_le_mul_of_nonneg_left hE1 (by norm_num)
    calc 3 * (c * L ^ a * (7.5 + 160 * s) * (D : ℝ)) + 3.2 * D1
        ≤ 3 * (c * (8 ^ a * u) * (167.5 * s) * (D : ℝ)) + 3.2 * (AD * (D : ℝ) * u * s) :=
          add_le_add hE1' hE2
      _ = (3 * (167.5 * c * 8 ^ a) + 3.2 * AD) * s * (D : ℝ) * u := by ring
  have hX : topCpad * (3 * (c * L ^ a * (7.5 + 160 * s) * (D : ℝ)) + 3.2 * D1) ≤
      topCpad * ((3 * (167.5 * c * 8 ^ a) + 3.2 * AD) * s * (D : ℝ) * u) :=
    mul_le_mul_of_nonneg_left hinner hCp
  have hfrac : topCpad * (3 * (c * L ^ a * (7.5 + 160 * s) * (D : ℝ)) + 3.2 * D1) / (5 * Q) ≤
      (topCpad * (3 * c * 8 ^ a * 167.5 + 3.2 * AD) / 5) * P * u := by
    rw [div_le_iff₀ (mul_pos (by norm_num) hQpos)]
    have e : topCpad * ((3 * (167.5 * c * 8 ^ a) + 3.2 * AD) * s * (D : ℝ) * u) =
        (topCpad * (3 * c * 8 ^ a * 167.5 + 3.2 * AD) / 5) * P * u * (5 * Q) := by
      linear_combination (-(topCpad * (3 * c * 8 ^ a * 167.5 + 3.2 * AD)) * s * u) * hQQ +
        (topCpad * (3 * c * 8 ^ a * 167.5 + 3.2 * AD) * u * Q) * hsQ
    linarith [hX, e]
  have hPu : P ≤ P * u := le_mul_of_one_le_right hP0.le hu1
  have hsplit : (topCpad * (3 * c * 8 ^ a * 167.5 + 3.2 * AD) / 5 + 1) * P * u =
      (topCpad * (3 * c * 8 ^ a * 167.5 + 3.2 * AD) / 5) * P * u + P * u := by ring
  linarith [hfrac, hPu, hsplit]

include hk hH hD hG hG1 hGD in
lemma topRatio_le_ell : topD1 k D G / topR0 k C a D G ≤ topAD k * (D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3 := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hR := rpow_le_topR0 (C := C) (a := a) hk hD hG hGD
  have hP0 : 0 < (D : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hDℓ := topD1_le_ell hk hH hD hG hG1 hGD
  have hℓ0 : 0 ≤ log (2 * (D : ℝ) / G) := Real.log_nonneg (by linarith [two_le_ratio hD hG hG1])
  have hAD := topSizes_AD_nonneg hk
  have hdr : (D : ℝ) / (D : ℝ) ^ (4 / 5 : ℝ) = (D : ℝ) ^ (1 / 5 : ℝ) := by
    have h : (D : ℝ) ^ (1 / 5 : ℝ) * (D : ℝ) ^ (4 / 5 : ℝ) = D := by
      rw [← Real.rpow_add hD0]; norm_num
    rw [div_eq_iff hP0.ne']
    exact h.symm
  calc topD1 k D G / topR0 k C a D G
      ≤ topAD k * (D : ℝ) * log (2 * D / G) ^ 3 / topR0 k C a D G :=
        div_le_div_of_nonneg_right hDℓ (le_trans hP0.le hR)
    _ ≤ topAD k * (D : ℝ) * log (2 * D / G) ^ 3 / (D : ℝ) ^ (4 / 5 : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hAD hD0.le) (pow_nonneg hℓ0 3)) hP0 hR
    _ = topAD k * (D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3 := by
        rw [← hdr]; ring

include hH hD hG hG1 hGD in
lemma topN1_le :
    (anchorHorizon k D (topH1 D G) : ℝ) ≤
      2 * (k.Chor * (D : ℝ) ^ 3 * (8 * log (2 * D / G)) ^ 8 / topH1 D G ^ 2) :=
  topSizes_N_aux hH hD (topH1_pos hD hG) (topSizes_H1_le_one hD hG hGD) (logH1_le hD hG hG1 hGD)

include hH hD hG hGD in
lemma inv_topN1_le : 1 / (anchorHorizon k D (topH1 D G) : ℝ) ≤ 256 * topH1 D G ^ 2 / (k.Chor * (D : ℝ) ^ 3) :=
  topSizes_inv_aux hH hD (topH1_pos hD hG) (topSizes_H1_le_one hD hG hGD)

include hH hD hG hG1 hGD in
lemma topN2_le :
    (anchorHorizon k D (topH2 D G) : ℝ) ≤
      2 * (k.Chor * (D : ℝ) ^ 3 * (4 * log (2 * D / G)) ^ 8 / topH2 D G ^ 2) :=
  topSizes_N_aux hH hD (topH2_pos hD hG) (topSizes_H2_le_one hD hGD) (logH2_le hD hG hG1)

include hH hD hG hGD in
lemma inv_topN2_le : 1 / (anchorHorizon k D (topH2 D G) : ℝ) ≤ 256 * topH2 D G ^ 2 / (k.Chor * (D : ℝ) ^ 3) :=
  topSizes_inv_aux hH hD (topH2_pos hD hG) (topSizes_H2_le_one hD hGD)

include hk hH hD hG hG1 hGD hl in
lemma topC0_le_ell : topC0 √2 (topR0 k C a D G) G D ≤ topAC k C a * log (2 * D / G) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hℓ1 : (1 : ℝ) ≤ log (2 * D / G) := hl
  have hℓpos : (0 : ℝ) < log (2 * D / G) := by linarith
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hR0 : 0 < topR0 k C a D G := topR0_pos hk hD hG hGD
  have hRle := topR0_le_ell (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hAR0 : 0 < topAR k C a := by linarith [topSizes_AR_one (C := C) (a := a) hk]
  have hsq2 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs : 0 < (D : ℝ) ^ (3 / 10 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hQ : 0 < √(D : ℝ) := Real.sqrt_pos.2 hD0
  have hsQ : (D : ℝ) ^ (3 / 10 : ℝ) * √(D : ℝ) = (D : ℝ) ^ (4 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hD0]; norm_num
  have hc0 : 0 < 250 * √2 * topAR k C a := mul_pos (mul_pos (by norm_num) hsq2) hAR0
  have hZW : 250 * √2 * topR0 k C a D G / (G * √(D : ℝ)) ≤
      250 * √2 * topAR k C a * log (2 * D / G) ^ (a + 3) * (D : ℝ) ^ (3 / 10 : ℝ) / G := by
    calc 250 * √2 * topR0 k C a D G / (G * √(D : ℝ))
        ≤ 250 * √2 * (topAR k C a * (D : ℝ) ^ (4 / 5 : ℝ) * log (2 * D / G) ^ (a + 3)) /
            (G * √(D : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRle (by positivity))
            (mul_pos hG hQ).le
      _ = 250 * √2 * topAR k C a * log (2 * D / G) ^ (a + 3) * (D : ℝ) ^ (3 / 10 : ℝ) / G := by
          rw [← hsQ, div_eq_div_iff (mul_pos hG hQ).ne' hG.ne']; ring
  have hZpos : 0 < 250 * √2 * topR0 k C a D G / (G * √(D : ℝ)) :=
    div_pos (mul_pos (mul_pos (by norm_num) hsq2) hR0) (mul_pos hG hQ)
  have hlogZ := Real.log_le_log hZpos hZW
  have hlogW : log (250 * √2 * topAR k C a * log (2 * D / G) ^ (a + 3) * (D : ℝ) ^ (3 / 10 : ℝ) / G) =
      log (250 * √2 * topAR k C a) + ((a : ℝ) + 3) * log (log (2 * D / G)) + 3 / 10 * log (D : ℝ) - log G := by
    rw [Real.log_div (mul_pos (mul_pos hc0 (pow_pos hℓpos (a + 3))) hs).ne' hG.ne',
      Real.log_mul (mul_pos hc0 (pow_pos hℓpos (a + 3))).ne' hs.ne',
      Real.log_mul hc0.ne' (pow_pos hℓpos (a + 3)).ne', Real.log_pow, Real.log_rpow hD0]
    push_cast
    ring
  have hlogc : log (250 * √2 * topAR k C a) ≤ max 0 (log (250 * √2 * topAR k C a)) :=
    le_max_right _ _
  have hlogℓ : log (log (2 * D / G)) ≤ log (2 * D / G) :=
    (Real.log_le_sub_one_of_pos hℓpos).trans (by linarith)
  have hlogD : log (D : ℝ) ≤ log (2 * D / G) := Real.log_le_log hD0 (topSizes_D_le_ratio hD hG hG1)
  have hlogG : -log G ≤ log (2 * D / G) := by
    have h := Real.log_le_log (one_div_pos.2 hG)
      (show 1 / G ≤ 2 * (D : ℝ) / G from div_le_div_of_nonneg_right (by linarith) hG.le)
    rw [one_div, Real.log_inv] at h
    exact h
  have hA : ((a : ℝ) + 3) * log (log (2 * D / G)) ≤ ((a : ℝ) + 3) * log (2 * D / G) :=
    mul_le_mul_of_nonneg_left hlogℓ (by linarith)
  have hLc : 0 ≤ max 0 (log (250 * √2 * topAR k C a)) := le_max_left _ _
  have hLcℓ : max 0 (log (250 * √2 * topAR k C a)) * 1 ≤
      max 0 (log (250 * √2 * topAR k C a)) * log (2 * D / G) :=
    mul_le_mul_of_nonneg_left hℓ1 hLc
  have hlogZ' : log (250 * √2 * topR0 k C a D G / (G * √(D : ℝ))) ≤
      (max 0 (log (250 * √2 * topAR k C a)) + a + 6) * log (2 * D / G) := by
    linarith
  unfold topC0 topAC
  apply max_le
  · have hF : (0 : ℝ) ≤ 25 + 25 * (max 0 (log (250 * √2 * topAR k C a)) + a + 5) := by linarith
    linarith [le_mul_of_one_le_right hF hℓ1]
  · linarith

include hk hH hD hG hG1 hGD hl in
lemma topM_le_ell : (topM (topD1 k D G / topR0 k C a D G) : ℝ) ≤ topAM k * log (2 * D / G) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hℓ1 : (1 : ℝ) ≤ log (2 * D / G) := hl
  have hℓpos : (0 : ℝ) < log (2 * D / G) := by linarith
  have hAD : 0 < topAD k := topSizes_AD_pos hk
  have hr0 : 0 < topD1 k D G / topR0 k C a D G :=
    div_pos (topD1_pos hk hD G) (topR0_pos hk hD hG hGD)
  have hr := topRatio_le_ell (C := C) (a := a) hk hH hD hG hG1 hGD
  have hs : 0 < (D : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hlogD : log (D : ℝ) ≤ log (2 * D / G) := Real.log_le_log hD0 (topSizes_D_le_ratio hD hG hG1)
  have hloglog : log (log (2 * D / G)) ≤ log (2 * D / G) :=
    (Real.log_le_sub_one_of_pos hℓpos).trans (by linarith)
  have hpos : 0 < 40000 * (topD1 k D G / topR0 k C a D G) := mul_pos (by norm_num) hr0
  have hle : 40000 * (topD1 k D G / topR0 k C a D G) ≤
      40000 * topAD k * (D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3 := by
    calc 40000 * (topD1 k D G / topR0 k C a D G)
        ≤ 40000 * (topAD k * (D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3) :=
          mul_le_mul_of_nonneg_left hr (by norm_num)
      _ = 40000 * topAD k * (D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3 := by ring
  have hsplit : log (40000 * topAD k * (D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3) =
      log (40000 * topAD k) + 1 / 5 * log (D : ℝ) + 3 * log (log (2 * D / G)) := by
    rw [Real.log_mul (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 40000) hAD) hs).ne' (pow_pos hℓpos 3).ne',
      Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 40000) hAD).ne' hs.ne', Real.log_rpow hD0,
      Real.log_pow]
    norm_num
  have hy : log (40000 * (topD1 k D G / topR0 k C a D G)) ≤
      log (40000 * topAD k) + 16 / 5 * log (2 * D / G) := by
    have h1 := Real.log_le_log hpos hle
    rw [hsplit] at h1
    linarith
  have hM0 : 0 ≤ max 0 (log (40000 * topAD k)) := le_max_left _ _
  have hy2 : log (40000 * (topD1 k D G / topR0 k C a D G)) ≤
      max 0 (log (40000 * topAD k)) + 16 / 5 * log (2 * D / G) := by
    linarith [le_max_right 0 (log (40000 * topAD k))]
  have hmax : max 0 (log (40000 * (topD1 k D G / topR0 k C a D G))) ≤
      max 0 (log (40000 * topAD k)) + 16 / 5 * log (2 * D / G) :=
    max_le (by linarith) hy2
  have hceil : ((⌈log (40000 * (topD1 k D G / topR0 k C a D G))⌉₊ : ℕ) : ℝ) ≤
      max 0 (log (40000 * (topD1 k D G / topR0 k C a D G))) + 1 := by
    have h1 : ((⌈log (40000 * (topD1 k D G / topR0 k C a D G))⌉₊ : ℕ) : ℝ) ≤
        ((⌈max 0 (log (40000 * (topD1 k D G / topR0 k C a D G)))⌉₊ : ℕ) : ℝ) :=
      Nat.cast_le.2 (Nat.ceil_mono (le_max_right _ _))
    have h2 : ((⌈max 0 (log (40000 * (topD1 k D G / topR0 k C a D G)))⌉₊ : ℕ) : ℝ) <
        max 0 (log (40000 * (topD1 k D G / topR0 k C a D G))) + 1 :=
      Nat.ceil_lt_add_one (le_max_left _ _)
    linarith
  have h3 : max 0 (log (40000 * topAD k)) ≤ max 0 (log (40000 * topAD k)) * log (2 * D / G) :=
    le_mul_of_one_le_right hM0 hℓ1
  unfold topM topAM
  rw [Nat.cast_max]
  apply max_le
  · have h11 := le_mul_of_one_le_right
      (show (0 : ℝ) ≤ 11 + max 0 (log (40000 * topAD k)) by linarith) hℓ1
    push_cast
    linarith
  · linarith

end Sizes

section Counts

lemma topP_kappa : (topP k C a D G).κ = topKappa D := by
  show 1 / (1 / topKappa D) = topKappa D
  exact one_div_one_div _

lemma topP_K_le (hk : k.Valid) (hD : 1 ≤ D) (hG : 0 < G) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) :
    ((topP k C a D G).K : ℝ) ≤ 8 * √2 * (topD1 k D G / topR0 k C a D G) + 1 := by
  have hD1 : 0 < topD1 k D G := topD1_pos hk hD G
  have hR : 0 < topR0 k C a D G := topR0_pos hk hD hG hGD
  have hx : 0 ≤ 8 * √2 * topD1 k D G / topR0 k C a D G :=
    div_nonneg (mul_nonneg (by positivity) hD1.le) hR.le
  have h1 : ((⌈8 * √2 * topD1 k D G / topR0 k C a D G⌉₊ : ℕ) : ℝ) <
      8 * √2 * topD1 k D G / topR0 k C a D G + 1 :=
    Nat.ceil_lt_add_one hx
  have h2 : 8 * √2 * topD1 k D G / topR0 k C a D G = 8 * √2 * (topD1 k D G / topR0 k C a D G) := by
    rw [mul_div_assoc]
  show ((⌈8 * √2 * topD1 k D G / topR0 k C a D G⌉₊ : ℕ) : ℝ) ≤ _
  linarith

lemma topP_Ntot_le (hk : k.Valid) (hD : 1 ≤ D) (hG : 0 < G) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) :
    ((topP k C a D G).Ntot : ℝ) ≤
      8 * √2 * (topD1 k D G / topR0 k C a D G) + 2 + 391000 * (topD1 k D G / topR0 k C a D G) ^ 2 := by
  have hK := topP_K_le (C := C) (a := a) hk hD hG hGD
  have hc : ((⌈391000 * (topD1 k D G / topR0 k C a D G) ^ 2⌉₊ : ℕ) : ℝ) <
      391000 * (topD1 k D G / topR0 k C a D G) ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hN : (topP k C a D G).Ntot =
      (topP k C a D G).K + ⌈391000 * (topD1 k D G / topR0 k C a D G) ^ 2⌉₊ := rfl
  rw [hN, Nat.cast_add]
  linarith

lemma topP_T_eq :
    (topP k C a D G).T =
      topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D / G ^ 2 := by
  show topR0 k C a D G ^ 2 / G / (G / (topC0 √2 (topR0 k C a D G) G D * (1 / (1 / topKappa D)) ^ 2 * (D : ℝ))) = _
  rw [one_div_one_div, div_div_div_eq]
  ring

lemma topP_plays_le :
    (stagePlaysN (topP k C a D G) : ℝ) ≤
      16 * topM (topD1 k D G / topR0 k C a D G) *
        (topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D / G ^ 2 +
          (D : ℝ) ^ (3 / 4 : ℝ) + 2) := by
  have hC0 : 0 ≤ topC0 √2 (topR0 k C a D G) G D := le_trans (by norm_num) (topC0_ge _ _ _ _)
  have hT : (topP k C a D G).T =
      topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D / G ^ 2 := topP_T_eq
  have hTnn : 0 ≤ topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D / G ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hC0) (sq_nonneg _))
      (Nat.cast_nonneg _)) (sq_nonneg _)
  have hc1 : ((⌈(topP k C a D G).T⌉₊ : ℕ) : ℝ) < (topP k C a D G).T + 1 :=
    Nat.ceil_lt_add_one (by rw [hT]; exact hTnn)
  have hc2 : (((topP k C a D G).B0 : ℕ) : ℝ) < (D : ℝ) ^ (3 / 4 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hs : (stagePlaysN (topP k C a D G) : ℝ) =
      4 * (4 * ((topP k C a D G).M : ℝ) * ((⌈(topP k C a D G).T⌉₊ : ℝ) + ((topP k C a D G).B0 : ℝ))) := by
    unfold stagePlaysN stagePlays
    push_cast
    ring
  have hsum : ((⌈(topP k C a D G).T⌉₊ : ℕ) : ℝ) + (((topP k C a D G).B0 : ℕ) : ℝ) ≤
      topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D / G ^ 2 +
        (D : ℝ) ^ (3 / 4 : ℝ) + 2 := by
    linarith [hc1, hc2, hT]
  have hfin := mul_le_mul_of_nonneg_left hsum
    (by positivity : (0 : ℝ) ≤ 16 * ((topP k C a D G).M : ℝ))
  rw [hs]
  calc 4 * (4 * ((topP k C a D G).M : ℝ) * ((⌈(topP k C a D G).T⌉₊ : ℝ) + ((topP k C a D G).B0 : ℝ)))
      = 16 * ((topP k C a D G).M : ℝ) * ((⌈(topP k C a D G).T⌉₊ : ℝ) + ((topP k C a D G).B0 : ℝ)) := by
        ring
    _ ≤ 16 * ((topP k C a D G).M : ℝ) * (topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D *
          topKappa D ^ 2 * D / G ^ 2 + (D : ℝ) ^ (3 / 4 : ℝ) + 2) := hfin
    _ = 16 * topM (topD1 k D G / topR0 k C a D G) *
          (topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D / G ^ 2 +
            (D : ℝ) ^ (3 / 4 : ℝ) + 2) := rfl

lemma topP_fin_le :
    ((⌈100 * (topP k C a D G).C0 * (topP k C a D G).κ ^ 2 * (topP k C a D G).R ^ 2 * (topP k C a D G).n /
        (topP k C a D G).G ^ 2⌉₊ : ℕ) : ℝ) ≤
      100 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * topR0 k C a D G ^ 2 * D / G ^ 2 + 1 := by
  have hC0 : 0 ≤ topC0 √2 (topR0 k C a D G) G D := le_trans (by norm_num) (topC0_ge _ _ _ _)
  rw [topP_kappa]
  have hx : 0 ≤ 100 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * topR0 k C a D G ^ 2 * D / G ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) (sq_nonneg _))
      (sq_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)
  have h1 := Nat.ceil_lt_add_one hx
  show ((⌈100 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * topR0 k C a D G ^ 2 * D / G ^ 2⌉₊ : ℕ) : ℝ) ≤ _
  linarith

end Counts

end BcoDim.Oct30.TopOct
