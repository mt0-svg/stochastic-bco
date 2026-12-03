/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Top.TopSizes
public import BcoDim.Oct30.Model.Top.TopBill
public import BcoDim.Oct30.Model.Top.AsympBasic

@[expose] public section

/-!
# The bill of the top run, second part: the octave

Bounds on the length `topMb` and the bill `topBO` of the octave of the top run (Model/Top/TopBill.lean) by a
constant times powers of `D` and of `ℓ = log(2D/G)`, on `2 ≤ D`, `0 < G ≤ 1`, `G < D^{-7/15}`. The bill is
`D^{44/15}` up to polylogarithms because `K R₀² ≤ 8√2 D₁ R₀ + R₀²` with `D₁ ≲ D ℓ³`, `R₀ ≲ D^{4/5} ℓ^{a+3}` and
`κ² D = D^{17/15}`; the term `(D₁/R₀)²` of the bill is paid by the failure `K p_st ≤ (R₀/D₁)²/32` beside it.
-/

open Real

namespace BcoDim.Oct30.TopOct

open BcoDim.Oct30.Anchor BcoDim.Oct30.Count

variable {k : LGConst} {C : ℝ} {a : ℕ} {Co Cb : ℝ} {c : ℕ}

lemma topBillB_logO_le {D : ℕ} (hD : 2 ≤ D) {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) :
    topLogO D G ≤ 7 * log (2 * D / G) := by
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hGne : G ≠ 0 := hG.ne'
  have hDne : (D : ℝ) ≠ 0 := hD0.ne'
  have hX : (0 : ℝ) < 2 * D / G := div_pos (by linarith) hG
  have he : 2 * (D : ℝ) / (topDelta D G * G) = (2 * D / G) ^ 7 * (G ^ 5 / 64) := by
    unfold topDelta
    field_simp
    ring
  have hG5 : G ^ 5 / 64 ≤ 1 := by
    have : G ^ 5 ≤ 1 := pow_le_one₀ hG.le hG1
    linarith
  have hle : 2 * (D : ℝ) / (topDelta D G * G) ≤ (2 * D / G) ^ 7 := by
    rw [he]
    exact mul_le_of_le_one_right (pow_nonneg hX.le 7) hG5
  have hpos : (0 : ℝ) < 2 * D / (topDelta D G * G) := by
    unfold topDelta
    exact div_pos (by linarith) (mul_pos (div_pos hG (pow_pos hD0 6)) hG)
  unfold topLogO
  calc log (2 * (D : ℝ) / (topDelta D G * G)) ≤ log ((2 * D / G) ^ 7) :=
        Real.log_le_log hpos hle
    _ = 7 * log (2 * D / G) := by rw [Real.log_pow]; norm_num

lemma topBillB_logO_ge {D : ℕ} (hD : 2 ≤ D) {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) :
    log (2 * D / G) ≤ topLogO D G := by
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hD6 : (1 : ℝ) ≤ (D : ℝ) ^ 6 := one_le_pow₀ (by linarith)
  have hδ : topDelta D G ≤ 1 := by
    unfold topDelta
    rw [div_le_one (pow_pos hD0 6)]
    linarith
  have hδG : topDelta D G * G ≤ G := mul_le_of_le_one_left hG.le hδ
  have hpos : 0 < topDelta D G * G := mul_pos (div_pos hG (pow_pos hD0 6)) hG
  unfold topLogO
  exact Real.log_le_log (div_pos (by linarith) hG)
    (div_le_div_of_nonneg_left (by linarith) hpos hδG)

lemma topBillB_logO_nonneg {D : ℕ} (hD : 2 ≤ D) {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) :
    0 ≤ topLogO D G := by
  have h1 := one_le_ell hD hG hG1
  have h2 := topBillB_logO_ge hD hG hG1
  linarith

lemma topBillB_Ob_mul {D : ℕ} {G : ℝ} (hG : 0 < G) :
    G ^ 2 * topOb Cb c D G = max Cb 0 * (D : ℝ) ^ 5 * topLogO D G ^ c := by
  have hGne : G ≠ 0 := hG.ne'
  unfold topOb
  field_simp

lemma topBillB_Ob_le {D : ℕ} {G : ℝ} (hD : 2 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) :
    G ^ 2 * topOb Cb c D G ≤ max Cb 0 * (D : ℝ) ^ 5 * (7 * log (2 * D / G)) ^ c := by
  rw [topBillB_Ob_mul hG]
  have h0 := topBillB_logO_nonneg hD hG hG1
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (topBillB_logO_le hD hG hG1) c)
    (mul_nonneg (le_max_right _ _) (pow_nonneg (Nat.cast_nonneg D) 5))

lemma topBillB_kappa_sq {D : ℕ} (hD : 1 ≤ D) :
    topKappa D ^ 2 * (D : ℝ) = (D : ℝ) ^ (17 / 15 : ℝ) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have h1 : ((D : ℝ) ^ (1 / 15 : ℝ)) ^ 2 = (D : ℝ) ^ (2 / 15 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have h2 : (D : ℝ) ^ (2 / 15 : ℝ) * D = (D : ℝ) ^ (17 / 15 : ℝ) := by
    rw [← Real.rpow_add_one hD0.ne']; norm_num
  unfold topKappa
  rw [h1, h2]

lemma topBillB_R0_sq_le (hk : k.Valid) (hH : k.HorizonOK) {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G)
    (hG1 : G ≤ 1) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) (hl : 1 ≤ log (2 * D / G)) :
    topR0 k C a D G ^ 2 ≤ topAR k C a ^ 2 * (D : ℝ) ^ (8 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + 6) := by
  have hR := topR0_le_ell (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hR0 : 0 ≤ topR0 k C a D G := (topR0_pos hk hD hG hGD).le
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hd2 : ((D : ℝ) ^ (4 / 5 : ℝ)) ^ 2 = (D : ℝ) ^ (8 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  calc topR0 k C a D G ^ 2
      ≤ (topAR k C a * (D : ℝ) ^ (4 / 5 : ℝ) * log (2 * D / G) ^ (a + 3)) ^ 2 :=
        pow_le_pow_left₀ hR0 hR 2
    _ = topAR k C a ^ 2 * ((D : ℝ) ^ (4 / 5 : ℝ)) ^ 2 * (log (2 * D / G) ^ (a + 3)) ^ 2 := by ring
    _ = topAR k C a ^ 2 * (D : ℝ) ^ (8 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + 6) := by
        rw [hd2]; ring

lemma topBillB_K_le (hk : k.Valid) (hH : k.HorizonOK) {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G)
    (hG1 : G ≤ 1) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) (hl : 1 ≤ log (2 * D / G)) :
    ((topP k C a D G).K : ℝ) ≤ (8 * √2 * topAD k + 1) * (D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3 := by
  have h1 := topP_K_le (C := C) (a := a) hk hD hG hGD
  have h2 := topRatio_le_ell (C := C) (a := a) hk hH hD hG hG1 hGD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hs : (1 : ℝ) ≤ (D : ℝ) ^ (1 / 5 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
  have hl3 : (1 : ℝ) ≤ log (2 * D / G) ^ 3 := one_le_pow₀ hl
  have hX : (1 : ℝ) ≤ (D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3 :=
    one_le_mul_of_one_le_of_one_le hs hl3
  have h8 : 0 ≤ 8 * √2 := by positivity
  have h3 : 8 * √2 * (topD1 k D G / topR0 k C a D G) ≤
      8 * √2 * (topAD k * (D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3) :=
    mul_le_mul_of_nonneg_left h2 h8
  nlinarith [h1, h3, hX]

lemma topBillB_Ntot_le (hk : k.Valid) (hH : k.HorizonOK) {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G)
    (hG1 : G ≤ 1) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) (hl : 1 ≤ log (2 * D / G)) :
    ((topP k C a D G).Ntot : ℝ) + 1 ≤
      (8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * (D : ℝ) ^ (2 / 5 : ℝ) * log (2 * D / G) ^ 6 := by
  have h1 := topP_Ntot_le (C := C) (a := a) hk hD hG hGD
  have h2 := topRatio_le_ell (C := C) (a := a) hk hH hD hG hG1 hGD
  have hAD : 0 ≤ topAD k := topSizes_AD_nonneg hk
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hr0 : 0 ≤ topD1 k D G / topR0 k C a D G :=
    div_nonneg (topD1_pos hk hD G).le (topR0_pos hk hD hG hGD).le
  have hs : (1 : ℝ) ≤ (D : ℝ) ^ (1 / 5 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
  have hs2 : (D : ℝ) ^ (1 / 5 : ℝ) ≤ (D : ℝ) ^ (2 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hl3 : log (2 * D / G) ^ 3 ≤ log (2 * D / G) ^ 6 :=
    pow_le_pow_right₀ hl (by norm_num)
  have hl1 : (1 : ℝ) ≤ log (2 * D / G) ^ 3 := one_le_pow₀ hl
  have hl6 : (1 : ℝ) ≤ log (2 * D / G) ^ 6 := one_le_pow₀ hl
  have hd2 : ((D : ℝ) ^ (1 / 5 : ℝ)) ^ 2 = (D : ℝ) ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have hY1 : (1 : ℝ) ≤ (D : ℝ) ^ (2 / 5 : ℝ) * log (2 * D / G) ^ 6 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hD1 (by norm_num)) hl6
  have hZ : (D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3 ≤
      (D : ℝ) ^ (2 / 5 : ℝ) * log (2 * D / G) ^ 6 :=
    mul_le_mul hs2 hl3 (by linarith) (by positivity)
  have hZ2 : ((D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3) ^ 2 =
      (D : ℝ) ^ (2 / 5 : ℝ) * log (2 * D / G) ^ 6 := by
    rw [mul_pow, hd2, ← pow_mul]
  have hrA : topD1 k D G / topR0 k C a D G ≤ topAD k * ((D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3) := by
    linarith [h2]
  have hrY : topD1 k D G / topR0 k C a D G ≤ topAD k * ((D : ℝ) ^ (2 / 5 : ℝ) * log (2 * D / G) ^ 6) :=
    hrA.trans (mul_le_mul_of_nonneg_left hZ hAD)
  have hr2 : (topD1 k D G / topR0 k C a D G) ^ 2 ≤
      topAD k ^ 2 * ((D : ℝ) ^ (2 / 5 : ℝ) * log (2 * D / G) ^ 6) := by
    calc (topD1 k D G / topR0 k C a D G) ^ 2
        ≤ (topAD k * ((D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3)) ^ 2 :=
          pow_le_pow_left₀ hr0 hrA 2
      _ = topAD k ^ 2 * ((D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3) ^ 2 := by ring
      _ = topAD k ^ 2 * ((D : ℝ) ^ (2 / 5 : ℝ) * log (2 * D / G) ^ 6) := by rw [hZ2]
  have h8 : 0 ≤ 8 * √2 := by positivity
  have h8r : 8 * √2 * (topD1 k D G / topR0 k C a D G) ≤
      8 * √2 * (topAD k * ((D : ℝ) ^ (2 / 5 : ℝ) * log (2 * D / G) ^ 6)) :=
    mul_le_mul_of_nonneg_left hrY h8
  have hr2' : 391000 * (topD1 k D G / topR0 k C a D G) ^ 2 ≤
      391000 * (topAD k ^ 2 * ((D : ℝ) ^ (2 / 5 : ℝ) * log (2 * D / G) ^ 6)) :=
    mul_le_mul_of_nonneg_left hr2 (by norm_num)
  nlinarith [h1, h8r, hr2', hY1]

lemma topBillB_sp_G2 {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G)
    (hG1 : G ≤ 1) :
    G ^ 2 * (stagePlaysN (topP k C a D G) : ℝ) ≤
      16 * (topM (topD1 k D G / topR0 k C a D G) : ℝ) *
        (topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D +
          ((D : ℝ) ^ (3 / 4 : ℝ) + 2)) := by
  have h := topP_plays_le (k := k) (C := C) (a := a) (D := D) (G := G)
  have hG2 : 0 < G ^ 2 := pow_pos hG 2
  have hG2le : G ^ 2 ≤ 1 := pow_le_one₀ hG.le hG1
  have hGne : G ≠ 0 := hG.ne'
  have hM0 : (0 : ℝ) ≤ (topM (topD1 k D G / topR0 k C a D G) : ℝ) := Nat.cast_nonneg _
  have hC0 : (25 : ℝ) ≤ topC0 √2 (topR0 k C a D G) G D := topC0_ge _ _ _ _
  have hX : 0 ≤ topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _))
      (Nat.cast_nonneg _)
  have hE : (0 : ℝ) ≤ (D : ℝ) ^ (3 / 4 : ℝ) + 2 := by positivity
  have hGE : G ^ 2 * ((D : ℝ) ^ (3 / 4 : ℝ) + 2) ≤ (D : ℝ) ^ (3 / 4 : ℝ) + 2 :=
    mul_le_of_le_one_left hE hG2le
  calc G ^ 2 * (stagePlaysN (topP k C a D G) : ℝ)
      ≤ G ^ 2 * (16 * (topM (topD1 k D G / topR0 k C a D G) : ℝ) *
          (topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D / G ^ 2 +
            (D : ℝ) ^ (3 / 4 : ℝ) + 2)) := mul_le_mul_of_nonneg_left h hG2.le
    _ = 16 * (topM (topD1 k D G / topR0 k C a D G) : ℝ) *
          (topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D +
            G ^ 2 * ((D : ℝ) ^ (3 / 4 : ℝ) + 2)) := by
        field_simp; ring
    _ ≤ 16 * (topM (topD1 k D G / topR0 k C a D G) : ℝ) *
          (topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D +
            ((D : ℝ) ^ (3 / 4 : ℝ) + 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith

lemma topBillB_fin_G2 {D : ℕ} {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) :
    G ^ 2 * finTR (topP k C a D G) ≤
      100 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * topR0 k C a D G ^ 2 * D + 1 := by
  have hf := topP_fin_le (C := C) (a := a) (k := k) (D := D) (G := G)
  have hG2 : 0 < G ^ 2 := pow_pos hG 2
  have hG2le : G ^ 2 ≤ 1 := pow_le_one₀ hG.le hG1
  have hGne : G ≠ 0 := hG.ne'
  have key : G ^ 2 * finTR (topP k C a D G) ≤
      G ^ 2 * (100 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * topR0 k C a D G ^ 2 * D / G ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left hf hG2.le
  have e : G ^ 2 * (100 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * topR0 k C a D G ^ 2 * D / G ^ 2 + 1) =
      100 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * topR0 k C a D G ^ 2 * D + G ^ 2 := by
    field_simp
  linarith

lemma topBillB_AM_nonneg : 0 ≤ topAM k := by
  unfold topAM
  have := le_max_left (0 : ℝ) (log (40000 * topAD k))
  linarith

lemma topBillB_AC_nonneg : 0 ≤ topAC k C a := by
  unfold topAC
  have h1 := le_max_left (0 : ℝ) (log (250 * √2 * topAR k C a))
  have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  linarith

lemma topBillB_AR_nonneg (hk : k.Valid) : 0 ≤ topAR k C a := by
  have := topSizes_AR_one (C := C) (a := a) hk
  linarith

lemma topBillB_rpow_prod_le {D : ℝ} (hD : 1 ≤ D) {p q s : ℝ} (h : p + q ≤ s) :
    D ^ p * D ^ q ≤ D ^ s := by
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hD h

lemma topBillB_T2_D {D : ℝ} (hD0 : 0 < D) :
    D ^ (1 / 5 : ℝ) * D ^ (2 / 5 : ℝ) * D ^ 5 = D ^ (28 / 5 : ℝ) := by
  have e1 : D ^ (1 / 5 : ℝ) * D ^ (2 / 5 : ℝ) = D ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_add hD0]; norm_num
  have e2 : D ^ (3 / 5 : ℝ) * D ^ 5 = D ^ (28 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hD0]; norm_num
  rw [e1, e2]

lemma topBillB_X_le (hk : k.Valid) (hH : k.HorizonOK) {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G)
    (hG1 : G ≤ 1) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) (hl : 1 ≤ log (2 * D / G)) :
    topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D ≤
      topAR k C a ^ 2 * topAC k C a * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7) := by
  have hR := topBillB_R0_sq_le (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hC := topC0_le_ell (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hK := topBillB_kappa_sq hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hC0 : (0 : ℝ) ≤ topC0 √2 (topR0 k C a D G) G D := le_trans (by norm_num) (topC0_ge _ _ _ _)
  have hAC : 0 ≤ topAC k C a := topBillB_AC_nonneg (k := k) (C := C) (a := a)
  have hb : 0 ≤ topAR k C a ^ 2 * (D : ℝ) ^ (8 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + 6) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hD0.le _)) (pow_nonneg (by linarith) _)
  have hD17 : (0 : ℝ) ≤ (D : ℝ) ^ (17 / 15 : ℝ) := Real.rpow_nonneg hD0.le _
  have h1 : topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D ≤
      topAR k C a ^ 2 * (D : ℝ) ^ (8 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + 6) *
        (topAC k C a * log (2 * D / G)) :=
    mul_le_mul hR hC hC0 hb
  calc topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D
      = topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * (topKappa D ^ 2 * D) := by ring
    _ = topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * (D : ℝ) ^ (17 / 15 : ℝ) := by
        rw [hK]
    _ ≤ topAR k C a ^ 2 * (D : ℝ) ^ (8 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + 6) *
        (topAC k C a * log (2 * D / G)) * (D : ℝ) ^ (17 / 15 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hD17
    _ = topAR k C a ^ 2 * topAC k C a * ((D : ℝ) ^ (8 / 5 : ℝ) * (D : ℝ) ^ (17 / 15 : ℝ)) *
        log (2 * D / G) ^ (2 * a + 7) := by ring
    _ = topAR k C a ^ 2 * topAC k C a * (D : ℝ) ^ (41 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7) := by
        rw [← Real.rpow_add hD0]; norm_num
    _ ≤ topAR k C a ^ 2 * topAC k C a * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num))
            (mul_nonneg (sq_nonneg _) hAC))
          (pow_nonneg (by linarith) _)

lemma topBillB_T1 (hk : k.Valid) (hH : k.HorizonOK) {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G)
    (hG1 : G ≤ 1) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) (hl : 1 ≤ log (2 * D / G)) :
    ((topP k C a D G).K : ℝ) * (G ^ 2 * (stagePlaysN (topP k C a D G) : ℝ)) ≤
      16 * (8 * √2 * topAD k + 1) * topAM k * (topAR k C a ^ 2 * topAC k C a + 3) *
        (D : ℝ) ^ (28 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + c + 12) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hℓ0 : (0 : ℝ) ≤ log (2 * D / G) := by linarith
  have hKP := topBillB_K_le (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hsp := topBillB_sp_G2 (k := k) (C := C) (a := a) hD hG hG1
  have hM := topM_le_ell (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hX := topBillB_X_le (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hAM : 0 ≤ topAM k := topBillB_AM_nonneg (k := k)
  have hAC : 0 ≤ topAC k C a := topBillB_AC_nonneg (k := k) (C := C) (a := a)
  have hAR : 0 ≤ topAR k C a := topBillB_AR_nonneg (C := C) (a := a) hk
  have hAD : 0 ≤ topAD k := topSizes_AD_nonneg hk
  have hC0 : (0 : ℝ) ≤ topC0 √2 (topR0 k C a D G) G D := le_trans (by norm_num) (topC0_ge _ _ _ _)
  have hW1 : (1 : ℝ) ≤ (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hD1 (by norm_num)) (one_le_pow₀ hl)
  have hE : (D : ℝ) ^ (3 / 4 : ℝ) + 2 ≤ 3 * ((D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7)) := by
    have h1 : (D : ℝ) ^ (3 / 4 : ℝ) ≤ (D : ℝ) ^ (44 / 15 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have h2 : (D : ℝ) ^ (44 / 15 : ℝ) ≤ (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7) :=
      le_mul_of_one_le_right (Real.rpow_nonneg hD0.le _) (one_le_pow₀ hl)
    linarith
  have hE0 : (0 : ℝ) ≤ (D : ℝ) ^ (3 / 4 : ℝ) + 2 := by positivity
  have hXnn : 0 ≤ topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hC0) (sq_nonneg _)) (Nat.cast_nonneg _)
  have hXE : topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D +
      ((D : ℝ) ^ (3 / 4 : ℝ) + 2) ≤
      (topAR k C a ^ 2 * topAC k C a + 3) * ((D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7)) := by
    nlinarith [hX, hE]
  have hXEnn : 0 ≤ topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D +
      ((D : ℝ) ^ (3 / 4 : ℝ) + 2) := add_nonneg hXnn hE0
  have hcK : 0 ≤ 8 * √2 * topAD k + 1 := by
    have : 0 ≤ 8 * √2 * topAD k := mul_nonneg (by positivity) hAD
    linarith
  have hMX : 16 * (topM (topD1 k D G / topR0 k C a D G) : ℝ) *
      (topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D +
        ((D : ℝ) ^ (3 / 4 : ℝ) + 2)) ≤
      16 * (topAM k * log (2 * D / G)) *
        ((topAR k C a ^ 2 * topAC k C a + 3) * ((D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7))) :=
    mul_le_mul (by linarith) hXE hXEnn (by have := mul_nonneg hAM hℓ0; linarith)
  have hKM := mul_le_mul hKP hMX (mul_nonneg (by positivity) hXEnn)
    (mul_nonneg (mul_nonneg hcK (Real.rpow_nonneg hD0.le _)) (pow_nonneg hℓ0 3))
  have hKc0 : 0 ≤ 16 * (8 * √2 * topAD k + 1) * topAM k * (topAR k C a ^ 2 * topAC k C a + 3) := by
    have h3 : 0 ≤ topAR k C a ^ 2 * topAC k C a + 3 :=
      add_nonneg (mul_nonneg (sq_nonneg _) hAC) (by norm_num)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcK) hAM) h3
  have hprod : (D : ℝ) ^ (1 / 5 : ℝ) * (D : ℝ) ^ (44 / 15 : ℝ) ≤ (D : ℝ) ^ (28 / 5 : ℝ) :=
    topBillB_rpow_prod_le hD1 (by norm_num)
  have h1 := le_trans (mul_le_mul_of_nonneg_left hsp (Nat.cast_nonneg _)) hKM
  refine h1.trans ?_
  calc (8 * √2 * topAD k + 1) * (D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3 *
        (16 * (topAM k * log (2 * D / G)) *
          ((topAR k C a ^ 2 * topAC k C a + 3) * ((D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7))))
      = 16 * (8 * √2 * topAD k + 1) * topAM k * (topAR k C a ^ 2 * topAC k C a + 3) *
          ((D : ℝ) ^ (1 / 5 : ℝ) * (D : ℝ) ^ (44 / 15 : ℝ)) * log (2 * D / G) ^ (2 * a + 11) := by ring
    _ ≤ 16 * (8 * √2 * topAD k + 1) * topAM k * (topAR k C a ^ 2 * topAC k C a + 3) *
          (D : ℝ) ^ (28 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + 11) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hKc0) (pow_nonneg hℓ0 _)
    _ ≤ 16 * (8 * √2 * topAD k + 1) * topAM k * (topAR k C a ^ 2 * topAC k C a + 3) *
          (D : ℝ) ^ (28 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + c + 12) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega))
          (mul_nonneg hKc0 (Real.rpow_nonneg hD0.le _))

lemma topBillB_T2 (hk : k.Valid) (hH : k.HorizonOK) {D : ℕ} {G : ℝ} (hD2 : 2 ≤ D) (hG : 0 < G)
    (hG1 : G ≤ 1) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) (hl : 1 ≤ log (2 * D / G)) :
    ((topP k C a D G).K : ℝ) * ((((topP k C a D G).Ntot : ℝ) + 1) * (G ^ 2 * topOb Cb c D G)) ≤
      (8 * √2 * topAD k + 1) * (8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * max Cb 0 * 7 ^ c *
        (D : ℝ) ^ (28 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + c + 12) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hD0 : (0 : ℝ) < D := by linarith
  have hℓ0 : (0 : ℝ) ≤ log (2 * D / G) := by linarith
  have hKP := topBillB_K_le (C := C) (a := a) hk hH (show 1 ≤ D by omega) hG hG1 hGD hl
  have hN := topBillB_Ntot_le (C := C) (a := a) hk hH (show 1 ≤ D by omega) hG hG1 hGD hl
  have hOb := topBillB_Ob_le (Cb := Cb) (c := c) hD2 hG hG1
  have hOb0 : 0 ≤ G ^ 2 * topOb Cb c D G := by
    rw [topBillB_Ob_mul hG]
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hD0.le 5))
      (pow_nonneg (topBillB_logO_nonneg hD2 hG hG1) c)
  have hAD : 0 ≤ topAD k := topSizes_AD_nonneg hk
  have hcN : 0 ≤ 8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2 := by
    have h1 : 0 ≤ 8 * √2 * topAD k := mul_nonneg (by positivity) hAD
    have h2 : 0 ≤ 391000 * topAD k ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  have hcK : 0 ≤ 8 * √2 * topAD k + 1 := by
    have : 0 ≤ 8 * √2 * topAD k := mul_nonneg (by positivity) hAD
    linarith
  have hinner := mul_le_mul hN hOb hOb0
    (mul_nonneg (mul_nonneg hcN (Real.rpow_nonneg hD0.le _)) (pow_nonneg hℓ0 6))
  have houter := mul_le_mul hKP hinner (mul_nonneg (by positivity) hOb0)
    (mul_nonneg (mul_nonneg hcK (Real.rpow_nonneg hD0.le _)) (pow_nonneg hℓ0 3))
  have hKc0 : 0 ≤ (8 * √2 * topAD k + 1) * (8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * max Cb 0 * 7 ^ c :=
    mul_nonneg (mul_nonneg (mul_nonneg hcK hcN) (le_max_right _ _)) (by positivity)
  refine houter.trans ?_
  calc (8 * √2 * topAD k + 1) * (D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3 *
        ((8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * (D : ℝ) ^ (2 / 5 : ℝ) * log (2 * D / G) ^ 6 *
          (max Cb 0 * (D : ℝ) ^ 5 * (7 * log (2 * D / G)) ^ c))
      = (8 * √2 * topAD k + 1) * (8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * max Cb 0 * 7 ^ c *
          ((D : ℝ) ^ (1 / 5 : ℝ) * (D : ℝ) ^ (2 / 5 : ℝ) * (D : ℝ) ^ 5) *
          log (2 * D / G) ^ (9 + c) := by ring
    _ = (8 * √2 * topAD k + 1) * (8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * max Cb 0 * 7 ^ c *
          (D : ℝ) ^ (28 / 5 : ℝ) * log (2 * D / G) ^ (9 + c) := by
        rw [topBillB_T2_D hD0]
    _ ≤ (8 * √2 * topAD k + 1) * (8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * max Cb 0 * 7 ^ c *
          (D : ℝ) ^ (28 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + c + 12) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega))
          (mul_nonneg hKc0 (Real.rpow_nonneg hD0.le _))

lemma topBillB_T3 (hk : k.Valid) (hH : k.HorizonOK) {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G)
    (hG1 : G ≤ 1) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) (hl : 1 ≤ log (2 * D / G)) :
    G ^ 2 * (2 * finTR (topP k C a D G)) ≤
      (200 * (topAR k C a ^ 2 * topAC k C a) + 2) * (D : ℝ) ^ (28 / 5 : ℝ) *
        log (2 * D / G) ^ (2 * a + c + 12) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hℓ0 : (0 : ℝ) ≤ log (2 * D / G) := by linarith
  have hf := topBillB_fin_G2 (k := k) (C := C) (a := a) (D := D) hG hG1
  have hX := topBillB_X_le (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hAC : 0 ≤ topAC k C a := topBillB_AC_nonneg (k := k) (C := C) (a := a)
  have hAR2AC : 0 ≤ topAR k C a ^ 2 * topAC k C a := mul_nonneg (sq_nonneg _) hAC
  have hW : (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7) ≤
      (D : ℝ) ^ (28 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + c + 12) :=
    mul_le_mul (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num))
      (pow_le_pow_right₀ hl (by omega)) (pow_nonneg hℓ0 _) (Real.rpow_nonneg hD0.le _)
  have hone : 1 ≤ (D : ℝ) ^ (28 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + c + 12) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hD1 (by norm_num)) (one_le_pow₀ hl)
  have hm := mul_le_mul_of_nonneg_left hW hAR2AC
  linarith [hf, hX, hm, hone]

/-- The length of the octave times `G²`. -/
lemma bill_Mb (hk : k.Valid) (hH : k.HorizonOK) :
    ∃ K : ℝ, ∀ D : ℕ, 2 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → G < (D : ℝ) ^ (-(7 / 15 : ℝ)) →
      G ^ 2 * topMb k C a Cb c D G ≤ K * (D : ℝ) ^ (28 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + c + 12) := by
  refine ⟨16 * (8 * √2 * topAD k + 1) * topAM k * (topAR k C a ^ 2 * topAC k C a + 3) +
    (8 * √2 * topAD k + 1) * (8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * max Cb 0 * 7 ^ c +
    (200 * (topAR k C a ^ 2 * topAC k C a) + 2), ?_⟩
  intro D hD2 G hG hG1 hGD
  have hD1 : 1 ≤ D := by omega
  have hl : 1 ≤ log (2 * D / G) := one_le_ell hD2 hG hG1
  have T1 := topBillB_T1 (C := C) (a := a) (c := c) hk hH hD1 hG hG1 hGD hl
  have T2 := topBillB_T2 (C := C) (a := a) (Cb := Cb) (c := c) hk hH hD2 hG hG1 hGD hl
  have T3 := topBillB_T3 (C := C) (a := a) (c := c) hk hH hD1 hG hG1 hGD hl
  have hdecomp : G ^ 2 * topMb k C a Cb c D G =
      ((topP k C a D G).K : ℝ) * (G ^ 2 * (stagePlaysN (topP k C a D G) : ℝ)) +
      ((topP k C a D G).K : ℝ) * ((((topP k C a D G).Ntot : ℝ) + 1) * (G ^ 2 * topOb Cb c D G)) +
      G ^ 2 * (2 * finTR (topP k C a D G)) := by
    unfold topMb octBoundR
    ring
  rw [hdecomp]
  linarith [T1, T2, T3]

lemma topBillB_x_alg {K N δ pst D1 R0 : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N) (hδ : 0 ≤ δ) (hpst : 0 ≤ pst)
    (hR0 : 0 < R0) (hD1 : 0 < D1) (hRD : R0 ≤ D1) (hp : K * pst ≤ (R0 / D1) ^ 2 / 32)
    (h1 : (N + 3) * δ ≤ 1) (h2 : (D1 / R0) ^ 2 * (N * δ) ≤ 1) :
    0 ≤ K * pst + N * δ ∧ (1 + 908 * (D1 / R0) ^ 2) * (K * pst + N * δ) ≤ 1000 ∧
      (7 / 100 + 91 * (D1 / R0) ^ 2) * (K * pst + N * δ) ≤ 100 := by
  have hR0ne : R0 ≠ 0 := hR0.ne'
  have hD1ne : D1 ≠ 0 := hD1.ne'
  have hNδ0 : 0 ≤ N * δ := mul_nonneg hN hδ
  have hNδ : N * δ ≤ 1 := by nlinarith [h1, hδ, hNδ0]
  have hq : 0 ≤ R0 / D1 := div_nonneg hR0.le hD1.le
  have hq1 : R0 / D1 ≤ 1 := (div_le_one hD1).2 hRD
  have hs : (R0 / D1) ^ 2 ≤ 1 := pow_le_one₀ hq hq1
  have hKp0 : 0 ≤ K * pst := mul_nonneg hK hpst
  have hKp : K * pst ≤ 1 / 32 := by linarith
  have hx0 : 0 ≤ K * pst + N * δ := by linarith
  have hx : K * pst + N * δ ≤ 33 / 32 := by linarith
  have hr0 : 0 ≤ (D1 / R0) ^ 2 := sq_nonneg _
  have hprod1 : (D1 / R0) * (R0 / D1) = 1 := by field_simp
  have hsq : (D1 / R0) ^ 2 * (R0 / D1) ^ 2 = 1 := by
    rw [← mul_pow, hprod1, one_pow]
  have hr2K : (D1 / R0) ^ 2 * (K * pst) ≤ 1 / 32 := by
    calc (D1 / R0) ^ 2 * (K * pst) ≤ (D1 / R0) ^ 2 * ((R0 / D1) ^ 2 / 32) :=
          mul_le_mul_of_nonneg_left hp hr0
      _ = ((D1 / R0) ^ 2 * (R0 / D1) ^ 2) / 32 := by ring
      _ = 1 / 32 := by rw [hsq]
  have hr2x : (D1 / R0) ^ 2 * (K * pst + N * δ) ≤ 33 / 32 := by
    have e : (D1 / R0) ^ 2 * (K * pst + N * δ) =
        (D1 / R0) ^ 2 * (K * pst) + (D1 / R0) ^ 2 * (N * δ) := by ring
    rw [e]
    linarith
  refine ⟨hx0, ?_, ?_⟩
  · have e : (1 + 908 * (D1 / R0) ^ 2) * (K * pst + N * δ) =
        (K * pst + N * δ) + 908 * ((D1 / R0) ^ 2 * (K * pst + N * δ)) := by ring
    rw [e]
    linarith
  · have e : (7 / 100 + 91 * (D1 / R0) ^ 2) * (K * pst + N * δ) =
        7 / 100 * (K * pst + N * δ) + 91 * ((D1 / R0) ^ 2 * (K * pst + N * δ)) := by ring
    rw [e]
    linarith

lemma topBillB_pst_le {D : ℕ} {G : ℝ} :
    ((topP k C a D G).K : ℝ) * topPst k C a D G ≤ (topR0 k C a D G / topD1 k D G) ^ 2 / 32 := by
  unfold topPst
  rw [show (topP k C a D G).R = topR0 k C a D G from rfl,
    show (topP k C a D G).D = topD1 k D G from rfl]
  by_cases hK0 : ((topP k C a D G).K : ℝ) = 0
  · rw [hK0, zero_mul]
    positivity
  · have e : ((topP k C a D G).K : ℝ) * ((topR0 k C a D G / topD1 k D G) ^ 2 /
        (32 * ((topP k C a D G).K : ℝ))) = (topR0 k C a D G / topD1 k D G) ^ 2 / 32 := by
      field_simp
    rw [e]

lemma topBillB_Gco_eq {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G) :
    G * topCo Co c D G = max Co 0 * (D : ℝ) ^ (23 / 8 : ℝ) * topLogO D G ^ c / topKappa2 D := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hκ : topKappa2 D ≠ 0 := by
    unfold topKappa2
    exact (Real.rpow_pos_of_pos hD0 _).ne'
  have hGne : G ≠ 0 := hG.ne'
  unfold topCo
  field_simp

lemma topBillB_Gco_le (hk : k.Valid) (hH : k.HorizonOK) {D : ℕ} {G : ℝ} (hD2 : 2 ≤ D) (hG : 0 < G)
    (hG1 : G ≤ 1) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) (hl : 1 ≤ log (2 * D / G)) :
    ((topP k C a D G).Ntot : ℝ) * (G * topCo Co c D G) ≤
      (8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * max Co 0 * 7 ^ c *
        (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + c + 12) := by
  have hD : 1 ≤ D := by omega
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hℓ0 : (0 : ℝ) ≤ log (2 * D / G) := by linarith
  have hℓ1 : (1 : ℝ) ≤ log (2 * D / G) := hl
  have hN := topBillB_Ntot_le (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hN0 : (0 : ℝ) ≤ ((topP k C a D G).Ntot : ℝ) := Nat.cast_nonneg _
  have hN' : ((topP k C a D G).Ntot : ℝ) ≤
      (8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * (D : ℝ) ^ (2 / 5 : ℝ) * log (2 * D / G) ^ 6 := by
    linarith
  have hAD : 0 ≤ topAD k := topSizes_AD_nonneg hk
  have hcN : 0 ≤ 8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2 := by
    have h1 : 0 ≤ 8 * √2 * topAD k := mul_nonneg (by positivity) hAD
    have h2 : 0 ≤ 391000 * topAD k ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  rw [topBillB_Gco_eq hD hG]
  have hL0 := topBillB_logO_nonneg hD2 hG hG1
  have hLc : topLogO D G ^ c ≤ (7 * log (2 * D / G)) ^ c :=
    pow_le_pow_left₀ hL0 (topBillB_logO_le hD2 hG hG1) c
  have hκ : 0 < topKappa2 D := by
    unfold topKappa2
    exact Real.rpow_pos_of_pos hD0 _
  have hCo : 0 ≤ max Co 0 := le_max_right _ _
  have hA0 : 0 ≤ max Co 0 * (D : ℝ) ^ (23 / 8 : ℝ) := mul_nonneg hCo (Real.rpow_nonneg hD0.le _)
  have hnum : ((topP k C a D G).Ntot : ℝ) * (max Co 0 * (D : ℝ) ^ (23 / 8 : ℝ) * topLogO D G ^ c) ≤
      (8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * (D : ℝ) ^ (2 / 5 : ℝ) * log (2 * D / G) ^ 6 *
        (max Co 0 * (D : ℝ) ^ (23 / 8 : ℝ) * (7 * log (2 * D / G)) ^ c) :=
    mul_le_mul hN' (mul_le_mul_of_nonneg_left hLc hA0)
      (mul_nonneg hA0 (pow_nonneg hL0 c))
      (mul_nonneg (mul_nonneg hcN (Real.rpow_nonneg hD0.le _)) (pow_nonneg hℓ0 6))
  have e : (D : ℝ) ^ (2 / 5 : ℝ) * (D : ℝ) ^ (23 / 8 : ℝ) / topKappa2 D = (D : ℝ) ^ (349 / 120 : ℝ) := by
    unfold topKappa2
    rw [← Real.rpow_add hD0, ← Real.rpow_sub hD0]
    norm_num
  have e2 : (D : ℝ) ^ (349 / 120 : ℝ) ≤ (D : ℝ) ^ (44 / 15 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hK0 : 0 ≤ (8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * max Co 0 * 7 ^ c :=
    mul_nonneg (mul_nonneg hcN hCo) (by positivity)
  calc ((topP k C a D G).Ntot : ℝ) * (max Co 0 * (D : ℝ) ^ (23 / 8 : ℝ) * topLogO D G ^ c / topKappa2 D)
      = ((topP k C a D G).Ntot : ℝ) * (max Co 0 * (D : ℝ) ^ (23 / 8 : ℝ) * topLogO D G ^ c) / topKappa2 D := by
        ring
    _ ≤ (8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * (D : ℝ) ^ (2 / 5 : ℝ) * log (2 * D / G) ^ 6 *
          (max Co 0 * (D : ℝ) ^ (23 / 8 : ℝ) * (7 * log (2 * D / G)) ^ c) / topKappa2 D :=
        div_le_div_of_nonneg_right hnum hκ.le
    _ = (8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * max Co 0 * 7 ^ c *
          ((D : ℝ) ^ (2 / 5 : ℝ) * (D : ℝ) ^ (23 / 8 : ℝ) / topKappa2 D) * log (2 * D / G) ^ (6 + c) := by
        ring
    _ = (8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * max Co 0 * 7 ^ c *
          (D : ℝ) ^ (349 / 120 : ℝ) * log (2 * D / G) ^ (6 + c) := by
        rw [e]
    _ ≤ (8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * max Co 0 * 7 ^ c *
          (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + c + 12) :=
        mul_le_mul (mul_le_mul_of_nonneg_left e2 hK0)
          (pow_le_pow_right₀ hℓ1 (by omega)) (pow_nonneg hℓ0 _)
          (mul_nonneg hK0 (Real.rpow_nonneg hD0.le _))

lemma topBillB_KR0sq_le (hk : k.Valid) (hH : k.HorizonOK) {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G)
    (hG1 : G ≤ 1) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) (hl : 1 ≤ log (2 * D / G)) :
    ((topP k C a D G).K : ℝ) * topR0 k C a D G ^ 2 ≤
      (8 * √2 * topAD k * topAR k C a + topAR k C a ^ 2) * (D : ℝ) ^ (9 / 5 : ℝ) *
        log (2 * D / G) ^ (2 * a + 6) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hℓ0 : (0 : ℝ) ≤ log (2 * D / G) := by linarith
  have hℓ1 : (1 : ℝ) ≤ log (2 * D / G) := hl
  have hR0 : 0 < topR0 k C a D G := topR0_pos hk hD hG hGD
  have hK := topP_K_le (C := C) (a := a) hk hD hG hGD
  have hKR : ((topP k C a D G).K : ℝ) * topR0 k C a D G ^ 2 ≤
      (8 * √2 * (topD1 k D G / topR0 k C a D G) + 1) * topR0 k C a D G ^ 2 :=
    mul_le_mul_of_nonneg_right hK (sq_nonneg _)
  have hid : (8 * √2 * (topD1 k D G / topR0 k C a D G) + 1) * topR0 k C a D G ^ 2 =
      8 * √2 * topD1 k D G * topR0 k C a D G + topR0 k C a D G ^ 2 := by
    have hne : topR0 k C a D G ≠ 0 := hR0.ne'
    field_simp
  have hD1le := topD1_le_ell hk hH hD hG hG1 hGD
  have hR0le := topR0_le_ell (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hR0nn : 0 ≤ topR0 k C a D G := hR0.le
  have hAD : 0 ≤ topAD k := topSizes_AD_nonneg hk
  have hAR : 0 ≤ topAR k C a := topBillB_AR_nonneg (C := C) (a := a) hk
  have hprod : topD1 k D G * topR0 k C a D G ≤
      (topAD k * D * log (2 * D / G) ^ 3) *
        (topAR k C a * (D : ℝ) ^ (4 / 5 : ℝ) * log (2 * D / G) ^ (a + 3)) :=
    mul_le_mul hD1le hR0le hR0nn (mul_nonneg (mul_nonneg hAD (Nat.cast_nonneg _)) (pow_nonneg hℓ0 3))
  have hD95 : (D : ℝ) ^ (9 / 5 : ℝ) = D * (D : ℝ) ^ (4 / 5 : ℝ) := by
    rw [show (9 / 5 : ℝ) = 1 + 4 / 5 by norm_num, Real.rpow_add hD0, Real.rpow_one]
  have hm2 : (topAD k * D * log (2 * D / G) ^ 3) *
      (topAR k C a * (D : ℝ) ^ (4 / 5 : ℝ) * log (2 * D / G) ^ (a + 3)) =
      topAD k * topAR k C a * (D : ℝ) ^ (9 / 5 : ℝ) * log (2 * D / G) ^ (a + 6) := by
    rw [hD95]
    ring
  have hℓa : log (2 * D / G) ^ (a + 6) ≤ log (2 * D / G) ^ (2 * a + 6) :=
    pow_le_pow_right₀ hℓ1 (by omega)
  have hR2 := topBillB_R0_sq_le (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hD85 : (D : ℝ) ^ (8 / 5 : ℝ) ≤ (D : ℝ) ^ (9 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hR2' : topR0 k C a D G ^ 2 ≤
      topAR k C a ^ 2 * (D : ℝ) ^ (9 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + 6) := by
    calc topR0 k C a D G ^ 2
        ≤ topAR k C a ^ 2 * (D : ℝ) ^ (8 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + 6) := hR2
      _ ≤ topAR k C a ^ 2 * (D : ℝ) ^ (9 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + 6) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD85 (sq_nonneg _)) (pow_nonneg hℓ0 _)
  have hm1 : 8 * √2 * (topD1 k D G * topR0 k C a D G) ≤
      8 * √2 * (topAD k * topAR k C a * (D : ℝ) ^ (9 / 5 : ℝ) * log (2 * D / G) ^ (a + 6)) := by
    rw [← hm2]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  have hm3 : 8 * √2 * (topAD k * topAR k C a * (D : ℝ) ^ (9 / 5 : ℝ) * log (2 * D / G) ^ (a + 6)) ≤
      8 * √2 * (topAD k * topAR k C a * (D : ℝ) ^ (9 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + 6)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hℓa
      (mul_nonneg (mul_nonneg hAD hAR) (Real.rpow_nonneg hD0.le _))
  nlinarith [hKR, hid, hm1, hm3, hR2']

lemma topBillB_KX_le (hk : k.Valid) (hH : k.HorizonOK) {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G)
    (hG1 : G ≤ 1) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) (hl : 1 ≤ log (2 * D / G)) :
    ((topP k C a D G).K : ℝ) * (topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D) ≤
      (8 * √2 * topAD k * topAR k C a + topAR k C a ^ 2) * topAC k C a * (D : ℝ) ^ (44 / 15 : ℝ) *
        log (2 * D / G) ^ (2 * a + 7) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hℓ0 : (0 : ℝ) ≤ log (2 * D / G) := by linarith
  have hKR := topBillB_KR0sq_le (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hC := topC0_le_ell (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hK2 := topBillB_kappa_sq hD
  have hC0 : (0 : ℝ) ≤ topC0 √2 (topR0 k C a D G) G D := le_trans (by norm_num) (topC0_ge _ _ _ _)
  have hAC : 0 ≤ topAC k C a := topBillB_AC_nonneg (k := k) (C := C) (a := a)
  have hAD : 0 ≤ topAD k := topSizes_AD_nonneg hk
  have hAR : 0 ≤ topAR k C a := topBillB_AR_nonneg (C := C) (a := a) hk
  have hc : 0 ≤ 8 * √2 * topAD k * topAR k C a + topAR k C a ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg (by positivity) hAD) hAR) (sq_nonneg _)
  have hD17 : (0 : ℝ) ≤ (D : ℝ) ^ (17 / 15 : ℝ) := Real.rpow_nonneg hD0.le _
  have hY : 0 ≤ (8 * √2 * topAD k * topAR k C a + topAR k C a ^ 2) * (D : ℝ) ^ (9 / 5 : ℝ) *
      log (2 * D / G) ^ (2 * a + 6) :=
    mul_nonneg (mul_nonneg hc (Real.rpow_nonneg hD0.le _)) (pow_nonneg hℓ0 _)
  calc ((topP k C a D G).K : ℝ) * (topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D)
      = ((topP k C a D G).K : ℝ) * topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D *
          (topKappa D ^ 2 * D) := by ring
    _ = ((topP k C a D G).K : ℝ) * topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D *
          (D : ℝ) ^ (17 / 15 : ℝ) := by rw [hK2]
    _ ≤ (8 * √2 * topAD k * topAR k C a + topAR k C a ^ 2) * (D : ℝ) ^ (9 / 5 : ℝ) *
          log (2 * D / G) ^ (2 * a + 6) * (topAC k C a * log (2 * D / G)) * (D : ℝ) ^ (17 / 15 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hKR hC hC0 hY) hD17
    _ = (8 * √2 * topAD k * topAR k C a + topAR k C a ^ 2) * topAC k C a *
          ((D : ℝ) ^ (9 / 5 : ℝ) * (D : ℝ) ^ (17 / 15 : ℝ)) * log (2 * D / G) ^ (2 * a + 7) := by
        ring
    _ = (8 * √2 * topAD k * topAR k C a + topAR k C a ^ 2) * topAC k C a *
          (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7) := by
        rw [← Real.rpow_add hD0]
        norm_num

lemma topBillB_Ksp_le (hk : k.Valid) (hH : k.HorizonOK) {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G)
    (hG1 : G ≤ 1) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) (hl : 1 ≤ log (2 * D / G)) :
    ((topP k C a D G).K : ℝ) * (G ^ 2 * (stagePlaysN (topP k C a D G) : ℝ)) ≤
      16 * topAM k * ((8 * √2 * topAD k * topAR k C a + topAR k C a ^ 2) * topAC k C a +
        3 * (8 * √2 * topAD k + 1)) * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + c + 12) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hℓ0 : (0 : ℝ) ≤ log (2 * D / G) := by linarith
  have hℓ1 : (1 : ℝ) ≤ log (2 * D / G) := hl
  have hsp := topBillB_sp_G2 (k := k) (C := C) (a := a) hD hG hG1
  have hM := topM_le_ell (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hKX := topBillB_KX_le (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hKP := topBillB_K_le (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hAM : 0 ≤ topAM k := topBillB_AM_nonneg (k := k)
  have hAC : 0 ≤ topAC k C a := topBillB_AC_nonneg (k := k) (C := C) (a := a)
  have hAD : 0 ≤ topAD k := topSizes_AD_nonneg hk
  have hAR : 0 ≤ topAR k C a := topBillB_AR_nonneg (C := C) (a := a) hk
  have hcK : 0 ≤ 8 * √2 * topAD k + 1 := by
    have : 0 ≤ 8 * √2 * topAD k := mul_nonneg (by positivity) hAD
    linarith
  have hQ : 0 ≤ (8 * √2 * topAD k * topAR k C a + topAR k C a ^ 2) * topAC k C a :=
    mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) hAD) hAR) (sq_nonneg _)) hAC
  have hQ3 : 0 ≤ (8 * √2 * topAD k * topAR k C a + topAR k C a ^ 2) * topAC k C a +
      3 * (8 * √2 * topAD k + 1) := add_nonneg hQ (mul_nonneg (by norm_num) hcK)
  have hE' : (D : ℝ) ^ (3 / 4 : ℝ) + 2 ≤ 3 * (D : ℝ) ^ (3 / 4 : ℝ) := by
    have : 1 ≤ (D : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
    linarith
  have hE0 : 0 ≤ (D : ℝ) ^ (3 / 4 : ℝ) + 2 := by positivity
  have hKE : ((topP k C a D G).K : ℝ) * ((D : ℝ) ^ (3 / 4 : ℝ) + 2) ≤
      3 * (8 * √2 * topAD k + 1) * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7) := by
    have h1 : ((topP k C a D G).K : ℝ) * ((D : ℝ) ^ (3 / 4 : ℝ) + 2) ≤
        (8 * √2 * topAD k + 1) * (D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3 *
          (3 * (D : ℝ) ^ (3 / 4 : ℝ)) :=
      mul_le_mul hKP hE' hE0 (mul_nonneg (mul_nonneg hcK (Real.rpow_nonneg hD0.le _)) (pow_nonneg hℓ0 3))
    have hpr : (D : ℝ) ^ (1 / 5 : ℝ) * (D : ℝ) ^ (3 / 4 : ℝ) ≤ (D : ℝ) ^ (44 / 15 : ℝ) :=
      topBillB_rpow_prod_le hD1 (by norm_num)
    have hℓ3 : log (2 * D / G) ^ 3 ≤ log (2 * D / G) ^ (2 * a + 7) :=
      pow_le_pow_right₀ hℓ1 (by omega)
    calc ((topP k C a D G).K : ℝ) * ((D : ℝ) ^ (3 / 4 : ℝ) + 2)
        ≤ (8 * √2 * topAD k + 1) * (D : ℝ) ^ (1 / 5 : ℝ) * log (2 * D / G) ^ 3 *
          (3 * (D : ℝ) ^ (3 / 4 : ℝ)) := h1
      _ = 3 * (8 * √2 * topAD k + 1) * ((D : ℝ) ^ (1 / 5 : ℝ) * (D : ℝ) ^ (3 / 4 : ℝ)) *
          log (2 * D / G) ^ 3 := by ring
      _ ≤ 3 * (8 * √2 * topAD k + 1) * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ 3 := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hℓ0 3)
          exact mul_le_mul_of_nonneg_left hpr (mul_nonneg (by norm_num) hcK)
      _ ≤ 3 * (8 * √2 * topAD k + 1) * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7) := by
          apply mul_le_mul_of_nonneg_left hℓ3
          exact mul_nonneg (mul_nonneg (by norm_num) hcK) (Real.rpow_nonneg hD0.le _)
  have hKXE : ((topP k C a D G).K : ℝ) *
      (topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D +
        ((D : ℝ) ^ (3 / 4 : ℝ) + 2)) ≤
      ((8 * √2 * topAD k * topAR k C a + topAR k C a ^ 2) * topAC k C a +
        3 * (8 * √2 * topAD k + 1)) * ((D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7)) := by
    linarith [hKX, hKE]
  have hXnn : 0 ≤ topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D +
      ((D : ℝ) ^ (3 / 4 : ℝ) + 2) := by
    have hC0 : (0 : ℝ) ≤ topC0 √2 (topR0 k C a D G) G D := le_trans (by norm_num) (topC0_ge _ _ _ _)
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hC0) (sq_nonneg _))
      (Nat.cast_nonneg _)) hE0
  have hMpos : (0 : ℝ) ≤ (topM (topD1 k D G / topR0 k C a D G) : ℝ) := Nat.cast_nonneg _
  have h_a : ((topP k C a D G).K : ℝ) * (G ^ 2 * (stagePlaysN (topP k C a D G) : ℝ)) ≤
      ((topP k C a D G).K : ℝ) * (16 * (topM (topD1 k D G / topR0 k C a D G) : ℝ) *
        (topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D +
          ((D : ℝ) ^ (3 / 4 : ℝ) + 2))) :=
    mul_le_mul_of_nonneg_left hsp (Nat.cast_nonneg _)
  have h_b : 16 * (topM (topD1 k D G / topR0 k C a D G) : ℝ) *
      (((topP k C a D G).K : ℝ) *
        (topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D +
          ((D : ℝ) ^ (3 / 4 : ℝ) + 2))) ≤
      16 * (topAM k * log (2 * D / G)) *
        (((8 * √2 * topAD k * topAR k C a + topAR k C a ^ 2) * topAC k C a +
          3 * (8 * √2 * topAD k + 1)) * ((D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7))) :=
    mul_le_mul (by linarith [hM]) hKXE
      (mul_nonneg (Nat.cast_nonneg _) hXnn)
      (mul_nonneg (by norm_num) (mul_nonneg hAM hℓ0))
  calc ((topP k C a D G).K : ℝ) * (G ^ 2 * (stagePlaysN (topP k C a D G) : ℝ))
      ≤ ((topP k C a D G).K : ℝ) * (16 * (topM (topD1 k D G / topR0 k C a D G) : ℝ) *
        (topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D +
          ((D : ℝ) ^ (3 / 4 : ℝ) + 2))) := h_a
    _ = 16 * (topM (topD1 k D G / topR0 k C a D G) : ℝ) *
        (((topP k C a D G).K : ℝ) *
          (topR0 k C a D G ^ 2 * topC0 √2 (topR0 k C a D G) G D * topKappa D ^ 2 * D +
            ((D : ℝ) ^ (3 / 4 : ℝ) + 2))) := by ring
    _ ≤ 16 * (topAM k * log (2 * D / G)) *
        (((8 * √2 * topAD k * topAR k C a + topAR k C a ^ 2) * topAC k C a +
          3 * (8 * √2 * topAD k + 1)) * ((D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7))) := h_b
    _ = 16 * topAM k * ((8 * √2 * topAD k * topAR k C a + topAR k C a ^ 2) * topAC k C a +
        3 * (8 * √2 * topAD k + 1)) * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 8) := by ring
    _ ≤ 16 * topAM k * ((8 * √2 * topAD k * topAR k C a + topAR k C a ^ 2) * topAC k C a +
        3 * (8 * √2 * topAD k + 1)) * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + c + 12) := by
        apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hℓ1 (by omega))
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hAM) hQ3) (Real.rpow_nonneg hD0.le _)

lemma topBillB_F_le (hk : k.Valid) (hH : k.HorizonOK) {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G)
    (hG1 : G ≤ 1) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) (hl : 1 ≤ log (2 * D / G)) :
    G ^ 2 * finTR (topP k C a D G) ≤
      (100 * (topAR k C a ^ 2 * topAC k C a) + 1) * (D : ℝ) ^ (44 / 15 : ℝ) *
        log (2 * D / G) ^ (2 * a + c + 12) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hℓ0 : (0 : ℝ) ≤ log (2 * D / G) := by linarith
  have hℓ1 : (1 : ℝ) ≤ log (2 * D / G) := hl
  have hf := topBillB_fin_G2 (k := k) (C := C) (a := a) (D := D) hG hG1
  have hX := topBillB_X_le (C := C) (a := a) hk hH hD hG hG1 hGD hl
  have hAC : 0 ≤ topAC k C a := topBillB_AC_nonneg (k := k) (C := C) (a := a)
  have hAR2AC : 0 ≤ topAR k C a ^ 2 * topAC k C a := mul_nonneg (sq_nonneg _) hAC
  have hV : (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + 7) ≤
      (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + c + 12) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hℓ1 (by omega))
      (Real.rpow_nonneg hD0.le _)
  have hV1 : 1 ≤ (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + c + 12) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hD1 (by norm_num)) (one_le_pow₀ hl)
  have hW := mul_le_mul_of_nonneg_left hV hAR2AC
  linarith [hf, hX, hW, hV1]

/-- The bill of the octave times `G`. -/
lemma bill_BO (hk : k.Valid) (hH : k.HorizonOK) :
    ∃ K : ℝ, ∀ D : ℕ, 2 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → G < (D : ℝ) ^ (-(7 / 15 : ℝ)) →
      topR0 k C a D G ≤ topD1 k D G →
      ((topP k C a D G).Ntot + 3) * topDelta D G ≤ 1 →
      (topD1 k D G / topR0 k C a D G) ^ 2 * ((topP k C a D G).Ntot * topDelta D G) ≤ 1 →
      G * topBO k C a Co c D G ≤ K * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + c + 12) := by
  refine ⟨1005 * (16 * topAM k * ((8 * √2 * topAD k * topAR k C a + topAR k C a ^ 2) * topAC k C a +
      3 * (8 * √2 * topAD k + 1))) +
    (8 * √2 * topAD k + 3 + 391000 * topAD k ^ 2) * max Co 0 * 7 ^ c +
    2516 / 25 * (100 * (topAR k C a ^ 2 * topAC k C a) + 1), ?_⟩
  intro D hD2 G hG hG1 hGD hR0D h1 h2
  have hD : 1 ≤ D := by omega
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hl : 1 ≤ log (2 * D / G) := one_le_ell hD2 hG hG1
  have hℓ0 : (0 : ℝ) ≤ log (2 * D / G) := by linarith
  have hPD : (topP k C a D G).D = topD1 k D G := rfl
  have hPR : (topP k C a D G).R = topR0 k C a D G := rfl
  have hPG : (topP k C a D G).G = G := rfl
  have hdecomp : G * topBO k C a Co c D G =
      5 * (((topP k C a D G).K : ℝ) * (G ^ 2 * (stagePlaysN (topP k C a D G) : ℝ))) +
      ((topP k C a D G).K : ℝ) * (G ^ 2 * (stagePlaysN (topP k C a D G) : ℝ)) *
        ((1 + 908 * (topD1 k D G / topR0 k C a D G) ^ 2) *
          (((topP k C a D G).K : ℝ) * topPst k C a D G + ((topP k C a D G).Ntot : ℝ) * topDelta D G)) +
      ((topP k C a D G).Ntot : ℝ) * (G * topCo Co c D G) +
      16 / 25 * (G ^ 2 * finTR (topP k C a D G)) +
      G ^ 2 * finTR (topP k C a D G) *
        ((7 / 100 + 91 * (topD1 k D G / topR0 k C a D G) ^ 2) *
          (((topP k C a D G).K : ℝ) * topPst k C a D G + ((topP k C a D G).Ntot : ℝ) * topDelta D G)) := by
    unfold topBO octBillR
    rw [hPD, hPR, hPG]
    ring
  have hk' : (0 : ℝ) ≤ ((topP k C a D G).K : ℝ) := Nat.cast_nonneg _
  have hN' : (0 : ℝ) ≤ ((topP k C a D G).Ntot : ℝ) := Nat.cast_nonneg _
  have hδ : 0 ≤ topDelta D G := div_nonneg hG.le (pow_nonneg hD0.le 6)
  have hpst0 : 0 ≤ topPst k C a D G := by
    unfold topPst
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hk')
  have hpst := topBillB_pst_le (k := k) (C := C) (a := a) (D := D) (G := G)
  have h1' : (((topP k C a D G).Ntot : ℝ) + 3) * topDelta D G ≤ 1 := by
    exact_mod_cast h1
  have hR0p : 0 < topR0 k C a D G := topR0_pos hk hD hG hGD
  have hD1p : 0 < topD1 k D G := topD1_pos hk hD G
  obtain ⟨hx0, hB, hC2⟩ := topBillB_x_alg hk' hN' hδ hpst0 hR0p hD1p hR0D hpst h1' h2
  have hA := topBillB_Ksp_le (C := C) (a := a) (c := c) hk hH hD hG hG1 hGD hl
  have hC := topBillB_Gco_le (C := C) (a := a) (c := c) (Co := Co) hk hH hD2 hG hG1 hGD hl
  have hF := topBillB_F_le (C := C) (a := a) (c := c) hk hH hD hG hG1 hGD hl
  have hA0 : 0 ≤ ((topP k C a D G).K : ℝ) * (G ^ 2 * (stagePlaysN (topP k C a D G) : ℝ)) :=
    mul_nonneg hk' (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have hF0 : 0 ≤ G ^ 2 * finTR (topP k C a D G) :=
    mul_nonneg (sq_nonneg _) (by unfold finTR; positivity)
  have hAB := mul_le_mul_of_nonneg_left hB hA0
  have hFB := mul_le_mul_of_nonneg_left hC2 hF0
  rw [hdecomp]
  linarith [hA, hAB, hC, hF, hFB, hF0]

end BcoDim.Oct30.TopOct
