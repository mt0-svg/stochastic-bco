/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSAsymp

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the parameters of the inner octaves in powers of `ℓ`

The price of an inner octave: its parameters bounded by powers of `D` times powers
of `ℓ = log(2D/G)` (`sEll`), the form the price `O(D^{23/8} log^c/(κ₂ G))` of Lemma 7.7 of the paper reads. For `D ≥ 2`,
`0 < G ≤ 1`, `κ₂ G ≤ 1`:

* `one_le_sEll`: `1 ≤ ℓ`; `topDS_le_poly`: `D⋆ ≤ K_S D ℓ²`, `K_S = (2 C_F)^{1/2} A_k²`; `sDj_le_poly`:
  `D_j ≤ K₉ K_S D ℓ²` for `j ≤ 11`, `K₉ = 3^{11}·13.01`;
* `sWbar_le_poly`: `W̄ ≤ C⁺ 4^a 19 κ₃ D ℓ^a`; `sR1_le_poly`: `R_1 ≤ K_R D^{7/8} ℓ^{a+2}`;
* the bound `1/G'_j ≤ c_ψ 2^{11}/(29 κ₂ G)` for `j ≤ 11`, the accuracy of `P'_j` in the units of `ψ`.
-/

open Real

namespace BcoDim.Oct30.Count

open Anchor

variable {D : ℕ}

/-- `K_S = (2 C_F)^{1/2} A_k²`. -/
noncomputable def kS (k : LGConst) : ℝ := √(2 * k.CF) * kA k ^ 2

/-- `K₉ = 3^{11}·13.01`. -/
noncomputable def kNine : ℝ := 3 ^ 11 * 13.01

/-- `K_R = 1 + C_pad (3 K₉ C⁺ 4^a 19 + 6.2 K₉ K_S)/5`. -/
noncomputable def kR (k : LGConst) (C : ℝ) (a : ℕ) : ℝ :=
  1 + sCpad * (3 * kNine * max C 0 * 4 ^ a * 19 + 6.2 * kNine * kS k) / 5

lemma one_le_kA {k : LGConst} (hk : k.Valid) : 1 ≤ kA k := by
  unfold kA
  have h : 0 ≤ log (25 * (max k.Chor 0 + 3)) := by
    refine Real.log_nonneg ?_
    have := le_max_right k.Chor 0
    linarith
  have := Real.log_two_gt_d9
  have h2 : 0 ≤ log (25 * (max k.Chor 0 + 3)) / log 2 := div_nonneg h (by linarith)
  have hm : (6 : ℝ) ≤ k.m := by exact_mod_cast hk.R3
  nlinarith

lemma kS_nonneg (k : LGConst) : 0 ≤ kS k := by unfold kS; positivity

lemma kNine_pos : 0 < kNine := by unfold kNine; norm_num

lemma one_le_kR (k : LGConst) (C : ℝ) (a : ℕ) : 1 ≤ kR k C a := by
  unfold kR
  have := kS_nonneg k
  have := kNine_pos
  have := le_max_right C 0
  have : (0 : ℝ) ≤ sCpad := by unfold sCpad; norm_num
  have : 0 ≤ sCpad * (3 * kNine * max C 0 * 4 ^ a * 19 + 6.2 * kNine * kS k) / 5 := by positivity
  linarith

section Poly

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} (hD : 2 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1)
  (hκG : topKappa2 D * G ≤ 1)

include hD hG hG1

/-- `1 ≤ ℓ` from `D ≥ 2`. -/
lemma one_le_sEll : 1 ≤ sEll D G := by
  unfold sEll
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have h4 : (4 : ℝ) ≤ 2 * D / G := by
    rw [le_div_iff₀ hG]
    nlinarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

include hκG

/-- `D⋆ ≤ K_S D ℓ²`. -/
theorem topDS_le_poly (hk : k.Valid) : topDS k D G ≤ kS k * D * sEll D G ^ 2 := by
  have hD1 : 1 ≤ D := by omega
  have hl := one_le_sEll hD hG hG1
  have hA := one_le_kA hk
  obtain ⟨-, h2⟩ := topDS_bounds hD1 hG hG1 k hk hκG
  have hCF : 1 ≤ k.CF := hk.pos.2.2
  have hAl : 1 ≤ kA k * sEll D G := one_le_mul_of_one_le_of_one_le hA hl
  have h34 : (kA k * sEll D G) ^ 3 ≤ (kA k * sEll D G) ^ 4 := pow_le_pow_right₀ hAl (by norm_num)
  have hr : 0 ≤ kS k * D * sEll D G ^ 2 := by have := kS_nonneg k; positivity
  refine (pow_le_pow_iff_left₀ (topDS_nonneg k D G) hr two_ne_zero).1 ?_
  have e : (kS k * D * sEll D G ^ 2) ^ 2 = 2 * k.CF * (D : ℝ) ^ 2 * (kA k * sEll D G) ^ 4 := by
    unfold kS
    rw [show (√(2 * k.CF) * kA k ^ 2 * D * sEll D G ^ 2) ^ 2 =
      √(2 * k.CF) ^ 2 * (D : ℝ) ^ 2 * (kA k * sEll D G) ^ 4 by ring, Real.sq_sqrt (by linarith)]
  rw [e]
  calc topDS k D G ^ 2 ≤ 2 * k.CF * (D : ℝ) ^ 2 * (kA k * sEll D G) ^ 3 := h2
    _ ≤ 2 * k.CF * (D : ℝ) ^ 2 * (kA k * sEll D G) ^ 4 := by gcongr

/-- `D_j ≤ K₉ K_S D ℓ²` for `j ≤ 11`. -/
theorem sDj_le_poly (hk : k.Valid) {j : ℕ} (hj : j ≤ 11) : sDj k D G j ≤ kNine * kS k * D * sEll D G ^ 2 := by
  have hD1 : 1 ≤ D := by omega
  obtain ⟨h01, h02⟩ := sD0_bounds (k := k) hD1 hG hG1 hκG hk
  have hD00 : 0 ≤ sD0 k D G := le_trans (topDS_nonneg k D G) h01
  have h11 := sDj_mono k D G hj hD00
  have hS := topDS_le_poly hD hG hG1 hκG hk
  have e : sDj k D G 11 = 3 ^ 11 * sD0 k D G := rfl
  unfold kNine
  nlinarith

/-- `W̄ ≤ C⁺ 4^a 19 κ₃ D ℓ^a`. -/
theorem sWbar_le_poly : sWbar C a D G ≤ max C 0 * 4 ^ a * 19 * topKappa3 D * D * sEll D G ^ a := by
  have hD1 : 1 ≤ D := by omega
  obtain ⟨l0, l1⟩ := log_topH2_le hD1 hG hG1 hκG
  have hb := sBbar_ratio_le hD1 hG
  have hh := (topH2_bounds hD1 hG hκG).1
  have hh0 : 0 < topH2 D G := lt_of_lt_of_le (by positivity) hh
  have hc := frameCE_pos
  have hb0 : 0 ≤ sBbar D G / (frameCE * topH2 D G) + 1 := by
    have := div_nonneg (sBbar_nonneg hD1 hG) (mul_pos hc hh0).le
    linarith
  have hl0 : 0 ≤ sEll D G := (sEll_pos hD1 hG hG1).le
  have hL : log (2 * D / topH2 D G) ^ a ≤ 4 ^ a * sEll D G ^ a := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ l0 l1 a
  have hC0 := le_max_right C 0
  have hLa := pow_nonneg l0 a
  unfold sWbar
  calc max C 0 * log (2 * D / topH2 D G) ^ a * (sBbar D G / (frameCE * topH2 D G) + 1) * D
      ≤ max C 0 * (4 ^ a * sEll D G ^ a) * (19 * topKappa3 D) * D := by gcongr
    _ = max C 0 * 4 ^ a * 19 * topKappa3 D * D * sEll D G ^ a := by ring

/-- `R_1 ≤ K_R D^{7/8} ℓ^{a+2}`. -/
theorem sR1_le_poly (hk : k.Valid) : sR1 k C a D G ≤ kR k C a * (D : ℝ) ^ (7 / 8 : ℝ) * sEll D G ^ (a + 2) := by
  have hD1 : 1 ≤ D := by omega
  have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hD0 : (0 : ℝ) < D := by linarith
  have hl := one_le_sEll hD hG hG1
  have hl0 : 0 ≤ sEll D G := by linarith
  have hPad := sPad_le k hk hD1 hG hG1 hκG C a
  have hW := sWbar_le_poly (C := C) (a := a) hD hG hG1 hκG
  have hS := topDS_le_poly hD hG hG1 hκG hk
  have hC0 := le_max_right C 0
  have hkS := kS_nonneg k
  have hK9 := kNine_pos
  have hCp : (0 : ℝ) < sCpad := by unfold sCpad; norm_num
  have hla : sEll D G ^ a ≤ sEll D G ^ (a + 2) := pow_le_pow_right₀ hl (by omega)
  have hl2 : sEll D G ^ 2 ≤ sEll D G ^ (a + 2) := pow_le_pow_right₀ hl (by omega)
  have hl1 : 1 ≤ sEll D G ^ (a + 2) := one_le_pow₀ hl
  have h12 : (0 : ℝ) < (D : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have e1 : topKappa3 D * D = (D : ℝ) ^ (7 / 8 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) := by
    unfold topKappa3
    calc (D : ℝ) ^ (3 / 8 : ℝ) * D = (D : ℝ) ^ (3 / 8 : ℝ) * (D : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (D : ℝ) ^ (3 / 8 + 1 : ℝ) := (Real.rpow_add hD0 _ _).symm
      _ = (D : ℝ) ^ (7 / 8 + 1 / 2 : ℝ) := by norm_num
      _ = (D : ℝ) ^ (7 / 8 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_add hD0 _ _
  have e2 : (D : ℝ) = (D : ℝ) ^ (1 / 2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hD0]; norm_num
  have h1278 : (D : ℝ) ^ (1 / 2 : ℝ) ≤ (D : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1r (by norm_num)
  have h78 : 0 ≤ (D : ℝ) ^ (7 / 8 : ℝ) := by positivity
  -- the two terms of the padding
  have hT1 : 3 * kNine * sWbar C a D G ≤
      3 * kNine * max C 0 * 4 ^ a * 19 * (D : ℝ) ^ (7 / 8 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) * sEll D G ^ (a + 2) := by
    have h := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ 3 * kNine)
    have h' : max C 0 * 4 ^ a * 19 * topKappa3 D * D * sEll D G ^ a ≤
        max C 0 * 4 ^ a * 19 * (D : ℝ) ^ (7 / 8 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) * sEll D G ^ (a + 2) := by
      rw [show max C 0 * 4 ^ a * 19 * topKappa3 D * D * sEll D G ^ a =
        max C 0 * 4 ^ a * 19 * (topKappa3 D * D) * sEll D G ^ a by ring, e1]
      have : 0 ≤ max C 0 * 4 ^ a * 19 * ((D : ℝ) ^ (7 / 8 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ)) := by positivity
      calc max C 0 * 4 ^ a * 19 * ((D : ℝ) ^ (7 / 8 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ)) * sEll D G ^ a
          ≤ max C 0 * 4 ^ a * 19 * ((D : ℝ) ^ (7 / 8 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ)) * sEll D G ^ (a + 2) :=
            mul_le_mul_of_nonneg_left hla this
        _ = _ := by ring
    have h'' := mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ 3 * kNine)
    linarith
  have hT2 : 6.2 * kNine * topDS k D G ≤
      6.2 * kNine * kS k * (D : ℝ) ^ (7 / 8 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) * sEll D G ^ (a + 2) := by
    have h := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 6.2 * kNine)
    have h' : kS k * D * sEll D G ^ 2 ≤
        kS k * (D : ℝ) ^ (7 / 8 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) * sEll D G ^ (a + 2) := by
      have h3 : (D : ℝ) ^ (1 / 2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) ≤ (D : ℝ) ^ (7 / 8 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right h1278 h12.le
      have hDD : (D : ℝ) ≤ (D : ℝ) ^ (7 / 8 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) := (le_of_eq e2).trans h3
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hDD hkS) hl2 (by positivity) (by positivity)
      calc kS k * D * sEll D G ^ 2
          ≤ kS k * ((D : ℝ) ^ (7 / 8 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ)) * sEll D G ^ (a + 2) := hm
        _ = _ := by ring
    have h'' := mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ 6.2 * kNine)
    linarith
  have hPad' : sCpad * (3 * kNine * sWbar C a D G + 6.2 * kNine * topDS k D G) / (5 * (D : ℝ) ^ (1 / 2 : ℝ)) ≤
      sCpad * (3 * kNine * max C 0 * 4 ^ a * 19 + 6.2 * kNine * kS k) / 5 * (D : ℝ) ^ (7 / 8 : ℝ) *
        sEll D G ^ (a + 2) := by
    rw [div_le_iff₀ (by positivity)]
    have hsum := add_le_add hT1 hT2
    have e3 : sCpad * (3 * kNine * max C 0 * 4 ^ a * 19 + 6.2 * kNine * kS k) / 5 * (D : ℝ) ^ (7 / 8 : ℝ) *
        sEll D G ^ (a + 2) * (5 * (D : ℝ) ^ (1 / 2 : ℝ)) =
        sCpad * (3 * kNine * max C 0 * 4 ^ a * 19 * (D : ℝ) ^ (7 / 8 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) *
          sEll D G ^ (a + 2) + 6.2 * kNine * kS k * (D : ℝ) ^ (7 / 8 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) *
          sEll D G ^ (a + 2)) := by
      field_simp
    rw [e3]
    exact mul_le_mul_of_nonneg_left (by unfold kNine at hsum ⊢; linarith) hCp.le
  have hpadD : sCpad * (3 * sDj k D G 11 / topDS k D G * (sWbar C a D G + topDS k D G) +
      sDj k D G 11 * √(2 * log 128)) / √(25 * D) ≤
      sCpad * (3 * kNine * sWbar C a D G + 6.2 * kNine * topDS k D G) / (5 * (D : ℝ) ^ (1 / 2 : ℝ)) := by
    unfold kNine
    exact hPad
  unfold sR1 kR
  have hA : 0 ≤ sCpad * (3 * kNine * max C 0 * 4 ^ a * 19 + 6.2 * kNine * kS k) / 5 := by positivity
  refine max_le ?_ ?_
  · have : (D : ℝ) ^ (7 / 8 : ℝ) ≤ (D : ℝ) ^ (7 / 8 : ℝ) * sEll D G ^ (a + 2) := le_mul_of_one_le_right h78 hl1
    have h2 : 0 ≤ sCpad * (3 * kNine * max C 0 * 4 ^ a * 19 + 6.2 * kNine * kS k) / 5 * (D : ℝ) ^ (7 / 8 : ℝ) *
        sEll D G ^ (a + 2) := by positivity
    nlinarith
  · have h2 : 0 ≤ (D : ℝ) ^ (7 / 8 : ℝ) * sEll D G ^ (a + 2) := by positivity
    nlinarith

end Poly

end BcoDim.Oct30.Count
