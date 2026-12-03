/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSNum
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the depths and the padding of the inner octaves

The depth `D⋆` of the second frame in powers of `ℓ = log(2D/G)` (`sEll`), the
depths `D_j = 3^j D_0` of the inner octaves, `D_0 = 1.01 D⋆ + C_w` (`sD0`, `sDj`), and the padding `R_1` (`sR1`),
chosen so that the padding condition of (F4) holds at every inner octave.

* `topDS_le`: `D⋆² ≤ 2 C_F D² (A_k ℓ)³` with `A_k = m (log(25 (C_hor⁺ + 3))/log 2 + 37)` (`kA`), for `D ≥ 1`,
  `0 < G ≤ 1` and `κ₂ G ≤ 1`; `le_topDS`: `D ≤ D⋆`.
-/

open Real

namespace BcoDim.Oct30.Count

open Anchor

variable {D : ℕ}

/-- `ℓ = log(2D/G)`. -/
noncomputable def sEll (D : ℕ) (G : ℝ) : ℝ := log (2 * D / G)

/-- The constant `A_k = m (log(25 (C_hor⁺ + 3))/log 2 + 37)` of `L_P ≤ A_k ℓ`. -/
noncomputable def kA (k : LGConst) : ℝ := k.m * (log (25 * (max k.Chor 0 + 3)) / log 2 + 37)

lemma frameCE_bounds : 10.6 ≤ frameCE ∧ frameCE ≤ 10.61 := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  unfold frameCE
  constructor <;> nlinarith

lemma ceil_le_max_add_one (x : ℝ) : (⌈x⌉₊ : ℝ) ≤ max x 0 + 1 := by
  have h1 : (⌈x⌉₊ : ℝ) ≤ ⌈max x 0⌉₊ := by exact_mod_cast Nat.ceil_mono (le_max_left x 0)
  exact h1.trans (Nat.ceil_lt_add_one (le_max_right x 0)).le

section Ell

variable {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1)
include hD hG hG1

lemma two_le_two_D_div : 2 ≤ 2 * (D : ℝ) / G := by
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  rw [le_div_iff₀ hG]
  nlinarith

lemma log_two_le_sEll : log 2 ≤ sEll D G :=
  Real.log_le_log (by norm_num) (two_le_two_D_div hD hG hG1)

lemma sEll_pos : 0 < sEll D G :=
  lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_two_le_sEll hD hG hG1)

lemma log_D_le_sEll : log D ≤ sEll D G := by
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  refine Real.log_le_log (by linarith) ?_
  rw [le_div_iff₀ hG]
  nlinarith

omit hG1 in
lemma log_inv_G_le_sEll : log (1 / G) ≤ sEll D G := by
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  refine Real.log_le_log (by positivity) ?_
  rw [div_le_div_iff_of_pos_right hG]
  linarith

omit hG1 in
/-- `G/5 ≤ h₂ ≤ 1` when `κ₂ G ≤ 1`. -/
lemma topH2_bounds (hκG : topKappa2 D * G ≤ 1) : G / 5 ≤ topH2 D G ∧ topH2 D G ≤ 1 := by
  obtain ⟨hc1, hc2⟩ := frameCE_bounds
  have hκ : 1 ≤ topKappa2 D := by
    unfold topKappa2
    exact Real.one_le_rpow (by exact_mod_cast hD) (by norm_num)
  unfold topH2
  constructor
  · rw [le_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_le_one (by linarith)]
    nlinarith

/-- `0 ≤ log(2D/h₂) ≤ 4 ℓ`. -/
lemma log_topH2_le (hκG : topKappa2 D * G ≤ 1) :
    0 ≤ log (2 * D / topH2 D G) ∧ log (2 * D / topH2 D G) ≤ 4 * sEll D G := by
  obtain ⟨h1, h2⟩ := topH2_bounds hD hG hκG
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hh0 : 0 < topH2 D G := lt_of_lt_of_le (by positivity) h1
  constructor
  · refine Real.log_nonneg ?_
    rw [le_div_iff₀ hh0]
    linarith
  · have e1 : 2 * (D : ℝ) / topH2 D G ≤ 5 * (2 * D / G) := by
      rw [div_le_iff₀ hh0]
      have e : 5 * (2 * (D : ℝ) / G) * (G / 5) = 2 * D := by field_simp
      calc 2 * (D : ℝ) = 5 * (2 * D / G) * (G / 5) := e.symm
        _ ≤ 5 * (2 * D / G) * topH2 D G := mul_le_mul_of_nonneg_left h1 (by positivity)
    have e2 : log (2 * (D : ℝ) / topH2 D G) ≤ log 5 + sEll D G := by
      rw [sEll, ← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) e1
    have hl5 : log 5 ≤ 3 * log 2 := by
      rw [← Real.log_rpow (by norm_num)]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have := log_two_le_sEll hD hG hG1
    have := Real.log_two_gt_d9
    linarith

/-- The horizon of the second anchor: `T ≤ C_hor⁺ · 25 D³ (4ℓ)⁸/G² + 1`. -/
lemma anchorHorizon_le (k : LGConst) (hκG : topKappa2 D * G ≤ 1) :
    (anchorHorizon k D (topH2 D G) : ℝ) ≤
      max k.Chor 0 * (25 * (D : ℝ) ^ 3 * (4 * sEll D G) ^ 8 / G ^ 2) + 1 := by
  obtain ⟨h1, h2⟩ := topH2_bounds hD hG hκG
  obtain ⟨l0, l1⟩ := log_topH2_le hD hG hG1 hκG
  have hh0 : 0 < topH2 D G := lt_of_lt_of_le (by positivity) h1
  have hc := ceil_le_max_add_one (k.Chor * (D : ℝ) ^ 3 * log (2 * D / topH2 D G) ^ 8 / topH2 D G ^ 2)
  unfold anchorHorizon
  refine hc.trans (add_le_add ?_ le_rfl)
  have hx : 0 ≤ (D : ℝ) ^ 3 * log (2 * D / topH2 D G) ^ 8 / topH2 D G ^ 2 := by positivity
  have hb : (D : ℝ) ^ 3 * log (2 * D / topH2 D G) ^ 8 / topH2 D G ^ 2 ≤
      25 * (D : ℝ) ^ 3 * (4 * sEll D G) ^ 8 / G ^ 2 := by
    have hp : log (2 * D / topH2 D G) ^ 8 ≤ (4 * sEll D G) ^ 8 := pow_le_pow_left₀ l0 l1 8
    have hq : 1 / topH2 D G ^ 2 ≤ 25 / G ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (D : ℝ) ^ 3 * log (2 * D / topH2 D G) ^ 8 / topH2 D G ^ 2
        = (D : ℝ) ^ 3 * log (2 * D / topH2 D G) ^ 8 * (1 / topH2 D G ^ 2) := by ring
      _ ≤ (D : ℝ) ^ 3 * (4 * sEll D G) ^ 8 * (25 / G ^ 2) := by gcongr
      _ = 25 * (D : ℝ) ^ 3 * (4 * sEll D G) ^ 8 / G ^ 2 := by ring
  rcases le_total k.Chor 0 with hC | hC
  · rw [max_eq_right hC]
    have : k.Chor * (D : ℝ) ^ 3 * log (2 * D / topH2 D G) ^ 8 / topH2 D G ^ 2 ≤ 0 := by
      have : k.Chor * ((D : ℝ) ^ 3 * log (2 * D / topH2 D G) ^ 8 / topH2 D G ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC hx
      calc _ = k.Chor * ((D : ℝ) ^ 3 * log (2 * D / topH2 D G) ^ 8 / topH2 D G ^ 2) := by ring
        _ ≤ 0 := this
    rw [max_eq_right this]
    simp
  · rw [max_eq_left hC]
    have e : k.Chor * (D : ℝ) ^ 3 * log (2 * D / topH2 D G) ^ 8 / topH2 D G ^ 2 =
        k.Chor * ((D : ℝ) ^ 3 * log (2 * D / topH2 D G) ^ 8 / topH2 D G ^ 2) := by ring
    rw [e]
    exact max_le (mul_le_mul_of_nonneg_left hb hC) (by positivity)

/-- `1 ≤ L_P ≤ A_k ℓ` for the second anchor. -/
lemma topLP_bounds (k : LGConst) (hk : k.Valid) (hκG : topKappa2 D * G ≤ 1) :
    1 ≤ (anchorPar k D (anchorHorizon k D (topH2 D G))).LP ∧
      (anchorPar k D (anchorHorizon k D (topH2 D G))).LP ≤ kA k * sEll D G := by
  set T := anchorHorizon k D (topH2 D G)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hm : (6 : ℝ) ≤ k.m := by exact_mod_cast hk.R3
  have hsq : √(D : ℝ) ≤ D := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hLP : (anchorPar k D T).LP = k.m * log (max (max 2 (T : ℝ)) (max (D : ℝ) √(D : ℝ))) := by
    show log ((max (max 2 (T : ℝ)) (max (D : ℝ) √(D : ℝ))) ^ k.m) = _
    rw [Real.log_pow]
  set Mx := max (max 2 (T : ℝ)) (max (D : ℝ) √(D : ℝ)) with hMx
  have h2 : 2 ≤ Mx := le_trans (le_max_left _ _) (le_max_left _ _)
  have hl2 := Real.log_two_gt_d9
  have hlM : log 2 ≤ log Mx := Real.log_le_log (by norm_num) h2
  rw [hLP]
  constructor
  · nlinarith
  -- `M ≤ 2 + T + D ≤ (C_hor⁺ + 3) P₀`
  have hT := anchorHorizon_le hD hG hG1 k hκG
  set ℓ := sEll D G with hℓ
  have hℓ2 := log_two_le_sEll hD hG hG1
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by linarith) hℓ2
  set P0 := 25 * (D : ℝ) ^ 3 * (4 * ℓ) ^ 8 / G ^ 2 with hP0
  have h4ℓ : 1 ≤ 4 * ℓ := by linarith
  have hP0D : 4 * (D : ℝ) ≤ P0 := by
    have a1 : (D : ℝ) ≤ D ^ 3 := le_self_pow₀ hD1 (by norm_num)
    have a2 : 1 ≤ (4 * ℓ) ^ 8 := one_le_pow₀ h4ℓ
    have a3 : 1 ≤ 1 / G ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have : 25 * (D : ℝ) * 1 * 1 ≤ 25 * (D : ℝ) ^ 3 * (4 * ℓ) ^ 8 * (1 / G ^ 2) := by gcongr
    calc 4 * (D : ℝ) ≤ 25 * D * 1 * 1 := by nlinarith
      _ ≤ 25 * (D : ℝ) ^ 3 * (4 * ℓ) ^ 8 * (1 / G ^ 2) := this
      _ = P0 := by rw [hP0]; ring
  have hMle : Mx ≤ (max k.Chor 0 + 3) * P0 := by
    have hC0 : 0 ≤ max k.Chor 0 := le_max_right _ _
    have hT' : (T : ℝ) ≤ max k.Chor 0 * P0 + 1 := hT
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> nlinarith
  have hP0pos : 0 < P0 := lt_of_lt_of_le (by linarith) hP0D
  have hlogM : log Mx ≤ log (25 * (max k.Chor 0 + 3)) + 37 * ℓ := by
    have hC3 : 0 < max k.Chor 0 + 3 := by have := le_max_right k.Chor 0; linarith
    refine (Real.log_le_log (by linarith) hMle).trans ?_
    rw [Real.log_mul hC3.ne' hP0pos.ne']
    have eP : log P0 = log 25 + 3 * log D + 8 * log (4 * ℓ) + 2 * log (1 / G) := by
      rw [hP0, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, one_div,
        Real.log_inv]
      push_cast
      ring
    rw [eP, Real.log_mul (by norm_num) hC3.ne']
    have b1 := log_D_le_sEll hD hG hG1
    have b2 := log_inv_G_le_sEll hD hG
    have b3 : log (4 * ℓ) ≤ 4 * ℓ := Real.log_le_self (by linarith)
    linarith
  have hk0 : 0 ≤ log (25 * (max k.Chor 0 + 3)) := by
    refine Real.log_nonneg ?_
    have := le_max_right k.Chor 0
    linarith
  have hlog2 : 0 < log 2 := by linarith
  have hc : log (25 * (max k.Chor 0 + 3)) ≤ log (25 * (max k.Chor 0 + 3)) / log 2 * ℓ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hℓ2 hk0
  unfold kA
  calc k.m * log Mx ≤ k.m * (log (25 * (max k.Chor 0 + 3)) + 37 * ℓ) :=
        mul_le_mul_of_nonneg_left hlogM (by linarith)
    _ ≤ k.m * (log (25 * (max k.Chor 0 + 3)) / log 2 * ℓ + 37 * ℓ) := by gcongr
    _ = k.m * (log (25 * (max k.Chor 0 + 3)) / log 2 + 37) * ℓ := by ring

/-- `D ≤ D⋆` and `D⋆² ≤ 2 C_F D² (A_k ℓ)³`. -/
theorem topDS_bounds (k : LGConst) (hk : k.Valid) (hκG : topKappa2 D * G ≤ 1) :
    (D : ℝ) ≤ topDS k D G ∧ topDS k D G ^ 2 ≤ 2 * k.CF * (D : ℝ) ^ 2 * (kA k * sEll D G) ^ 3 := by
  obtain ⟨hL1, hL2⟩ := topLP_bounds hD hG hG1 k hk hκG
  set LP := (anchorPar k D (anchorHorizon k D (topH2 D G))).LP with hLP
  have hCF : 1 ≤ k.CF := hk.pos.2.2
  have hsq : topDS k D G ^ 2 = 2 * (k.CF * (D : ℝ) ^ 2 * LP ^ 3) := by
    unfold topDS
    show √(2 * (k.CF * (D : ℝ) ^ 2 * LP ^ 3)) ^ 2 = _
    rw [Real.sq_sqrt (by positivity)]
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  constructor
  · have h1 : (D : ℝ) ^ 2 ≤ topDS k D G ^ 2 := by
      rw [hsq]
      have : 1 ≤ LP ^ 3 := one_le_pow₀ hL1
      nlinarith [sq_nonneg (D : ℝ), mul_le_mul_of_nonneg_left this (sq_nonneg (D : ℝ))]
    exact (pow_le_pow_iff_left₀ hD0 (topDS_nonneg k D G) two_ne_zero).1 h1
  · rw [hsq]
    have h3 : LP ^ 3 ≤ (kA k * sEll D G) ^ 3 := pow_le_pow_left₀ (by linarith) hL2 3
    have : k.CF * (D : ℝ) ^ 2 * LP ^ 3 ≤ k.CF * (D : ℝ) ^ 2 * (kA k * sEll D G) ^ 3 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith

end Ell

/-! ### The depths and the padding -/

/-- `D_0 = 1.01 D⋆ + C_w`. -/
noncomputable def sD0 (k : LGConst) (D : ℕ) (G : ℝ) : ℝ := 1.01 * topDS k D G + hingeCw (topKappa2 D) G D

/-- `D_j = 3^j D_0`. -/
noncomputable def sDj (k : LGConst) (D : ℕ) (G : ℝ) (j : ℕ) : ℝ := 3 ^ j * sD0 k D G

/-- The largest band of the far bodies, `b̄ = 6.5 h₁ + 1.2 G'_0 + 2 κ₃ G'_0/c_ψ`. -/
noncomputable def sBbar (D : ℕ) (G : ℝ) : ℝ :=
  6.5 * topH1 D G + 1.2 * sGj D G 0 + 2 * topKappa3 D * (sGj D G 0 / sC)

/-- The width bound of Lemma 4.8 of the paper at the band `b̄`: `W̄ = C⁺ log^a(2D/h₂) (b̄/(c_E h₂) + 1) D`. -/
noncomputable def sWbar (C : ℝ) (a : ℕ) (D : ℕ) (G : ℝ) : ℝ :=
  max C 0 * log (2 * D / topH2 D G) ^ a * (sBbar D G / (frameCE * topH2 D G) + 1) * D

/-- The padding constant of the inner octaves, `C_pad = 1124 ≥ 160 √5 π`. -/
def sCpad : ℝ := 1124

/-- The padding of the inner octaves,
`R_1 = max(D^{7/8}, C_pad (3 D_{11}/D⋆ (W̄ + D⋆) + D_{11} (2 log 128)^{1/2})/(25 D)^{1/2})`. -/
noncomputable def sR1 (k : LGConst) (C : ℝ) (a : ℕ) (D : ℕ) (G : ℝ) : ℝ :=
  max ((D : ℝ) ^ (7 / 8 : ℝ))
    (sCpad * (3 * sDj k D G 11 / topDS k D G * (sWbar C a D G + topDS k D G) +
      sDj k D G 11 * √(2 * log 128)) / √(25 * D))

lemma sDj_mono (k : LGConst) (D : ℕ) (G : ℝ) {i j : ℕ} (hij : i ≤ j) (h0 : 0 ≤ sD0 k D G) :
    sDj k D G i ≤ sDj k D G j := by
  unfold sDj
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) h0

section Pad

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1)
  (hκG : topKappa2 D * G ≤ 1)
include hD hG hG1 hκG

omit hG hG1 in
lemma hingeCw_le : hingeCw (topKappa2 D) G D ≤ 12 * D := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hsq : √(D : ℝ) ≤ D := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  unfold hingeCw
  refine max_le (by linarith) ?_
  have h := mul_le_mul_of_nonneg_right hκG (Real.sqrt_nonneg (D : ℝ))
  nlinarith

/-- `D⋆ ≤ D_0 ≤ 13.01 D⋆`. -/
lemma sD0_bounds (hk : k.Valid) : topDS k D G ≤ sD0 k D G ∧ sD0 k D G ≤ 13.01 * topDS k D G := by
  have h1 := (topDS_bounds hD hG hG1 k hk hκG).1
  have h2 := hingeCw_le hD hκG
  have h3 := hingeCw_pos (topKappa2 D) G D
  have h0 := topDS_nonneg k D G
  unfold sD0
  constructor <;> linarith

/-- **(F4) at every inner octave.** For `j ≤ 11`, a band `b ≤ b̄` and `C₀ ≥ 25`, a set of Gaussian width at most
`3 D_j/D⋆ (W(b) + D⋆)` meets the padding condition at `R_1`. -/
theorem sR1_padding (hk : k.Valid) {j : ℕ} (hj : j ≤ 11) {b C0 w : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ sBbar D G)
    (hC0 : 25 ≤ C0)
    (hw : w ≤ 3 * sDj k D G j / topDS k D G *
      (C * log (2 * D / topH2 D G) ^ a * (b / (frameCE * topH2 D G) + 1) * D + topDS k D G)) :
    sCpad * (w + sDj k D G j * √(2 * log 128)) / √(C0 * D) ≤ sR1 k C a D G := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDS := (topDS_bounds hD hG hG1 k hk hκG).1
  have hDS0 : 0 < topDS k D G := lt_of_lt_of_le (by linarith) hDS
  obtain ⟨h01, h02⟩ := sD0_bounds hD hG hG1 hκG hk
  have hD00 : 0 ≤ sD0 k D G := by linarith
  have hj11 := sDj_mono k D G hj hD00
  have hj0 : 0 ≤ sDj k D G j := by unfold sDj; positivity
  obtain ⟨l0, -⟩ := log_topH2_le hD hG hG1 hκG
  obtain ⟨hh1, -⟩ := topH2_bounds hD hG hκG
  have hh0 : 0 < topH2 D G := lt_of_lt_of_le (by positivity) hh1
  have hc := frameCE_pos
  -- `W(b) ≤ W̄`
  have hB : 0 ≤ sBbar D G := by
    unfold sBbar sGj
    have := topH1_nonneg (D := D) hG
    have := topKappa3_pos hD
    have := sC_pos
    have := topKappa2_nonneg (D := D)
    positivity
  have hL : 0 ≤ log (2 * D / topH2 D G) ^ a := pow_nonneg l0 a
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hβ : 0 ≤ b / (frameCE * topH2 D G) + 1 := by
    have := div_nonneg hb0 (mul_pos hc hh0).le
    linarith
  have hβ' : b / (frameCE * topH2 D G) + 1 ≤ sBbar D G / (frameCE * topH2 D G) + 1 := by
    have := div_le_div_of_nonneg_right hb (mul_pos hc hh0).le
    linarith
  have hW : C * log (2 * D / topH2 D G) ^ a * (b / (frameCE * topH2 D G) + 1) * D ≤ sWbar C a D G := by
    unfold sWbar
    have e1 : C * log (2 * D / topH2 D G) ^ a * (b / (frameCE * topH2 D G) + 1) * D ≤
        max C 0 * log (2 * D / topH2 D G) ^ a * (b / (frameCE * topH2 D G) + 1) * D := by
      have := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg (mul_nonneg hL hβ) hD0)
      calc _ = C * (log (2 * D / topH2 D G) ^ a * (b / (frameCE * topH2 D G) + 1) * D) := by ring
        _ ≤ max C 0 * (log (2 * D / topH2 D G) ^ a * (b / (frameCE * topH2 D G) + 1) * D) := this
        _ = _ := by ring
    have e2 : max C 0 * log (2 * D / topH2 D G) ^ a * (b / (frameCE * topH2 D G) + 1) * D ≤
        max C 0 * log (2 * D / topH2 D G) ^ a * (sBbar D G / (frameCE * topH2 D G) + 1) * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ' (mul_nonneg (le_max_right _ _) hL)) hD0
    exact e1.trans e2
  have hWb0 : 0 ≤ sWbar C a D G + topDS k D G := by
    have hβ0 : 0 ≤ sBbar D G / (frameCE * topH2 D G) + 1 := by
      have := div_nonneg hB (mul_pos hc hh0).le
      linarith
    have : 0 ≤ sWbar C a D G :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) hL) hβ0) hD0
    linarith
  -- the width term at `j` against the width term at `11`
  have hX : 3 * sDj k D G j / topDS k D G *
      (C * log (2 * D / topH2 D G) ^ a * (b / (frameCE * topH2 D G) + 1) * D + topDS k D G) ≤
      3 * sDj k D G 11 / topDS k D G * (sWbar C a D G + topDS k D G) := by
    calc 3 * sDj k D G j / topDS k D G *
          (C * log (2 * D / topH2 D G) ^ a * (b / (frameCE * topH2 D G) + 1) * D + topDS k D G)
        ≤ 3 * sDj k D G j / topDS k D G * (sWbar C a D G + topDS k D G) := by
          gcongr
      _ ≤ 3 * sDj k D G 11 / topDS k D G * (sWbar C a D G + topDS k D G) := by gcongr
  have hnum : w + sDj k D G j * √(2 * log 128) ≤
      3 * sDj k D G 11 / topDS k D G * (sWbar C a D G + topDS k D G) + sDj k D G 11 * √(2 * log 128) := by
    have := mul_le_mul_of_nonneg_right hj11 (Real.sqrt_nonneg (2 * log 128))
    linarith
  have hnum0 : 0 ≤ 3 * sDj k D G 11 / topDS k D G * (sWbar C a D G + topDS k D G) +
      sDj k D G 11 * √(2 * log 128) := by
    have : 0 ≤ sDj k D G 11 := by unfold sDj; positivity
    positivity
  have hsq : √(25 * (D : ℝ)) ≤ √(C0 * D) := Real.sqrt_le_sqrt (by nlinarith)
  have hsq0 : 0 < √(25 * (D : ℝ)) := Real.sqrt_pos.2 (by positivity)
  refine le_trans ?_ (le_max_right _ _)
  have hCp : (0 : ℝ) ≤ sCpad := by unfold sCpad; norm_num
  calc sCpad * (w + sDj k D G j * √(2 * log 128)) / √(C0 * D)
      ≤ sCpad * (3 * sDj k D G 11 / topDS k D G * (sWbar C a D G + topDS k D G) +
          sDj k D G 11 * √(2 * log 128)) / √(C0 * D) := by gcongr
    _ ≤ sCpad * (3 * sDj k D G 11 / topDS k D G * (sWbar C a D G + topDS k D G) +
          sDj k D G 11 * √(2 * log 128)) / √(25 * D) := by gcongr

end Pad

end BcoDim.Oct30.Count
