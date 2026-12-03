/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSDepth

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the depths and the padding for `D` large

In the range `exp(-D^{c₁}) ≤ G`, `κ₂ G < D^{-7/16}` of Case S with
`c₁ = 1/(400 (a + 1))` (`sC1`): `ℓ = log(2D/G) ≤ (2/c₁ + 1) D^{c₁}` (`sEll_le_rpow`), and from a dimension that
depends on the constants alone, `R_1 ≤ D_0/100` and `D_{11} ≤ D^{17/16}` (`caseSDepth_asymp`).
-/

open Real

namespace BcoDim.Oct30.Count

open Anchor

variable {D : ℕ}

/-- `c₁ = 1/(400 (a + 1))`. -/
noncomputable def sC1 (a : ℕ) : ℝ := 1 / (400 * (a + 1))

lemma sC1_pos (a : ℕ) : 0 < sC1 a := by unfold sC1; positivity

lemma sC1_le (a : ℕ) : sC1 a ≤ 1 / 400 := by
  unfold sC1
  have : (1 : ℝ) ≤ a + 1 := by have := Nat.cast_nonneg (α := ℝ) a; linarith
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma mul_sC1_le (a : ℕ) : a * sC1 a ≤ 1 / 400 := by
  unfold sC1
  have h : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- `K D^e ≤ D^f` from a dimension on, for `e < f`. -/
lemma eventually_mul_rpow_le (K : ℝ) {e f : ℝ} (hef : e < f) :
    ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → K * (D : ℝ) ^ e ≤ (D : ℝ) ^ f := by
  set K' := max K 1 with hK'
  refine ⟨⌈K' ^ (1 / (f - e))⌉₊ + 1, fun D hD => ?_⟩
  have hfe : 0 < f - e := sub_pos.2 hef
  have hK1 : 1 ≤ K' := le_max_right _ _
  have hD1 : K' ^ (1 / (f - e)) ≤ D := by
    have h1 := Nat.le_ceil (K' ^ (1 / (f - e)))
    have h2 : ((⌈K' ^ (1 / (f - e))⌉₊ + 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast hD
    push_cast at h2
    linarith
  have hDpos : 0 < (D : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hD1
  have hpow : K' ≤ (D : ℝ) ^ (f - e) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hD1 hfe.le
    rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hfe.ne', Real.rpow_one] at h
  have hDe : 0 ≤ (D : ℝ) ^ e := Real.rpow_nonneg hDpos.le e
  calc K * (D : ℝ) ^ e ≤ K' * (D : ℝ) ^ e := mul_le_mul_of_nonneg_right (le_max_left _ _) hDe
    _ ≤ (D : ℝ) ^ (f - e) * (D : ℝ) ^ e := mul_le_mul_of_nonneg_right hpow hDe
    _ = (D : ℝ) ^ f := by rw [← Real.rpow_add hDpos]; ring_nf

/-- `ℓ = log(2D/G) ≤ (2/c₁ + 1) D^{c₁}` when `exp(-D^{c₁}) ≤ G`, for `0 < c₁ ≤ 1`. -/
lemma sEll_le_rpow {c1 : ℝ} (hc1 : 0 < c1) (hc11 : c1 ≤ 1) (hD : 1 ≤ D) {G : ℝ} (hG : 0 < G)
    (hGe : exp (-(D : ℝ) ^ c1) ≤ G) : sEll D G ≤ (2 / c1 + 1) * (D : ℝ) ^ c1 := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h1 : log (2 * D) ≤ (2 * (D : ℝ)) ^ c1 / c1 := Real.log_le_rpow_div (by positivity) hc1
  have h2 : (2 * (D : ℝ)) ^ c1 ≤ 2 * (D : ℝ) ^ c1 := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have : (2 : ℝ) ^ c1 ≤ 2 := by
      calc (2 : ℝ) ^ c1 ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc11
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h3 : log (1 / G) ≤ (D : ℝ) ^ c1 := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log (Real.exp_pos _) hGe
    rw [Real.log_exp] at this
    linarith
  have e : sEll D G = log (2 * D) + log (1 / G) := by
    unfold sEll
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have h4 : (2 * (D : ℝ)) ^ c1 / c1 ≤ 2 * (D : ℝ) ^ c1 / c1 := div_le_div_of_nonneg_right h2 hc1.le
  have h5 : 2 * (D : ℝ) ^ c1 / c1 = 2 / c1 * (D : ℝ) ^ c1 := by ring
  rw [e]
  linarith

lemma kA_nonneg (k : LGConst) : 0 ≤ kA k := by
  unfold kA
  have h : 0 ≤ log (25 * (max k.Chor 0 + 3)) := by
    refine Real.log_nonneg ?_
    have := le_max_right k.Chor 0
    linarith
  have := Real.log_two_gt_d9
  have : 0 ≤ log (25 * (max k.Chor 0 + 3)) / log 2 := div_nonneg h (by linarith)
  positivity

lemma sqrt_two_log_128_le : √(2 * log 128) ≤ 3.2 := by
  have h : log 128 = 7 * log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
    norm_num
  have h2 := Real.log_two_lt_d9
  rw [Real.sqrt_le_left (by norm_num), h]
  nlinarith

lemma rpow_split {x : ℝ} (hx : 0 < x) (e : ℝ) :
    x ^ e * x ^ (3 / 8 : ℝ) * x = x ^ (7 / 8 + e) * x ^ (1 / 2 : ℝ) := by
  calc x ^ e * x ^ (3 / 8 : ℝ) * x = x ^ e * x ^ (3 / 8 : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (e + 3 / 8 + 1) := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    _ = x ^ (7 / 8 + e + 1 / 2) := by congr 1; ring
    _ = x ^ (7 / 8 + e) * x ^ (1 / 2 : ℝ) := by rw [Real.rpow_add hx]

/-- `b̄/(c_E h₂) + 1 ≤ 19 κ₃`: the largest band against the level of the second anchor. -/
lemma sBbar_ratio_le (hD : 1 ≤ D) {G : ℝ} (hG : 0 < G) :
    sBbar D G / (frameCE * topH2 D G) + 1 ≤ 19 * topKappa3 D := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hκκ2 : topKappa D ≤ topKappa2 D := by
    unfold topKappa topKappa2
    exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hκ0 : 0 ≤ topKappa D := by unfold topKappa; positivity
  have hκ3 : 1 ≤ topKappa3 D := by
    unfold topKappa3
    exact Real.one_le_rpow hD1 (by norm_num)
  have hκ20 : 0 < topKappa2 D := by unfold topKappa2; positivity
  set x := topKappa2 D * G with hx
  have hx0 : 0 < x := mul_pos hκ20 hG
  have hc := frameCE_pos
  obtain ⟨hs1, -⟩ := sC_bounds
  have hh : frameCE * topH2 D G = 5 / 2 * x := by
    unfold topH2
    rw [hx]
    field_simp
  have hh1 : topH1 D G ≤ x / 80 := by
    unfold topH1
    rw [hx]
    have := mul_le_mul_of_nonneg_right hκκ2 hG.le
    linarith
  have hG0 : sGj D G 0 = 29 * x := by unfold sGj; rw [hx]; ring
  have hq : 2 * topKappa3 D * (29 * x / sC) ≤ 2 * topKappa3 D * (29 * x / 10) := by
    gcongr
  have hB : sBbar D G ≤ 37.4 * x + 5.8 * (topKappa3 D * x) := by
    unfold sBbar
    rw [hG0]
    nlinarith
  rw [hh, div_add_one (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hκ3 hx0.le]

/-- `b̄ ≥ 0`. -/
lemma sBbar_nonneg (hD : 1 ≤ D) {G : ℝ} (hG : 0 < G) : 0 ≤ sBbar D G := by
  unfold sBbar sGj
  have := topH1_nonneg (D := D) hG
  have := topKappa3_pos hD
  have := sC_pos
  have := topKappa2_nonneg (D := D)
  positivity

/-- `W̄ ≥ 0`. -/
lemma sWbar_nonneg (hD : 1 ≤ D) {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) (hκG : topKappa2 D * G ≤ 1) (C : ℝ)
    (a : ℕ) : 0 ≤ sWbar C a D G := by
  obtain ⟨l0, -⟩ := log_topH2_le hD hG hG1 hκG
  have hh := (topH2_bounds hD hG hκG).1
  have hh0 : 0 < topH2 D G := lt_of_lt_of_le (by positivity) hh
  have hc := frameCE_pos
  have hb : 0 ≤ sBbar D G / (frameCE * topH2 D G) + 1 := by
    have := div_nonneg (sBbar_nonneg hD hG) (mul_pos hc hh0).le
    linarith
  unfold sWbar
  have := pow_nonneg l0 a
  have := le_max_right C 0
  positivity

/-- `W̄ ≤ C⁺ (4 K_ℓ)^a 19 D^{a c₁} D^{3/8} D` when `ℓ ≤ K_ℓ D^{c₁}`. -/
lemma sWbar_le (hD : 1 ≤ D) {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) (hκG : topKappa2 D * G ≤ 1) (C : ℝ) (a : ℕ)
    {c1 Kl : ℝ} (hKl : 0 ≤ Kl) (hl : sEll D G ≤ Kl * (D : ℝ) ^ c1) :
    sWbar C a D G ≤ max C 0 * (4 * Kl) ^ a * 19 * ((D : ℝ) ^ (a * c1) * (D : ℝ) ^ (3 / 8 : ℝ) * D) := by
  have hD0 : (0 : ℝ) < D := by have : (1 : ℝ) ≤ D := by exact_mod_cast hD
                               linarith
  obtain ⟨l0, l1⟩ := log_topH2_le hD hG hG1 hκG
  have hL : log (2 * D / topH2 D G) ^ a ≤ (4 * Kl) ^ a * (D : ℝ) ^ (a * c1) := by
    have h1 : log (2 * D / topH2 D G) ^ a ≤ (4 * (Kl * (D : ℝ) ^ c1)) ^ a :=
      pow_le_pow_left₀ l0 (by linarith) a
    have h3 : ((D : ℝ) ^ c1) ^ a = (D : ℝ) ^ (a * c1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
      congr 1
      ring
    have h2 : (4 * (Kl * (D : ℝ) ^ c1)) ^ a = (4 * Kl) ^ a * (D : ℝ) ^ (a * c1) := by
      rw [show 4 * (Kl * (D : ℝ) ^ c1) = 4 * Kl * (D : ℝ) ^ c1 by ring, mul_pow, h3]
    linarith
  have hb := sBbar_ratio_le hD hG
  have hh := (topH2_bounds hD hG hκG).1
  have hh0 : 0 < topH2 D G := lt_of_lt_of_le (by positivity) hh
  have hc := frameCE_pos
  have hb0 : 0 ≤ sBbar D G / (frameCE * topH2 D G) + 1 := by
    have := div_nonneg (sBbar_nonneg hD hG) (mul_pos hc hh0).le
    linarith
  have hκ3 : topKappa3 D = (D : ℝ) ^ (3 / 8 : ℝ) := rfl
  have hC0 := le_max_right C 0
  have hLa := pow_nonneg l0 a
  unfold sWbar
  calc max C 0 * log (2 * D / topH2 D G) ^ a * (sBbar D G / (frameCE * topH2 D G) + 1) * D
      ≤ max C 0 * ((4 * Kl) ^ a * (D : ℝ) ^ (a * c1)) * (19 * topKappa3 D) * D := by
        gcongr
    _ = max C 0 * (4 * Kl) ^ a * 19 * ((D : ℝ) ^ (a * c1) * (D : ℝ) ^ (3 / 8 : ℝ) * D) := by
        rw [hκ3]; ring

/-- `D⋆ ≤ K₅ D^{1 + 3c₁/2}` with `K₅² = 2 C_F A_k³ K_ℓ³`, when `ℓ ≤ K_ℓ D^{c₁}`. -/
lemma topDS_le_rpow (k : LGConst) (hk : k.Valid) (hD : 1 ≤ D) {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1)
    (hκG : topKappa2 D * G ≤ 1) {c1 Kl : ℝ} (hKl : 0 ≤ Kl) (hl : sEll D G ≤ Kl * (D : ℝ) ^ c1) :
    topDS k D G ≤ √(2 * k.CF * kA k ^ 3 * Kl ^ 3) * (D : ℝ) ^ (1 + 3 * c1 / 2) := by
  have hD0 : (0 : ℝ) < D := by have : (1 : ℝ) ≤ D := by exact_mod_cast hD
                               linarith
  have hl0 : 0 ≤ sEll D G := (sEll_pos hD hG hG1).le
  obtain ⟨-, hDS2⟩ := topDS_bounds hD hG hG1 k hk hκG
  have hCF : 1 ≤ k.CF := hk.pos.2.2
  have hkA := kA_nonneg k
  have e3 : ((D : ℝ) ^ c1) ^ 3 = ((D : ℝ) ^ (3 * c1 / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le, ← Real.rpow_mul hD0.le]
    congr 1
    push_cast
    ring
  have hsplit : (D : ℝ) ^ (1 + 3 * c1 / 2) = D * (D : ℝ) ^ (3 * c1 / 2) := by
    rw [Real.rpow_add hD0, Real.rpow_one]
  rw [hsplit]
  have hr : 0 ≤ √(2 * k.CF * kA k ^ 3 * Kl ^ 3) * (D * (D : ℝ) ^ (3 * c1 / 2)) := by positivity
  refine (pow_le_pow_iff_left₀ (topDS_nonneg k D G) hr two_ne_zero).1 ?_
  refine hDS2.trans ?_
  have hK5sq : √(2 * k.CF * kA k ^ 3 * Kl ^ 3) ^ 2 = 2 * k.CF * kA k ^ 3 * Kl ^ 3 :=
    Real.sq_sqrt (by positivity)
  have hDc : 0 ≤ (D : ℝ) ^ c1 := by positivity
  have hlc : (kA k * sEll D G) ^ 3 ≤ (kA k * (Kl * (D : ℝ) ^ c1)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hl hkA) 3
  calc 2 * k.CF * (D : ℝ) ^ 2 * (kA k * sEll D G) ^ 3
      ≤ 2 * k.CF * (D : ℝ) ^ 2 * (kA k * (Kl * (D : ℝ) ^ c1)) ^ 3 := by gcongr
    _ = 2 * k.CF * kA k ^ 3 * Kl ^ 3 * (D : ℝ) ^ 2 * ((D : ℝ) ^ c1) ^ 3 := by ring
    _ = (√(2 * k.CF * kA k ^ 3 * Kl ^ 3) * (D * (D : ℝ) ^ (3 * c1 / 2))) ^ 2 := by
        rw [e3, mul_pow, hK5sq]; ring

/-- The padding term against `D` and `D⋆`: with `K₉ = 3^{11}·13.01`,
`C_pad (3 D_{11}/D⋆ (W̄ + D⋆) + D_{11} (2 log 128)^{1/2})/(25 D)^{1/2} ≤ C_pad (3 K₉ W̄ + 6.2 K₉ D⋆)/(5 D^{1/2})`. -/
lemma sPad_le (k : LGConst) (hk : k.Valid) (hD : 1 ≤ D) {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1)
    (hκG : topKappa2 D * G ≤ 1) (C : ℝ) (a : ℕ) :
    sCpad * (3 * sDj k D G 11 / topDS k D G * (sWbar C a D G + topDS k D G) +
      sDj k D G 11 * √(2 * log 128)) / √(25 * D) ≤
      sCpad * (3 * (3 ^ 11 * 13.01) * sWbar C a D G + 6.2 * (3 ^ 11 * 13.01) * topDS k D G) /
        (5 * (D : ℝ) ^ (1 / 2 : ℝ)) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  obtain ⟨hDS1, -⟩ := topDS_bounds hD hG hG1 k hk hκG
  have hDS0 : 0 < topDS k D G := lt_of_lt_of_le hD0 hDS1
  obtain ⟨h01, h02⟩ := sD0_bounds (k := k) hD hG hG1 hκG hk
  have hD11 : sDj k D G 11 ≤ 3 ^ 11 * 13.01 * topDS k D G := by
    unfold sDj
    nlinarith
  have hWb0 := sWbar_nonneg hD hG hG1 hκG C a
  have hsq25 : √(25 * (D : ℝ)) = 5 * (D : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (D : ℝ),
      show √(25 : ℝ) = 5 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hr : sDj k D G 11 / topDS k D G ≤ 3 ^ 11 * 13.01 := by rw [div_le_iff₀ hDS0]; exact hD11
  have h1 : 3 * sDj k D G 11 / topDS k D G * (sWbar C a D G + topDS k D G) ≤
      3 * (3 ^ 11 * 13.01) * (sWbar C a D G + topDS k D G) := by
    rw [mul_div_assoc]
    gcongr
  have h2 : sDj k D G 11 * √(2 * log 128) ≤ 3 ^ 11 * 13.01 * topDS k D G * 3.2 :=
    mul_le_mul hD11 sqrt_two_log_128_le (Real.sqrt_nonneg _) (by positivity)
  have hCp0 : (0 : ℝ) ≤ sCpad := by unfold sCpad; norm_num
  rw [hsq25]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCp0) (by positivity)
  nlinarith

/-- **The depths and the padding for `D` large.** From a dimension that depends on `k`, `C` and `a` alone, in the
range `exp(-D^{c₁}) ≤ G`, `κ₂ G < D^{-7/16}` of Case S: `R_1 ≤ D_0/100` and `D_{11} ≤ D^{17/16}`. -/
theorem caseSDepth_asymp (k : LGConst) (hk : k.Valid) (C : ℝ) (a : ℕ) :
    ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, 0 < G → topKappa2 D * G < (D : ℝ) ^ (-(7 / 16 : ℝ)) →
      exp (-(D : ℝ) ^ sC1 a) ≤ G →
      sR1 k C a D G ≤ sD0 k D G / 100 ∧ sDj k D G 11 ≤ (D : ℝ) ^ (17 / 16 : ℝ) := by
  have hc10 : 0 < sC1 a := sC1_pos a
  have hc11 : sC1 a ≤ 1 / 400 := sC1_le a
  have hac : a * sC1 a ≤ 1 / 400 := mul_sC1_le a
  obtain ⟨Kl, hKl⟩ : ∃ Kl : ℝ, Kl = 2 / sC1 a + 1 := ⟨_, rfl⟩
  have hKl0 : 0 ≤ Kl := by rw [hKl]; positivity
  obtain ⟨K5, hK5⟩ : ∃ K5 : ℝ, K5 = √(2 * k.CF * kA k ^ 3 * Kl ^ 3) := ⟨_, rfl⟩
  have hK50 : 0 ≤ K5 := by rw [hK5]; positivity
  obtain ⟨K9, hK9⟩ : ∃ K9 : ℝ, K9 = 3 ^ 11 * 13.01 := ⟨_, rfl⟩
  have hK90 : 0 ≤ K9 := by rw [hK9]; norm_num
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = sCpad := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; unfold sCpad; norm_num
  obtain ⟨KW, hKW⟩ : ∃ KW : ℝ, KW = max C 0 * (4 * Kl) ^ a * 19 := ⟨_, rfl⟩
  have hKW0 : 0 ≤ KW := by rw [hKW]; have := le_max_right C 0; positivity
  obtain ⟨N1, hN1⟩ := eventually_mul_rpow_le (K9 * K5) (e := 1 + 3 * sC1 a / 2) (f := 17 / 16) (by linarith)
  obtain ⟨N2, hN2⟩ := eventually_mul_rpow_le (200 * (Kc * (3 * K9) * KW) / 5) (e := 7 / 8 + a * sC1 a) (f := 1)
    (by linarith)
  obtain ⟨N3, hN3⟩ := eventually_mul_rpow_le (200 * (Kc * 6.2 * K9) / 5) (e := 0) (f := 1 / 2) (by norm_num)
  obtain ⟨N4, hN4⟩ := eventually_mul_rpow_le 100 (e := 7 / 8) (f := 1) (by norm_num)
  refine ⟨max (max (max N1 N2) (max N3 N4)) 1, fun D hD G hG hS hGe => ?_⟩
  have d1 : N1 ≤ D := by omega
  have d2 : N2 ≤ D := by omega
  have d3 : N3 ≤ D := by omega
  have d4 : N4 ≤ D := by omega
  have hD : 1 ≤ D := by omega
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  -- the range of Case S
  have hκ2 : 1 ≤ topKappa2 D := by
    unfold topKappa2
    exact Real.one_le_rpow hD1 (by norm_num)
  have hD716 : (D : ℝ) ^ (-(7 / 16 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num)
  have hκG : topKappa2 D * G ≤ 1 := by linarith
  have hG1 : G ≤ 1 := by nlinarith
  have hl : sEll D G ≤ Kl * (D : ℝ) ^ sC1 a := by
    rw [hKl]; exact sEll_le_rpow hc10 (by linarith) hD hG hGe
  -- `D⋆` and `D_{11}`
  obtain ⟨hDS1, -⟩ := topDS_bounds hD hG hG1 k hk hκG
  have hDS0 : 0 < topDS k D G := lt_of_lt_of_le hD0 hDS1
  have hDS : topDS k D G ≤ K5 * (D : ℝ) ^ (1 + 3 * sC1 a / 2) := by
    rw [hK5]; exact topDS_le_rpow k hk hD hG hG1 hκG hKl0 hl
  obtain ⟨h01, h02⟩ := sD0_bounds (k := k) hD hG hG1 hκG hk
  have hD11 : sDj k D G 11 ≤ K9 * topDS k D G := by
    unfold sDj
    rw [hK9]
    nlinarith
  have hD11b : sDj k D G 11 ≤ (D : ℝ) ^ (17 / 16 : ℝ) := by
    have h1 : K9 * topDS k D G ≤ K9 * K5 * (D : ℝ) ^ (1 + 3 * sC1 a / 2) := by
      have := mul_le_mul_of_nonneg_left hDS hK90
      linarith [mul_assoc K9 K5 ((D : ℝ) ^ (1 + 3 * sC1 a / 2))]
    exact hD11.trans (h1.trans (hN1 D d1))
  refine ⟨?_, hD11b⟩
  -- the padding term
  have hW := sWbar_le hD hG hG1 hκG C a hKl0 hl
  rw [← hKW] at hW
  have hhalf : 0 < (D : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hT1 : Kc * (3 * K9 * sWbar C a D G) / (5 * (D : ℝ) ^ (1 / 2 : ℝ)) ≤ (D : ℝ) / 200 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : Kc * (3 * K9 * sWbar C a D G) ≤
        Kc * (3 * K9) * KW * ((D : ℝ) ^ (7 / 8 + a * sC1 a) * (D : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [← rpow_split hD0]
      have := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ Kc * (3 * K9))
      calc Kc * (3 * K9 * sWbar C a D G) = Kc * (3 * K9) * sWbar C a D G := by ring
        _ ≤ Kc * (3 * K9) * (KW * ((D : ℝ) ^ (a * sC1 a) * (D : ℝ) ^ (3 / 8 : ℝ) * D)) := this
        _ = _ := by ring
    have h2 := hN2 D d2
    rw [Real.rpow_one] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 hhalf.le
    set X := (D : ℝ) ^ (7 / 8 + a * sC1 a) * (D : ℝ) ^ (1 / 2 : ℝ) with hX
    have e : 200 * (Kc * (3 * K9) * KW) / 5 * (D : ℝ) ^ (7 / 8 + a * sC1 a) * (D : ℝ) ^ (1 / 2 : ℝ) =
        40 * (Kc * (3 * K9) * KW * X) := by rw [hX]; ring
    rw [e] at h3
    linarith
  have hT2 : Kc * (6.2 * K9 * topDS k D G) / (5 * (D : ℝ) ^ (1 / 2 : ℝ)) ≤ topDS k D G / 200 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 := hN3 D d3
    rw [Real.rpow_zero, mul_one] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hDS0.le
    have e : Kc * (6.2 * K9 * topDS k D G) * 200 = topDS k D G * (200 * (Kc * 6.2 * K9) / 5) * 5 := by ring
    rw [e]
    nlinarith
  have hpad := sPad_le k hk hD hG hG1 hκG C a
  rw [← hK9, ← hKc] at hpad
  have hsplit : Kc * (3 * K9 * sWbar C a D G + 6.2 * K9 * topDS k D G) / (5 * (D : ℝ) ^ (1 / 2 : ℝ)) =
      Kc * (3 * K9 * sWbar C a D G) / (5 * (D : ℝ) ^ (1 / 2 : ℝ)) +
        Kc * (6.2 * K9 * topDS k D G) / (5 * (D : ℝ) ^ (1 / 2 : ℝ)) := by ring
  rw [hsplit] at hpad
  have h78 : (D : ℝ) ^ (7 / 8 : ℝ) ≤ sD0 k D G / 100 := by
    have h := hN4 D d4
    rw [Real.rpow_one] at h
    linarith
  unfold sR1
  rw [← hKc]
  exact max_le h78 (by linarith)

/-- **The bounds of `regime_of_bounds` at every inner octave**, for `D` large in the range of Case S: `1/s ≤ D^{1/4}`,
`D^{3/4} ≤ R_1 ≤ D_0/100`, `R_1 ≤ D_j ≤ D^{6/5}`, and `1 ≤ r_j = D_j/R_1 ≤ D^{3/16}`, so `r_j ≤ D^{6/25}` and
`r_j^5 s² ≤ D^{49/50}`. -/
theorem caseSRegime_asymp (k : LGConst) (hk : k.Valid) (C : ℝ) (a : ℕ) :
    ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, 0 < G → topKappa2 D * G < (D : ℝ) ^ (-(7 / 16 : ℝ)) →
      exp (-(D : ℝ) ^ sC1 a) ≤ G → ∀ j ≤ 11,
      1 / sS ≤ (D : ℝ) ^ (1 / 4 : ℝ) ∧ (D : ℝ) ^ (3 / 4 : ℝ) ≤ sR1 k C a D G ∧
      sR1 k C a D G ≤ sD0 k D G / 100 ∧ sR1 k C a D G ≤ sDj k D G j ∧ sDj k D G j ≤ (D : ℝ) ^ (6 / 5 : ℝ) ∧
      1 ≤ sDj k D G j / sR1 k C a D G ∧ sDj k D G j / sR1 k C a D G ≤ (D : ℝ) ^ (6 / 25 : ℝ) ∧
      (sDj k D G j / sR1 k C a D G) ^ 5 * sS ^ 2 ≤ (D : ℝ) ^ (49 / 50 : ℝ) := by
  obtain ⟨N0, hN0⟩ := caseSDepth_asymp k hk C a
  obtain ⟨N5, hN5⟩ := eventually_mul_rpow_le 163840 (e := 0) (f := 1 / 4) (by norm_num)
  refine ⟨max (max N0 N5) 1, fun D hD G hG hS hGe j hj => ?_⟩
  have d0 : N0 ≤ D := by omega
  have d5 : N5 ≤ D := by omega
  have hD : 1 ≤ D := by omega
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  obtain ⟨hR, h11⟩ := hN0 D d0 G hG hS hGe
  have hκ2 : 1 ≤ topKappa2 D := by
    unfold topKappa2
    exact Real.one_le_rpow hD1 (by norm_num)
  have hD716 : (D : ℝ) ^ (-(7 / 16 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num)
  have hκG : topKappa2 D * G ≤ 1 := by linarith
  have hG1 : G ≤ 1 := by nlinarith
  obtain ⟨h01, h02⟩ := sD0_bounds (k := k) hD hG hG1 hκG hk
  have hD00 : 0 ≤ sD0 k D G := le_trans (topDS_nonneg k D G) h01
  have hDj0 : sD0 k D G ≤ sDj k D G j := by
    have := sDj_mono k D G (Nat.zero_le j) hD00
    unfold sDj at this ⊢
    simpa using this
  have hDj11 := sDj_mono k D G hj hD00
  have h78 : (D : ℝ) ^ (7 / 8 : ℝ) ≤ sR1 k C a D G := le_max_left _ _
  have hR0 : 0 < sR1 k C a D G := lt_of_lt_of_le (by positivity) h78
  have hRj : sR1 k C a D G ≤ sDj k D G j := by linarith
  have hr : sDj k D G j / sR1 k C a D G ≤ (D : ℝ) ^ (3 / 16 : ℝ) := by
    rw [div_le_iff₀ hR0]
    calc sDj k D G j ≤ (D : ℝ) ^ (17 / 16 : ℝ) := hDj11.trans h11
      _ = (D : ℝ) ^ (3 / 16 : ℝ) * (D : ℝ) ^ (7 / 8 : ℝ) := by rw [← Real.rpow_add hD0]; norm_num
      _ ≤ (D : ℝ) ^ (3 / 16 : ℝ) * sR1 k C a D G := mul_le_mul_of_nonneg_left h78 (by positivity)
  have hr1 : 1 ≤ sDj k D G j / sR1 k C a D G := by rw [le_div_iff₀ hR0]; linarith
  refine ⟨?_, ?_, hR, hRj, ?_, hr1, ?_, ?_⟩
  · have h := hN5 D d5
    rw [Real.rpow_zero, mul_one] at h
    have e : 1 / sS = 163840 := by unfold sS; norm_num
    rw [e]
    exact h
  · exact (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)).trans h78
  · exact (hDj11.trans h11).trans (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num))
  · exact hr.trans (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num))
  · have hs : sS ^ 2 ≤ 1 := by unfold sS; norm_num
    have hp : 0 ≤ (sDj k D G j / sR1 k C a D G) ^ 5 := pow_nonneg (by linarith) 5
    have h5 : (sDj k D G j / sR1 k C a D G) ^ 5 ≤ ((D : ℝ) ^ (3 / 16 : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by linarith) hr 5
    have e : ((D : ℝ) ^ (3 / 16 : ℝ)) ^ 5 = (D : ℝ) ^ (15 / 16 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
      norm_num
    have h6 : (D : ℝ) ^ (15 / 16 : ℝ) ≤ (D : ℝ) ^ (49 / 50 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    calc (sDj k D G j / sR1 k C a D G) ^ 5 * sS ^ 2 ≤ (sDj k D G j / sR1 k C a D G) ^ 5 * 1 :=
          mul_le_mul_of_nonneg_left hs hp
      _ ≤ (D : ℝ) ^ (49 / 50 : ℝ) := by rw [mul_one]; linarith

end BcoDim.Oct30.Count
