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
# The bill of the top run, first part: link 1, the level, Lemma 4.8 of the paper, the failures, the exit

Bounds on the real pieces of `topRunR` (Model/Top/TopBill.lean) by a constant times powers of `D` and of
`ℓ = log(2D/G)`, on `2 ≤ D`, `0 < G ≤ 1`, `G < D^{-7/15}`: the bills of link 1, of the level and of Lemma 4.8 of the
paper, the three failure probabilities of the run, the lengths of the level and of Lemma 4.8 of the paper, and the
rounds of the exit.
-/

open Real

namespace BcoDim.Oct30.TopOct

open BcoDim.Oct30.Anchor BcoDim.Oct30.Count

variable {k : LGConst} {C : ℝ}

lemma topBillA_one_le {D : ℕ} (hD : 2 ≤ D) : (1 : ℝ) ≤ D := by
  have : (2 : ℝ) ≤ D := by exact_mod_cast hD
  linarith

lemma topBillA_lam {D : ℕ} {G : ℝ} (hD : 2 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) :
    0 ≤ topLam D G ∧ topLam D G ≤ 6 * log (2 * D / G) := by
  have hD1 := topBillA_one_le hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hG6 : G ^ 6 ≤ G := by
    calc G ^ 6 = G * G ^ 5 := by ring
      _ ≤ G * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hG.le hG1) hG.le
      _ = G := mul_one G
  have hD6 : (1 : ℝ) ≤ (D : ℝ) ^ 6 := one_le_pow₀ hD1
  have e : topLam D G = log (2 * (D : ℝ) ^ 6 / G) := by
    unfold topLam topDelta
    rw [div_div_eq_mul_div]
  have hpos : (0 : ℝ) < 2 * (D : ℝ) ^ 6 / G := by positivity
  constructor
  · rw [e]
    apply Real.log_nonneg
    rw [le_div_iff₀ hG]
    linarith
  · rw [e]
    have hle : 2 * (D : ℝ) ^ 6 / G ≤ (2 * D / G) ^ 6 := by
      rw [div_pow, div_le_div_iff₀ hG (by positivity)]
      have e6 : (2 * (D : ℝ)) ^ 6 = 64 * (D : ℝ) ^ 6 := by ring
      rw [e6]
      nlinarith [mul_le_mul_of_nonneg_left hG6 (by positivity : (0 : ℝ) ≤ 2 * (D : ℝ) ^ 6),
        mul_nonneg (pow_nonneg hD0.le 6) hG.le]
    calc log (2 * (D : ℝ) ^ 6 / G) ≤ log ((2 * D / G) ^ 6) := Real.log_le_log hpos hle
      _ = 6 * log (2 * D / G) := by rw [Real.log_pow]; norm_num

lemma topBillA_log4 {D : ℕ} {G : ℝ} (hD : 2 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) :
    0 ≤ log (4 / topDelta D G) ∧ log (4 / topDelta D G) ≤ 7 * log (2 * D / G) := by
  have hD1 := topBillA_one_le hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hG7 : G ^ 7 ≤ G := by
    calc G ^ 7 = G * G ^ 6 := by ring
      _ ≤ G * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hG.le hG1) hG.le
      _ = G := mul_one G
  have hD67 : (D : ℝ) ^ 6 ≤ (D : ℝ) ^ 7 := pow_le_pow_right₀ hD1 (by norm_num)
  have hD6 : (1 : ℝ) ≤ (D : ℝ) ^ 6 := one_le_pow₀ hD1
  have e : 4 / topDelta D G = 4 * (D : ℝ) ^ 6 / G := by
    unfold topDelta
    rw [div_div_eq_mul_div]
  have hpos : (0 : ℝ) < 4 * (D : ℝ) ^ 6 / G := by positivity
  rw [e]
  constructor
  · apply Real.log_nonneg
    rw [le_div_iff₀ hG]
    linarith
  · have hle : 4 * (D : ℝ) ^ 6 / G ≤ (2 * D / G) ^ 7 := by
      rw [div_pow, div_le_div_iff₀ hG (by positivity)]
      have e7 : (2 * (D : ℝ)) ^ 7 = 128 * (D : ℝ) ^ 7 := by ring
      rw [e7]
      nlinarith [mul_le_mul_of_nonneg_left hG7 (by positivity : (0 : ℝ) ≤ 4 * (D : ℝ) ^ 6),
        mul_le_mul_of_nonneg_right hD67 hG.le, mul_nonneg (pow_nonneg hD0.le 7) hG.le]
    calc log (4 * (D : ℝ) ^ 6 / G) ≤ log ((2 * D / G) ^ 7) := Real.log_le_log hpos hle
      _ = 7 * log (2 * D / G) := by rw [Real.log_pow]; norm_num

lemma topBillA_nr_le {D : ℕ} {G : ℝ} (hD : 2 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) :
    (topNr D G : ℝ) ≤ 224 * log (2 * D / G) / topH1 D G ^ 2 + 1 := by
  obtain ⟨h4lo, h4hi⟩ := topBillA_log4 hD hG hG1
  have hx : 0 ≤ 32 * log (4 / topDelta D G) / topH1 D G ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) h4lo) (sq_nonneg _)
  have hc := Nat.ceil_lt_add_one hx
  have hle : 32 * log (4 / topDelta D G) / topH1 D G ^ 2 ≤ 224 * log (2 * D / G) / topH1 D G ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  unfold topNr
  linarith

lemma topBillA_D3_div_kappa {D : ℕ} (hD : 1 ≤ D) :
    (D : ℝ) ^ 3 / topKappa D = (D : ℝ) ^ (44 / 15 : ℝ) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  unfold topKappa
  rw [show (44 / 15 : ℝ) = 3 - 1 / 15 by norm_num, Real.rpow_sub hD0, Real.rpow_ofNat]

lemma topBillA_G_div_h1 {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G) :
    G / topH1 D G = 80 / topKappa D := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hκ : 0 < topKappa D := by
    unfold topKappa
    exact Real.rpow_pos_of_pos (by linarith) _
  have hκ' : topKappa D ≠ 0 := hκ.ne'
  have hG' : G ≠ 0 := hG.ne'
  unfold topH1
  field_simp

lemma topBillA_first {c l h n Ch D ℓ : ℝ} (hc : 0 ≤ c) (hl0 : 0 ≤ l) (hl : l ≤ 6 * ℓ)
    (hh : 0 < h) (hCh : 0 < Ch) (hD : 1 ≤ D) (hℓ : 1 ≤ ℓ)
    (hn : 1 / n ≤ 256 * h ^ 2 / (Ch * D ^ 3)) :
    1 + c * l ^ 2 / (h ^ 2 * n) ≤ (1 + 9216 * c / Ch) * ℓ ^ 2 := by
  have hD3 : 1 ≤ D ^ 3 := one_le_pow₀ hD
  have hD30 : 0 < D ^ 3 := by linarith
  have hh0 : h ≠ 0 := hh.ne'
  have hCh0 : Ch ≠ 0 := hCh.ne'
  have hD0 : D ≠ 0 := by intro h0; rw [h0] at hD; norm_num at hD
  have hh2 : 0 < h ^ 2 := pow_pos hh 2
  have hK : 0 ≤ 256 * c / Ch := div_nonneg (mul_nonneg (by norm_num) hc) hCh.le
  have s1 : c * l ^ 2 / (h ^ 2 * n) ≤ 256 * c / Ch * (l ^ 2 / D ^ 3) := by
    calc c * l ^ 2 / (h ^ 2 * n) = c * l ^ 2 / h ^ 2 * (1 / n) := by ring
      _ ≤ c * l ^ 2 / h ^ 2 * (256 * h ^ 2 / (Ch * D ^ 3)) :=
          mul_le_mul_of_nonneg_left hn (div_nonneg (mul_nonneg hc (sq_nonneg _)) hh2.le)
      _ = 256 * c / Ch * (l ^ 2 / D ^ 3) := by field_simp
  have s2 : l ^ 2 / D ^ 3 ≤ 36 * ℓ ^ 2 := by
    have h1 : l ^ 2 ≤ (6 * ℓ) ^ 2 := pow_le_pow_left₀ hl0 hl 2
    have h2 : l ^ 2 / D ^ 3 ≤ l ^ 2 := div_le_self (sq_nonneg _) hD3
    have h3 : (6 * ℓ) ^ 2 = 36 * ℓ ^ 2 := by ring
    linarith
  have s3 : 256 * c / Ch * (l ^ 2 / D ^ 3) ≤ 256 * c / Ch * (36 * ℓ ^ 2) :=
    mul_le_mul_of_nonneg_left s2 hK
  have hℓ2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ
  calc 1 + c * l ^ 2 / (h ^ 2 * n) ≤ 1 + 256 * c / Ch * (36 * ℓ ^ 2) := by linarith
    _ = 1 + 9216 * c / Ch * ℓ ^ 2 := by ring
    _ ≤ (1 + 9216 * c / Ch) * ℓ ^ 2 := by nlinarith [hℓ2]

lemma topBillA_second {G h n Ch D ℓ a Q : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) (hh : 0 < h)
    (hCh : 0 ≤ Ch) (ha : 0 ≤ a) (hℓ : 1 ≤ ℓ) (hQ : 1 ≤ Q)
    (hX : h ^ 2 * n ≤ 2 * (Ch * D ^ 3 * (a * ℓ) ^ 8)) (hq : G / h * D ^ 3 ≤ Q) :
    G * (h * n / 2 + 12) ≤ (a ^ 8 * Ch + 12) * Q * ℓ ^ 8 := by
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hℓ8 : 1 ≤ ℓ ^ 8 := one_le_pow₀ hℓ
  have hh0 : h ≠ 0 := hh.ne'
  have e1 : G / h * (h ^ 2 * n) = G * (h * n) := by
    rw [div_mul_eq_mul_div, div_eq_iff hh0]
    ring
  have hA : G * (h * n) ≤ G / h * (2 * (Ch * D ^ 3 * (a * ℓ) ^ 8)) := by
    rw [← e1]
    exact mul_le_mul_of_nonneg_left hX (div_nonneg hG.le hh.le)
  have hB : G / h * (2 * (Ch * D ^ 3 * (a * ℓ) ^ 8)) =
      2 * (Ch * a ^ 8 * ℓ ^ 8) * (G / h * D ^ 3) := by
    ring
  have hK : 0 ≤ 2 * (Ch * a ^ 8 * ℓ ^ 8) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hCh (pow_nonneg ha 8)) (pow_nonneg hℓ0 8))
  have hC : 2 * (Ch * a ^ 8 * ℓ ^ 8) * (G / h * D ^ 3) ≤ 2 * (Ch * a ^ 8 * ℓ ^ 8) * Q :=
    mul_le_mul_of_nonneg_left hq hK
  have key : G * (h * n) ≤ 2 * (Ch * a ^ 8 * ℓ ^ 8) * Q := (hA.trans (le_of_eq hB)).trans hC
  have hGQ : G ≤ Q * ℓ ^ 8 := by
    have : 1 ≤ Q * ℓ ^ 8 := one_le_mul_of_one_le_of_one_le hQ hℓ8
    linarith
  have e2 : G * (h * n / 2 + 12) = G * (h * n) / 2 + 12 * G := by ring
  rw [e2]
  linarith [key, hGQ]

lemma topBillA_hn {n h X : ℝ} (hh : 0 < h) (hn : n ≤ 2 * (X / h ^ 2)) : h ^ 2 * n ≤ 2 * X := by
  have hh0 : h ≠ 0 := hh.ne'
  have h1 := mul_le_mul_of_nonneg_left hn (sq_nonneg h)
  have e : h ^ 2 * (2 * (X / h ^ 2)) = 2 * X := by
    field_simp
  linarith

lemma topBillA_h2_D3 {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G) :
    G / topH2 D G * (D : ℝ) ^ 3 ≤ 5 * (D : ℝ) ^ (44 / 15 : ℝ) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  obtain ⟨hc1, hc2⟩ := frameCE_bounds'
  have hcE : 0 < frameCE := by linarith
  have hcE0 : frameCE ≠ 0 := hcE.ne'
  have hκ : 0 < topKappa D := by
    unfold topKappa
    exact Real.rpow_pos_of_pos hD0 _
  have hκ2 : 0 < topKappa2 D := by
    unfold topKappa2
    exact Real.rpow_pos_of_pos hD0 _
  have hκ2' : topKappa2 D ≠ 0 := hκ2.ne'
  have hG' : G ≠ 0 := hG.ne'
  have hκκ2 : topKappa D ≤ topKappa2 D := by
    rw [topKappa2_eq hD]
    exact le_mul_of_one_le_right hκ.le (Real.one_le_rpow hD1 (by norm_num))
  have e : G / topH2 D G = 2 * frameCE / (5 * topKappa2 D) := by
    unfold topH2
    field_simp
  calc G / topH2 D G * (D : ℝ) ^ 3 = (2 * frameCE / 5) * ((D : ℝ) ^ 3 / topKappa2 D) := by
        rw [e]; ring
    _ ≤ (2 * frameCE / 5) * ((D : ℝ) ^ 3 / topKappa D) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (pow_nonneg hD0.le 3) hκ hκκ2)
          (div_nonneg (mul_nonneg (by norm_num) hcE.le) (by norm_num))
    _ = (2 * frameCE / 5) * (D : ℝ) ^ (44 / 15 : ℝ) := by rw [topBillA_D3_div_kappa hD]
    _ ≤ 5 * (D : ℝ) ^ (44 / 15 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hD0.le _)

lemma topBillA_sq_h1 {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) :
    topH1 D G ^ 2 ≤ (D : ℝ) ^ (4 / 15 : ℝ) * G := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hκG := (kappa_G_le hD hGD).1
  have hκ : 0 ≤ topKappa D := by
    unfold topKappa
    positivity
  have hκG0 : 0 ≤ topKappa D * G := mul_nonneg hκ hG.le
  have h0 : 0 ≤ topH1 D G := (topH1_pos hD hG).le
  have hle : topH1 D G ≤ topKappa D * G := by
    unfold topH1
    linarith
  have hsq : topH1 D G ^ 2 ≤ (topKappa D * G) ^ 2 := pow_le_pow_left₀ h0 hle 2
  have hsq2 : (topKappa D * G) ^ 2 ≤ topKappa D * G := by nlinarith
  have hκe : topKappa D ≤ (D : ℝ) ^ (4 / 15 : ℝ) := by
    unfold topKappa
    exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hκG' : topKappa D * G ≤ (D : ℝ) ^ (4 / 15 : ℝ) * G := mul_le_mul_of_nonneg_right hκe hG.le
  linarith

lemma topBillA_sq_h2 {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) :
    topH2 D G ^ 2 ≤ (D : ℝ) ^ (4 / 15 : ℝ) * G := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  obtain ⟨hc1, hc2⟩ := frameCE_bounds'
  have hκ2G := (kappa_G_le hD hGD).2
  have hκ2 : 0 ≤ topKappa2 D := by
    unfold topKappa2
    positivity
  have hκ2G0 : 0 ≤ topKappa2 D * G := mul_nonneg hκ2 hG.le
  have hκ2D : topKappa2 D * G ≤ (D : ℝ) ^ (-(1 / 10 : ℝ)) := by
    have e : topKappa2 D * (D : ℝ) ^ (-(7 / 15 : ℝ)) = (D : ℝ) ^ (-(1 / 10 : ℝ)) := by
      unfold topKappa2
      rw [← Real.rpow_add hD0]
      norm_num
    calc topKappa2 D * G ≤ topKappa2 D * (D : ℝ) ^ (-(7 / 15 : ℝ)) :=
          mul_le_mul_of_nonneg_left hGD.le hκ2
      _ = (D : ℝ) ^ (-(1 / 10 : ℝ)) := e
  have e0 : topKappa2 D * (D : ℝ) ^ (-(1 / 10 : ℝ)) = (D : ℝ) ^ (4 / 15 : ℝ) := by
    unfold topKappa2
    rw [← Real.rpow_add hD0]
    norm_num
  have h0 : 0 ≤ topH2 D G := (topH2_pos hD hG).le
  have hle : topH2 D G ≤ topKappa2 D * G := by
    unfold topH2
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hκ2G0 (sub_nonneg.2 hc1)]
  have hsq : topH2 D G ^ 2 ≤ (topKappa2 D * G) ^ 2 := pow_le_pow_left₀ h0 hle 2
  have hsq2 : (topKappa2 D * G) ^ 2 ≤ (topKappa2 D * G) * (D : ℝ) ^ (-(1 / 10 : ℝ)) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hκ2D hκ2G0
  calc topH2 D G ^ 2 ≤ (topKappa2 D * G) ^ 2 := hsq
    _ ≤ (topKappa2 D * G) * (D : ℝ) ^ (-(1 / 10 : ℝ)) := hsq2
    _ = (topKappa2 D * (D : ℝ) ^ (-(1 / 10 : ℝ))) * G := by ring
    _ = (D : ℝ) ^ (4 / 15 : ℝ) * G := by rw [e0]

lemma topBillA_pen {c n h Ch D G : ℝ} (hc : 0 ≤ c) (hCh : 0 < Ch) (hD : 1 ≤ D)
    (hn : 1 / n ≤ 256 * h ^ 2 / (Ch * D ^ 3)) (hh2 : h ^ 2 ≤ D ^ (4 / 15 : ℝ) * G) :
    c / n ≤ 256 * c / Ch * (G * D ^ (4 / 15 : ℝ) / D ^ 3) := by
  have hD0 : 0 < D := by linarith
  have hD3 : 0 < D ^ 3 := pow_pos hD0 3
  calc c / n = c * (1 / n) := by ring
    _ ≤ c * (256 * h ^ 2 / (Ch * D ^ 3)) := mul_le_mul_of_nonneg_left hn hc
    _ ≤ c * (256 * (D ^ (4 / 15 : ℝ) * G) / (Ch * D ^ 3)) := by
        refine mul_le_mul_of_nonneg_left ?_ hc
        refine div_le_div_of_nonneg_right ?_ (mul_pos hCh hD3).le
        linarith
    _ = 256 * c / Ch * (G * D ^ (4 / 15 : ℝ) / D ^ 3) := by ring

lemma topBillA_delta {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G) :
    topDelta D G ≤ G * (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3 := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hP : (1 : ℝ) ≤ (D : ℝ) ^ (4 / 15 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
  calc topDelta D G = G / (D : ℝ) ^ 6 := rfl
    _ ≤ G / (D : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left hG.le (pow_pos hD0 3) (pow_le_pow_right₀ hD1 (by norm_num))
    _ ≤ G * (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3 := by
        refine div_le_div_of_nonneg_right ?_ (pow_pos hD0 3).le
        exact le_mul_of_one_le_right hG.le hP

/-- The bill of link 1 times `G`. -/
lemma bill_BL (hH : k.HorizonOK) :
    ∃ K : ℝ, ∀ D : ℕ, 2 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → G < (D : ℝ) ^ (-(7 / 15 : ℝ)) →
      G * topBL k C D G ≤ K * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ 10 := by
  have hCh : 0 < k.Chor := chor_pos hH
  refine ⟨(1 + 9216 * max C 0 / k.Chor) * (80 * (8 ^ 8 * k.Chor + 12)), fun D hD G hG hG1 hGD => ?_⟩
  have hD1' : 1 ≤ D := by omega
  have hD1 := topBillA_one_le hD
  have hℓ := one_le_ell hD hG hG1
  have hℓ0 : 0 ≤ log (2 * D / G) := by linarith
  obtain ⟨hl0, hl⟩ := topBillA_lam hD hG hG1
  have hc : 0 ≤ max C 0 := le_max_right C 0
  have hhpos : 0 < topH1 D G := topH1_pos hD1' hG
  have hn1 : topN1 k D G ≤ 2 * (k.Chor * (D : ℝ) ^ 3 * (8 * log (2 * D / G)) ^ 8 / topH1 D G ^ 2) :=
    topN1_le hH hD1' hG hG1 hGD
  have hn1' : 1 / topN1 k D G ≤ 256 * topH1 D G ^ 2 / (k.Chor * (D : ℝ) ^ 3) :=
    inv_topN1_le hH hD1' hG hGD
  have hn0 : 0 ≤ topN1 k D G := by
    unfold topN1
    positivity
  have hF := topBillA_first hc hl0 hl hhpos hCh hD1 hℓ hn1'
  have hT1 : (1 : ℝ) ≤ (D : ℝ) ^ (44 / 15 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
  have hq : G / topH1 D G * (D : ℝ) ^ 3 = 80 * (D : ℝ) ^ (44 / 15 : ℝ) := by
    rw [topBillA_G_div_h1 hD1' hG,
      show (80 / topKappa D) * (D : ℝ) ^ 3 = 80 * ((D : ℝ) ^ 3 / topKappa D) by ring,
      topBillA_D3_div_kappa hD1']
  have hS := topBillA_second (a := 8) (Q := 80 * (D : ℝ) ^ (44 / 15 : ℝ)) hG hG1 hhpos
    hCh.le (by norm_num) hℓ (by linarith) (topBillA_hn hhpos hn1) hq.le
  have hGS0 : 0 ≤ G * (topH1 D G * topN1 k D G / 2 + 12) :=
    mul_nonneg hG.le (by have := mul_nonneg hhpos.le hn0; linarith)
  have hb0 : 0 ≤ (1 + 9216 * max C 0 / k.Chor) * log (2 * D / G) ^ 2 := by
    have : 0 ≤ 9216 * max C 0 / k.Chor := div_nonneg (mul_nonneg (by norm_num) hc) hCh.le
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hGS : G * topBL k C D G = (1 + max C 0 * topLam D G ^ 2 / (topH1 D G ^ 2 * topN1 k D G)) *
      (G * (topH1 D G * topN1 k D G / 2 + 12)) := by
    unfold topBL
    ring
  rw [hGS]
  refine (mul_le_mul hF hS hGS0 hb0).trans (le_of_eq ?_)
  ring

/-- The bill of the level times `G`. -/
lemma bill_BV :
    ∃ K : ℝ, ∀ D : ℕ, 2 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → G < (D : ℝ) ^ (-(7 / 15 : ℝ)) →
      G * topBV D G ≤ K * log (2 * D / G) := by
  refine ⟨35842, fun D hD G hG hG1 hGD => ?_⟩
  have hD1' : 1 ≤ D := by omega
  have hℓ := one_le_ell hD hG hG1
  have hhpos : 0 < topH1 D G := topH1_pos hD1' hG
  have hb := topH1_bounds hD1' hG hGD
  have hN := topBillA_nr_le hD hG hG1
  have hq : G / topH1 D G ≤ 80 := by
    rw [div_le_iff₀ hhpos]
    linarith [hb.1]
  have hGh : G * topH1 D G ≤ 1 := by
    have h1 : topH1 D G ≤ 1 := hb.2.trans (by norm_num)
    nlinarith
  have hexp : G * ((224 * log (2 * D / G) / topH1 D G ^ 2 + 1) * (2 * topH1 D G)) =
      448 * log (2 * D / G) * (G / topH1 D G) + 2 * (G * topH1 D G) := by
    field_simp; ring
  unfold topBV
  calc G * ((topNr D G : ℝ) * (2 * topH1 D G))
      ≤ G * ((224 * log (2 * D / G) / topH1 D G ^ 2 + 1) * (2 * topH1 D G)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN (by linarith)) hG.le
    _ = 448 * log (2 * D / G) * (G / topH1 D G) + 2 * (G * topH1 D G) := hexp
    _ ≤ 448 * log (2 * D / G) * 80 + 2 * 1 := by
        have h1 := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ 448 * log (2 * D / G))
        linarith
    _ ≤ 35842 * log (2 * D / G) := by linarith

/-- The bill of Lemma 4.8 of the paper times `G`. -/
lemma bill_BF (hH : k.HorizonOK) :
    ∃ K : ℝ, ∀ D : ℕ, 2 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → G < (D : ℝ) ^ (-(7 / 15 : ℝ)) →
      G * topBF k C D G ≤ K * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ 10 := by
  have hCh : 0 < k.Chor := chor_pos hH
  refine ⟨55 * ((1 + 9216 * max C 0 / k.Chor) * (4 ^ 8 * k.Chor + 12)), fun D hD G hG hG1 hGD => ?_⟩
  have hD1' : 1 ≤ D := by omega
  have hD1 := topBillA_one_le hD
  have hℓ := one_le_ell hD hG hG1
  have hℓ0 : 0 ≤ log (2 * D / G) := by linarith
  obtain ⟨hl0, hl⟩ := topBillA_lam hD hG hG1
  have hc : 0 ≤ max C 0 := le_max_right C 0
  have hhpos : 0 < topH2 D G := topH2_pos hD1' hG
  have hn2' : 1 / topN2 k D G ≤ 256 * topH2 D G ^ 2 / (k.Chor * (D : ℝ) ^ 3) :=
    inv_topN2_le hH hD1' hG hGD
  have hn2 : topN2 k D G ≤ 2 * (k.Chor * (D : ℝ) ^ 3 * (4 * log (2 * D / G)) ^ 8 / topH2 D G ^ 2) :=
    topN2_le hH hD1' hG hG1 hGD
  have hn0 : 0 ≤ topN2 k D G := by
    unfold topN2
    positivity
  have hF := topBillA_first hc hl0 hl hhpos hCh hD1 hℓ hn2'
  have hT1 : (1 : ℝ) ≤ (D : ℝ) ^ (44 / 15 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
  have hS := topBillA_second (a := 4) (Q := 5 * (D : ℝ) ^ (44 / 15 : ℝ)) hG hG1 hhpos
    hCh.le (by norm_num) hℓ (by linarith) (topBillA_hn hhpos hn2) (topBillA_h2_D3 hD1' hG)
  have hGS0 : 0 ≤ G * (topH2 D G * topN2 k D G / 2 + 12) :=
    mul_nonneg hG.le (by have := mul_nonneg hhpos.le hn0; linarith)
  have hF0 : 0 ≤ 1 + max C 0 * topLam D G ^ 2 / (topH2 D G ^ 2 * topN2 k D G) := by
    have : 0 ≤ max C 0 * topLam D G ^ 2 / (topH2 D G ^ 2 * topN2 k D G) :=
      div_nonneg (mul_nonneg hc (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hn0)
    linarith
  have hFS0 : 0 ≤ (1 + max C 0 * topLam D G ^ 2 / (topH2 D G ^ 2 * topN2 k D G)) *
      (G * (topH2 D G * topN2 k D G / 2 + 12)) := mul_nonneg hF0 hGS0
  have hb0 : 0 ≤ (1 + 9216 * max C 0 / k.Chor) * log (2 * D / G) ^ 2 := by
    have : 0 ≤ 9216 * max C 0 / k.Chor := div_nonneg (mul_nonneg (by norm_num) hc) hCh.le
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hfc : frameCE ≤ 11 := by linarith [frameCE_bounds'.2]
  have hGS : G * topBF k C D G = frameCE * ((1 + max C 0 * topLam D G ^ 2 / (topH2 D G ^ 2 * topN2 k D G)) *
      (G * (topH2 D G * topN2 k D G / 2 + 12))) := by
    unfold topBF
    ring
  have hmain := mul_le_mul hF hS hGS0 hb0
  rw [hGS]
  calc frameCE * ((1 + max C 0 * topLam D G ^ 2 / (topH2 D G ^ 2 * topN2 k D G)) *
        (G * (topH2 D G * topN2 k D G / 2 + 12)))
      ≤ 11 * ((1 + max C 0 * topLam D G ^ 2 / (topH2 D G ^ 2 * topN2 k D G)) *
        (G * (topH2 D G * topN2 k D G / 2 + 12))) :=
        mul_le_mul_of_nonneg_right hfc hFS0
    _ ≤ 11 * ((1 + 9216 * max C 0 / k.Chor) * log (2 * D / G) ^ 2 *
        ((4 ^ 8 * k.Chor + 12) * (5 * (D : ℝ) ^ (44 / 15 : ℝ)) * log (2 * D / G) ^ 8)) :=
        mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ = 55 * ((1 + 9216 * max C 0 / k.Chor) * (4 ^ 8 * k.Chor + 12)) * (D : ℝ) ^ (44 / 15 : ℝ) *
        log (2 * D / G) ^ 10 := by
        ring

/-- The three failure probabilities of the run are at most `K G D^{4/15}/D³`. -/
lemma bill_p (hH : k.HorizonOK) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ D : ℕ, 2 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → G < (D : ℝ) ^ (-(7 / 15 : ℝ)) →
      topPL k C D G ≤ K * G * (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3 ∧
        topPF k C D G ≤ K * G * (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3 ∧
        topDelta D G ≤ K * G * (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3 := by
  have hCh : 0 < k.Chor := chor_pos hH
  have hc : 0 ≤ max C 0 := le_max_right C 0
  have hX0 : 0 ≤ 256 * max C 0 / k.Chor := div_nonneg (mul_nonneg (by norm_num) hc) hCh.le
  refine ⟨256 * max C 0 / k.Chor + 1, by linarith, fun D hD G hG hG1 hGD => ?_⟩
  have hD1 : 1 ≤ D := by omega
  have hD1r := topBillA_one_le hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hn1 : 1 / topN1 k D G ≤ 256 * topH1 D G ^ 2 / (k.Chor * (D : ℝ) ^ 3) :=
    inv_topN1_le hH hD1 hG hGD
  have hn2 : 1 / topN2 k D G ≤ 256 * topH2 D G ^ 2 / (k.Chor * (D : ℝ) ^ 3) :=
    inv_topN2_le hH hD1 hG hGD
  have p1 := topBillA_pen hc hCh hD1r hn1 (topBillA_sq_h1 hD1 hG hGD)
  have p2 := topBillA_pen hc hCh hD1r hn2 (topBillA_sq_h2 hD1 hG hGD)
  have p3 := topBillA_delta hD1 hG
  have hXnn : 0 ≤ G * (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3 :=
    div_nonneg (mul_nonneg hG.le (Real.rpow_nonneg hD0.le _)) (pow_nonneg hD0.le 3)
  have hprod := mul_nonneg hX0 hXnn
  have eK : (256 * max C 0 / k.Chor + 1) * G * (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3 =
      256 * max C 0 / k.Chor * (G * (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3) +
        G * (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3 := by
    ring
  rw [eK]
  refine ⟨?_, ?_, ?_⟩
  · unfold topPL
    linarith
  · unfold topPF
    linarith
  · linarith

/-- The lengths of the level and of Lemma 4.8 of the paper times `G²`. -/
lemma bill_Nr_F2b (hH : k.HorizonOK) :
    ∃ K : ℝ, ∀ D : ℕ, 2 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → G < (D : ℝ) ^ (-(7 / 15 : ℝ)) →
      G ^ 2 * ((topNr D G : ℝ) + topF2b k C D G) ≤ K * (D : ℝ) ^ 3 * log (2 * D / G) ^ 8 := by
  have hCh : 0 < k.Chor := chor_pos hH
  refine ⟨1433601 + 50 * 4 ^ 8 * k.Chor + 900 * max C 0, fun D hD G hG hG1 hGD => ?_⟩
  have hD1' : 1 ≤ D := by omega
  have hD1 := topBillA_one_le hD
  have hℓ := one_le_ell hD hG hG1
  have hℓ0 : 0 ≤ log (2 * D / G) := by linarith
  obtain ⟨hl0, hl⟩ := topBillA_lam hD hG hG1
  have hc : 0 ≤ max C 0 := le_max_right C 0
  have hh1 : 0 < topH1 D G := topH1_pos hD1' hG
  have hh2 : 0 < topH2 D G := topH2_pos hD1' hG
  have hb1 := topH1_bounds hD1' hG hGD
  have hb2 := topH2_ge hD1' hG
  have hq1 : G / topH1 D G ≤ 80 := by
    rw [div_le_iff₀ hh1]
    linarith [hb1.1]
  have hq2 : G / topH2 D G ≤ 5 := by
    rw [div_le_iff₀ hh2]
    linarith [hb2]
  have hq1' : 0 ≤ G / topH1 D G := div_nonneg hG.le hh1.le
  have hq2' : 0 ≤ G / topH2 D G := div_nonneg hG.le hh2.le
  have hq1sq : (G / topH1 D G) ^ 2 ≤ 6400 := by nlinarith
  have hq2sq : (G / topH2 D G) ^ 2 ≤ 25 := by nlinarith
  have hN := topBillA_nr_le hD hG hG1
  have hn2 : topN2 k D G ≤ 2 * (k.Chor * (D : ℝ) ^ 3 * (4 * log (2 * D / G)) ^ 8 / topH2 D G ^ 2) :=
    topN2_le hH hD1' hG hG1 hGD
  have hlam2 : topLam D G ^ 2 ≤ 36 * log (2 * D / G) ^ 2 := by
    have h := pow_le_pow_left₀ hl0 hl 2
    have e : (6 * log (2 * D / G)) ^ 2 = 36 * log (2 * D / G) ^ 2 := by ring
    linarith
  have hG2 : G ^ 2 ≤ 1 := pow_le_one₀ hG.le hG1
  have hP1 : (1 : ℝ) ≤ (D : ℝ) ^ 3 := one_le_pow₀ hD1
  have hP : log (2 * D / G) ^ 8 ≤ (D : ℝ) ^ 3 * log (2 * D / G) ^ 8 :=
    le_mul_of_one_le_left (pow_nonneg hℓ0 8) hP1
  have hl1 : log (2 * D / G) ≤ log (2 * D / G) ^ 8 := by
    have h := pow_le_pow_right₀ hℓ (by norm_num : 1 ≤ 8)
    rw [pow_one] at h
    exact h
  have hl8 : log (2 * D / G) ^ 2 ≤ log (2 * D / G) ^ 8 := pow_le_pow_right₀ hℓ (by norm_num)
  have hcl : max C 0 * log (2 * D / G) ^ 2 ≤ max C 0 * ((D : ℝ) ^ 3 * log (2 * D / G) ^ 8) :=
    mul_le_mul_of_nonneg_left (hl8.trans hP) hc
  have E : G ^ 2 * ((topNr D G : ℝ) + topF2b k C D G) =
      G ^ 2 * (topNr D G : ℝ) + G ^ 2 * topN2 k D G +
        max C 0 * topLam D G ^ 2 * (G / topH2 D G) ^ 2 := by
    unfold topF2b
    ring
  have A1 : G ^ 2 * (topNr D G : ℝ) ≤ G ^ 2 * (224 * log (2 * D / G) / topH1 D G ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left hN (sq_nonneg G)
  have A1e : G ^ 2 * (224 * log (2 * D / G) / topH1 D G ^ 2 + 1) =
      224 * log (2 * D / G) * (G / topH1 D G) ^ 2 + G ^ 2 := by
    ring
  have A2 : 224 * log (2 * D / G) * (G / topH1 D G) ^ 2 ≤ 224 * log (2 * D / G) * 6400 :=
    mul_le_mul_of_nonneg_left hq1sq (by linarith)
  have A3 : G ^ 2 * topN2 k D G ≤
      G ^ 2 * (2 * (k.Chor * (D : ℝ) ^ 3 * (4 * log (2 * D / G)) ^ 8 / topH2 D G ^ 2)) :=
    mul_le_mul_of_nonneg_left hn2 (sq_nonneg G)
  have A3e : G ^ 2 * (2 * (k.Chor * (D : ℝ) ^ 3 * (4 * log (2 * D / G)) ^ 8 / topH2 D G ^ 2)) =
      2 * k.Chor * (4 ^ 8 * (D : ℝ) ^ 3 * log (2 * D / G) ^ 8) * (G / topH2 D G) ^ 2 := by
    ring
  have A3b : 2 * k.Chor * (4 ^ 8 * (D : ℝ) ^ 3 * log (2 * D / G) ^ 8) * (G / topH2 D G) ^ 2 ≤
      2 * k.Chor * (4 ^ 8 * (D : ℝ) ^ 3 * log (2 * D / G) ^ 8) * 25 :=
    mul_le_mul_of_nonneg_left hq2sq
      (mul_nonneg (mul_nonneg (by norm_num) hCh.le) (by positivity))
  have A5a : max C 0 * topLam D G ^ 2 * (G / topH2 D G) ^ 2 ≤
      max C 0 * (36 * log (2 * D / G) ^ 2) * (G / topH2 D G) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam2 hc) (sq_nonneg _)
  have A5b : max C 0 * (36 * log (2 * D / G) ^ 2) * (G / topH2 D G) ^ 2 ≤
      max C 0 * (36 * log (2 * D / G) ^ 2) * 25 :=
    mul_le_mul_of_nonneg_left hq2sq (mul_nonneg hc (by positivity))
  rw [E]
  linarith [A1, A1e, A2, A3, A3e, A3b, A5a, A5b, hcl, hP, hl1, hG2, hℓ]

/-- The rounds `m` of a screen of the exit. -/
lemma exitM_le_ell : ∃ K : ℝ, ∀ D : ℕ, 2 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 →
    (exitM G : ℝ) ≤ K * log (2 * D / G) := by
  refine ⟨69, fun D hD G hG hG1 => ?_⟩
  have hℓ := one_le_ell hD hG hG1
  have hD1 := topBillA_one_le hD
  have hG2 : 0 < G ^ 2 := pow_pos hG 2
  have hG2le : G ^ 2 ≤ 1 := pow_le_one₀ hG.le hG1
  have hx : 0 ≤ 4 * log (28800 / G ^ 2) := by
    have h1 : 1 ≤ 28800 / G ^ 2 := by
      rw [le_div_iff₀ hG2]
      linarith
    have := Real.log_nonneg h1
    linarith
  have hc := Nat.ceil_lt_add_one hx
  have hlog : log (28800 / G ^ 2) = log 28800 - 2 * log G := by
    rw [Real.log_div (by norm_num) hG2.ne', Real.log_pow]
    norm_num
  have hlogr : log (2 * D / G) = log (2 * D) - log G := by
    rw [Real.log_div (mul_pos two_pos (by linarith)).ne' hG.ne']
  have h2D : 0 ≤ log (2 * (D : ℝ)) := Real.log_nonneg (by linarith)
  have hl2 : log 2 < 1 := lt_of_lt_of_le Real.log_two_lt_d9 (by norm_num)
  have h28 : log 28800 ≤ 15 * log 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 28800)
      (show (28800 : ℝ) ≤ 2 ^ 15 by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  unfold exitM
  linarith

end BcoDim.Oct30.TopOct
