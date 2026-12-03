/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Top.TopSizes
public import BcoDim.Oct30.Model.Top.TopBill
public import BcoDim.Oct30.Model.Top.AsympBasic
public import BcoDim.Oct30.Count.RegimeBounds

@[expose] public section

/-!
# The small quantities of the top octave for large `D`

On the range `exp(-D^{c₁}) ≤ G < D^{-7/15}`, with `c₁` small: `h₂ ≤ 1/10`, the `ρ` of link 1 at most
`1`, the `ρ` of Lemma 4.8 of the paper at most `1/100`,
the regime (R) of the top parameters, and the failure budget, each
for `D` beyond an explicit threshold. The polylogarithmic factors `ℓ = log(2D/G) ≤ (2 + 1/c₁) D^{c₁}` are absorbed by
`eventually_polylog_le` (Model/Top/AsympBasic.lean).
-/

open Real

namespace BcoDim.Oct30.TopOct

open BcoDim.Oct30.Anchor BcoDim.Oct30.Count

variable {k : LGConst} {C : ℝ} {a : ℕ}

/-- `h₂ ≤ 1/10` for large `D`. -/
lemma eventually_h2_le : ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, 0 < G → G < (D : ℝ) ^ (-(7 / 15 : ℝ)) →
    topH2 D G ≤ 1 / 10 := by
  obtain ⟨D0, hD0⟩ := eventually_le_rpow 3 (ε := 1 / 10) (by norm_num)
  refine ⟨max D0 2, fun D hD G hG hGD => ?_⟩
  have hD2 : 2 ≤ D := le_trans (le_max_right _ _) hD
  have hD0' : D0 ≤ D := le_trans (le_max_left _ _) hD
  have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD2
  have hDpos : (0 : ℝ) < D := by linarith
  have h3 : 3 ≤ (D : ℝ) ^ (1 / 10 : ℝ) := hD0 D hD0'
  have hinv : (D : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 / 3 := by
    rw [Real.rpow_neg hDpos.le]
    have e3 : (1 : ℝ) / 3 = 3⁻¹ := by norm_num
    rw [e3]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 3) h3
  have hk2 : topKappa2 D * G ≤ (D : ℝ) ^ (-(1 / 10 : ℝ)) := by
    have h1 : topKappa2 D * G ≤ topKappa2 D * (D : ℝ) ^ (-(7 / 15 : ℝ)) :=
      mul_le_mul_of_nonneg_left hGD.le (by unfold topKappa2; exact Real.rpow_nonneg hDpos.le _)
    have e : topKappa2 D * (D : ℝ) ^ (-(7 / 15 : ℝ)) = (D : ℝ) ^ (-(1 / 10 : ℝ)) := by
      unfold topKappa2
      rw [← Real.rpow_add hDpos]
      norm_num
    linarith
  have hx : topKappa2 D * G ≤ 1 / 3 := hk2.trans hinv
  obtain ⟨hc1, -⟩ := frameCE_bounds'
  unfold topH2
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The first term of link 1 at the top: `(2/5) G · Ch L⁴/h₁ = 32 Ch L⁴ κ⁻¹`, since `h₁ = κ G/80`. -/
lemma topSmall_first_eq {D : ℕ} {G Ka Ch L : ℝ} (hD : 1 ≤ D) (hG : 0 < G) :
    Ka * (Ch * L ^ 4 / topH1 D G) * (2 / 5 * G) = Ka * Ch * 32 * L ^ 4 * (D : ℝ) ^ (-(1 / 15 : ℝ)) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hκ : (D : ℝ) ^ (1 / 15 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hDpos _).ne'
  rw [Real.rpow_neg hDpos.le]
  unfold topH1 topKappa
  field_simp
  ring

/-- The `ρ` of link 1 at the top is at most `1` for large `D`. -/
lemma eventually_rho1 (hk : k.Valid) {c1 : ℝ} (hc1 : 0 < c1) (hc1' : c1 ≤ 1 / 100) :
    ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → exp (-(D : ℝ) ^ c1) ≤ G →
      G < (D : ℝ) ^ (-(7 / 15 : ℝ)) →
      k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * D / topH1 D G) ^ 4 / topH1 D G + 1) * (2 / 5 * G) ≤ 1 := by
  have hKa : 0 < k.ceta / (k.CD * k.CF) := by
    have h1 := hk.pos.1
    have h2 : (15 : ℝ) ≤ k.CD := hk.R2
    have h3 : (1 : ℝ) ≤ k.CF := hk.pos.2.2
    exact div_pos h1 (mul_pos (by linarith) (by linarith))
  obtain ⟨D1, hD1⟩ := eventually_polylog_le (2 * (k.ceta / (k.CD * k.CF) * √k.Chor * 32 * 8 ^ 4))
    (2 + 1 / c1) (-(1 / 15)) 0 c1 4 (by push_cast; linarith)
  obtain ⟨D2, hD2⟩ := eventually_le_rpow (4 / 5 * (k.ceta / (k.CD * k.CF))) (ε := 7 / 15) (by norm_num)
  refine ⟨max (max D1 D2) 2, fun D hD G hG hG1 hexp hGD => ?_⟩
  have hD2' : 2 ≤ D := le_trans (le_max_right _ _) hD
  have hD1' : 1 ≤ D := by omega
  have hDD1 : D1 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hDD2 : D2 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD2'
  have hDpos : (0 : ℝ) < D := by linarith
  have hL0 : 0 ≤ log (2 * (D : ℝ) / topH1 D G) := topL1_nonneg hD1' hG hGD
  have hLle : log (2 * (D : ℝ) / topH1 D G) ≤ 8 * log (2 * (D : ℝ) / G) := logH1_le hD1' hG hG1 hGD
  have hℓ1 : 1 ≤ log (2 * (D : ℝ) / G) := one_le_ell hD2' hG hG1
  have hℓ : log (2 * (D : ℝ) / G) ≤ (2 + 1 / c1) * (D : ℝ) ^ c1 := ell_le_rpow hc1 hD1' hG hexp
  have hpoly := hD1 D hDD1 (log (2 * (D : ℝ) / G)) (by linarith) hℓ
  rw [Real.rpow_zero] at hpoly
  have hL4 : log (2 * (D : ℝ) / topH1 D G) ^ 4 ≤ (8 * log (2 * (D : ℝ) / G)) ^ 4 :=
    pow_le_pow_left₀ hL0 hLle 4
  rw [mul_pow] at hL4
  have hc : 0 ≤ k.ceta / (k.CD * k.CF) * √k.Chor * 32 * (D : ℝ) ^ (-(1 / 15 : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hKa.le (Real.sqrt_nonneg _)) (by norm_num))
      (Real.rpow_nonneg hDpos.le _)
  have hfirst := mul_le_mul_of_nonneg_left hL4 hc
  have hkey := topSmall_first_eq (Ka := k.ceta / (k.CD * k.CF)) (Ch := √k.Chor)
    (L := log (2 * (D : ℝ) / topH1 D G)) hD1' hG
  have hsplit : k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * (D : ℝ) / topH1 D G) ^ 4 / topH1 D G + 1) *
      (2 / 5 * G) = k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * (D : ℝ) / topH1 D G) ^ 4 / topH1 D G) *
        (2 / 5 * G) + k.ceta / (k.CD * k.CF) * (2 / 5 * G) := by ring
  have hG7 : G * (D : ℝ) ^ (7 / 15 : ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hGD.le (Real.rpow_nonneg hDpos.le (7 / 15 : ℝ))
    have e : (D : ℝ) ^ (-(7 / 15 : ℝ)) * (D : ℝ) ^ (7 / 15 : ℝ) = 1 := by
      rw [← Real.rpow_add hDpos]
      norm_num
    linarith
  have hD2'' : 4 / 5 * (k.ceta / (k.CD * k.CF)) ≤ (D : ℝ) ^ (7 / 15 : ℝ) := hD2 D hDD2
  have hsec : 4 / 5 * (k.ceta / (k.CD * k.CF)) * G ≤ (D : ℝ) ^ (7 / 15 : ℝ) * G :=
    mul_le_mul_of_nonneg_right hD2'' hG.le
  rw [hsplit, hkey]
  linarith

/-- The ratio `(2/5)(2 h₁/c_E)/h₂ = D^{-3/10}/250`, since `κ₂ = κ D^{3/10}`. -/
lemma topSmall_ratio_eq {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G) :
    2 / 5 * (2 * topH1 D G / frameCE) / topH2 D G = (D : ℝ) ^ (-(3 / 10 : ℝ)) / 250 := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hcE : frameCE ≠ 0 := (by linarith [frameCE_bounds'.1] : (0 : ℝ) < frameCE).ne'
  have hk1 : (D : ℝ) ^ (1 / 15 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hDpos _).ne'
  have hk3 : (D : ℝ) ^ (3 / 10 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hDpos _).ne'
  have e : (D : ℝ) ^ (11 / 30 : ℝ) = (D : ℝ) ^ (1 / 15 : ℝ) * (D : ℝ) ^ (3 / 10 : ℝ) := by
    rw [← Real.rpow_add hDpos]
    norm_num
  rw [Real.rpow_neg hDpos.le]
  unfold topH1 topH2 topKappa2 topKappa
  rw [e]
  field_simp
  ring

/-- `(2/5)(2 h₁/c_E) ≤ D^{-2/5}/1060` for `G < D^{-7/15}`. -/
lemma topSmall_Q_le {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) :
    2 / 5 * (2 * topH1 D G / frameCE) ≤ (D : ℝ) ^ (-(2 / 5 : ℝ)) / 1060 := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hc := frameCE_bounds'.1
  have hκ : 0 ≤ topKappa D := by
    unfold topKappa
    exact Real.rpow_nonneg hDpos.le _
  have hκG : topKappa D * G ≤ (D : ℝ) ^ (-(2 / 5 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hGD.le hκ
    have e : topKappa D * (D : ℝ) ^ (-(7 / 15 : ℝ)) = (D : ℝ) ^ (-(2 / 5 : ℝ)) := by
      unfold topKappa
      rw [← Real.rpow_add hDpos]
      norm_num
    linarith
  have hQ : 2 / 5 * (2 * topH1 D G / frameCE) = topKappa D * G / (100 * frameCE) := by
    unfold topH1
    ring
  have hpos : 0 ≤ topKappa D * G := mul_nonneg hκ hG.le
  have hle : topKappa D * G / (100 * frameCE) ≤ topKappa D * G / 1060 :=
    div_le_div_of_nonneg_left hpos (by norm_num) (by linarith)
  rw [hQ]
  linarith

/-- The `ρ` of Lemma 4.8 of the paper at the top is at most `1/100` for large `D`. -/
lemma eventually_rho2 (hk : k.Valid) {c1 : ℝ} (hc1 : 0 < c1) (hc1' : c1 ≤ 1 / 100) :
    ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → exp (-(D : ℝ) ^ c1) ≤ G →
      G < (D : ℝ) ^ (-(7 / 15 : ℝ)) →
      k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * D / topH2 D G) ^ 4 / topH2 D G + 1) *
        (2 / 5 * (2 * topH1 D G / frameCE)) ≤ 1 / 100 := by
  have hKa : 0 < k.ceta / (k.CD * k.CF) := by
    have h1 := hk.pos.1
    have h2 : (15 : ℝ) ≤ k.CD := hk.R2
    have h3 : (1 : ℝ) ≤ k.CF := hk.pos.2.2
    exact div_pos h1 (mul_pos (by linarith) (by linarith))
  obtain ⟨D1, hD1⟩ := eventually_polylog_le (2 * (k.ceta / (k.CD * k.CF) * √k.Chor * 4 ^ 4))
    (2 + 1 / c1) (-(3 / 10)) 0 c1 4 (by push_cast; linarith)
  obtain ⟨D2, hD2⟩ := eventually_le_rpow (k.ceta / (k.CD * k.CF)) (ε := 2 / 5) (by norm_num)
  refine ⟨max (max D1 D2) 2, fun D hD G hG hG1 hexp hGD => ?_⟩
  have hD2' : 2 ≤ D := le_trans (le_max_right _ _) hD
  have hD1' : 1 ≤ D := by omega
  have hDD1 : D1 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hDD2 : D2 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD2'
  have hDpos : (0 : ℝ) < D := by linarith
  have hh2pos : 0 < topH2 D G := topH2_pos hD1' hG
  have hh2le : topH2 D G ≤ 1 := topSizes_H2_le_one hD1' hGD
  have hL2nonneg : 0 ≤ log (2 * (D : ℝ) / topH2 D G) :=
    Real.log_nonneg (by linarith [two_le_ratio hD1' hh2pos hh2le])
  have hL2le : log (2 * (D : ℝ) / topH2 D G) ≤ 4 * log (2 * (D : ℝ) / G) := logH2_le hD1' hG hG1
  have hℓ1 : 1 ≤ log (2 * (D : ℝ) / G) := one_le_ell hD2' hG hG1
  have hℓ : log (2 * (D : ℝ) / G) ≤ (2 + 1 / c1) * (D : ℝ) ^ c1 := ell_le_rpow hc1 hD1' hG hexp
  have hpoly := hD1 D hDD1 (log (2 * (D : ℝ) / G)) (by linarith) hℓ
  rw [Real.rpow_zero] at hpoly
  have hL4 : log (2 * (D : ℝ) / topH2 D G) ^ 4 ≤ (4 * log (2 * (D : ℝ) / G)) ^ 4 :=
    pow_le_pow_left₀ hL2nonneg hL2le 4
  rw [mul_pow] at hL4
  have hsplit : k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * (D : ℝ) / topH2 D G) ^ 4 / topH2 D G + 1) *
      (2 / 5 * (2 * topH1 D G / frameCE)) =
      k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * (D : ℝ) / topH2 D G) ^ 4 / topH2 D G) *
        (2 / 5 * (2 * topH1 D G / frameCE)) +
      k.ceta / (k.CD * k.CF) * (2 / 5 * (2 * topH1 D G / frameCE)) := by
    ring
  have hkeyA : k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * (D : ℝ) / topH2 D G) ^ 4 / topH2 D G) *
      (2 / 5 * (2 * topH1 D G / frameCE)) =
      k.ceta / (k.CD * k.CF) * √k.Chor * log (2 * (D : ℝ) / topH2 D G) ^ 4 *
        ((D : ℝ) ^ (-(3 / 10 : ℝ)) / 250) := by
    rw [← topSmall_ratio_eq hD1' hG]
    ring
  have hKaCh : 0 ≤ k.ceta / (k.CD * k.CF) * √k.Chor := mul_nonneg hKa.le (Real.sqrt_nonneg _)
  have hpw : 0 ≤ (D : ℝ) ^ (-(3 / 10 : ℝ)) / 250 :=
    div_nonneg (Real.rpow_nonneg hDpos.le _) (by norm_num)
  have hTA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL4 hKaCh) hpw
  have hD2'' : k.ceta / (k.CD * k.CF) ≤ (D : ℝ) ^ (2 / 5 : ℝ) := hD2 D hDD2
  have hM1 : (D : ℝ) ^ (2 / 5 : ℝ) * (D : ℝ) ^ (-(2 / 5 : ℝ)) = 1 := by
    rw [← Real.rpow_add hDpos]
    norm_num
  have hKaM : k.ceta / (k.CD * k.CF) * (D : ℝ) ^ (-(2 / 5 : ℝ)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hD2'' (Real.rpow_nonneg hDpos.le (-(2 / 5 : ℝ)))
    linarith
  have hTB : k.ceta / (k.CD * k.CF) * (2 / 5 * (2 * topH1 D G / frameCE)) ≤
      k.ceta / (k.CD * k.CF) * ((D : ℝ) ^ (-(2 / 5 : ℝ)) / 1060) :=
    mul_le_mul_of_nonneg_left (topSmall_Q_le hD1' hG hGD) hKa.le
  rw [hsplit, hkeyA]
  linarith

lemma topSmall_rpow_five {D : ℕ} (hD : 1 ≤ D) : ((D : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = D := by
  have hDpos : (0 : ℝ) < D := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]
  norm_num

lemma topSmall_s_sq {D : ℕ} (hD : 1 ≤ D) : (1 / topKappa D) ^ 2 = (D : ℝ) ^ (-(2 / 15 : ℝ)) := by
  have hDpos : (0 : ℝ) < D := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  unfold topKappa
  rw [Real.rpow_neg hDpos.le, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]
  norm_num

lemma topSmall_D_mul {D : ℕ} (hD : 1 ≤ D) :
    (D : ℝ) * (D : ℝ) ^ (-(2 / 15 : ℝ)) = (D : ℝ) ^ (13 / 15 : ℝ) := by
  have hDpos : (0 : ℝ) < D := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have e : (D : ℝ) ^ (13 / 15 : ℝ) = (D : ℝ) ^ (1 : ℝ) * (D : ℝ) ^ (-(2 / 15 : ℝ)) := by
    rw [← Real.rpow_add hDpos]
    norm_num
  rw [e, Real.rpow_one]

/-- The regime (R) of the top parameters for large `D`. -/
lemma eventually_regime (hk : k.Valid) (hH : k.HorizonOK) {c1 : ℝ} (hc1 : 0 < c1)
    (hc1' : c1 ≤ 1 / (200 * (a + 3))) :
    ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → exp (-(D : ℝ) ^ c1) ≤ G →
      G < (D : ℝ) ^ (-(7 / 15 : ℝ)) → Regime (topP k C a D G) := by
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hpos : (0 : ℝ) < 200 * ((a : ℝ) + 3) := by positivity
  have hac : ((a : ℝ) + 3) * c1 ≤ 1 / 200 := by
    have h := (le_div_iff₀ hpos).1 hc1'
    linarith
  have hac0 : 0 ≤ (a : ℝ) * c1 := mul_nonneg ha0 hc1.le
  have hc600 : c1 ≤ 1 / 600 := by linarith
  obtain ⟨n0, hn0⟩ := regime_of_bounds 1
  obtain ⟨E1, hE1⟩ := eventually_polylog_le (topAD k) (2 + 1 / c1) 1 (6 / 5) c1 3 (by norm_num; linarith)
  obtain ⟨E2, hE2⟩ := eventually_polylog_le (topAR k C a) (2 + 1 / c1) (4 / 5) 1 c1 (a + 3)
    (by push_cast; linarith)
  obtain ⟨E3, hE3⟩ := eventually_polylog_le (topAD k) (2 + 1 / c1) (1 / 5) (6 / 25) c1 3
    (by norm_num; linarith)
  obtain ⟨E4, hE4⟩ := eventually_polylog_le ((topAD k) ^ 5) (2 + 1 / c1) (13 / 15) (49 / 50) c1 15
    (by norm_num; linarith)
  refine ⟨n0 + E1 + E2 + E3 + E4 + 2, fun D hD G hG hG1 hexp hGD => ?_⟩
  have hD2 : 2 ≤ D := by omega
  have hD1 : 1 ≤ D := by omega
  have hnD : n0 ≤ D := by omega
  have hDE1 : E1 ≤ D := by omega
  have hDE2 : E2 ≤ D := by omega
  have hDE3 : E3 ≤ D := by omega
  have hDE4 : E4 ≤ D := by omega
  have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD2
  have hDpos : (0 : ℝ) < D := by linarith
  have hDr1 : (1 : ℝ) ≤ D := by linarith
  have hℓ1 : 1 ≤ log (2 * (D : ℝ) / G) := one_le_ell hD2 hG hG1
  have hℓ0 : 0 ≤ log (2 * (D : ℝ) / G) := by linarith
  have hℓ : log (2 * (D : ℝ) / G) ≤ (2 + 1 / c1) * (D : ℝ) ^ c1 := ell_le_rpow hc1 hD1 hG hexp
  have hR0 := rpow_le_topR0 (C := C) (a := a) hk hD1 hG hGD
  have hRpos := topR0_pos (C := C) (a := a) hk hD1 hG hGD
  have hD1pos := topD1_pos hk hD1 G
  have hDle : (D : ℝ) ≤ topD1 k D G :=
    (D1_bounds hk hH hD1 (topH1_pos hD1 hG) (topSizes_H1_le_one hD1 hG hGD)).1
  have hD1le : topD1 k D G ≤ (D : ℝ) ^ (6 / 5 : ℝ) := by
    have h1 := topD1_le_ell hk hH hD1 hG hG1 hGD
    have h2 := hE1 D hDE1 (log (2 * (D : ℝ) / G)) hℓ0 hℓ
    rw [Real.rpow_one] at h2
    linarith
  have hRle : topR0 k C a D G ≤ D := by
    have h1 := topR0_le_ell (C := C) (a := a) hk hH hD1 hG hG1 hGD (one_le_ell hD2 hG hG1)
    have h2 := hE2 D hDE2 (log (2 * (D : ℝ) / G)) hℓ0 hℓ
    rw [Real.rpow_one] at h2
    linarith
  have hr0 : 0 ≤ topD1 k D G / topR0 k C a D G := div_nonneg hD1pos.le hRpos.le
  have hr_le : topD1 k D G / topR0 k C a D G ≤ (D : ℝ) ^ (6 / 25 : ℝ) := by
    have h1 := topRatio_le_ell (C := C) (a := a) hk hH hD1 hG hG1 hGD
    have h2 := hE3 D hDE3 (log (2 * (D : ℝ) / G)) hℓ0 hℓ
    linarith
  have hr5 : (topD1 k D G / topR0 k C a D G) ^ 5 * (1 / topKappa D) ^ 2 ≤ (D : ℝ) ^ (49 / 50 : ℝ) := by
    have h1 := topRatio_le_ell (C := C) (a := a) hk hH hD1 hG hG1 hGD
    have h5 := pow_le_pow_left₀ hr0 h1 5
    have hX : (topAD k * (D : ℝ) ^ (1 / 5 : ℝ) * log (2 * (D : ℝ) / G) ^ 3) ^ 5 =
        topAD k ^ 5 * (D : ℝ) * log (2 * (D : ℝ) / G) ^ 15 := by
      rw [mul_pow, mul_pow, topSmall_rpow_five hD1]
      ring
    rw [hX] at h5
    have hs := topSmall_s_sq hD1
    calc (topD1 k D G / topR0 k C a D G) ^ 5 * (1 / topKappa D) ^ 2
        ≤ topAD k ^ 5 * (D : ℝ) * log (2 * (D : ℝ) / G) ^ 15 * (1 / topKappa D) ^ 2 :=
          mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
      _ = topAD k ^ 5 * log (2 * (D : ℝ) / G) ^ 15 * ((D : ℝ) * (D : ℝ) ^ (-(2 / 15 : ℝ))) := by
          rw [hs]
          ring
      _ = topAD k ^ 5 * (D : ℝ) ^ (13 / 15 : ℝ) * log (2 * (D : ℝ) / G) ^ 15 := by
          rw [topSmall_D_mul hD1]
          ring
      _ ≤ (D : ℝ) ^ (49 / 50 : ℝ) := hE4 D hDE4 (log (2 * (D : ℝ) / G)) hℓ0 hℓ
  have hκ1 : 1 ≤ topKappa D := one_le_topKappa hD1
  have hκpos : 0 < topKappa D := by linarith
  have hs_pos : 0 < 1 / topKappa D := div_pos one_pos hκpos
  have hs_le : 1 / topKappa D ≤ 1 := by
    rw [div_le_one hκpos]
    exact hκ1
  have hlag : 1 / (1 / topKappa D) ≤ (D : ℝ) ^ (1 / 4 : ℝ) := by
    rw [one_div_one_div]
    unfold topKappa
    exact Real.rpow_le_rpow_of_exponent_le hDr1 (by norm_num)
  have hR3 : (D : ℝ) ^ (3 / 4 : ℝ) ≤ topR0 k C a D G :=
    (Real.rpow_le_rpow_of_exponent_le hDr1 (by norm_num)).trans hR0
  have hRD : topR0 k C a D G ≤ topD1 k D G := hRle.trans hDle
  exact hn0 (topP k C a D G) hnD hG hG1 hs_pos hs_le hlag (Real.sqrt_pos.2 (by norm_num)) le_rfl hR3 hRD
    (by rw [one_mul]; exact hD1le) (by rw [one_mul]; exact hr_le) (by rw [one_mul]; exact hr5)
    (topC0_ge' (√2) (topR0 k C a D G) G D) (topC0_ge (√2) (topR0 k C a D G) G D)
    (topM_ge (topD1 k D G / topR0 k C a D G)) (topM_ge' (topD1 k D G / topR0 k C a D G)) rfl topCpad_ge

/-- A natural power of `D` eventually exceeds any constant. -/
lemma topSmall_eventually_pow (K : ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → K ≤ (D : ℝ) ^ n := by
  obtain ⟨D0, hD0⟩ := eventually_le_rpow K (ε := (n : ℝ)) (by exact_mod_cast hn)
  refine ⟨D0, fun D hD => ?_⟩
  have h := hD0 D hD
  rwa [Real.rpow_natCast] at h

/-- The oracle calls times the confidence are small for large `D`. -/
lemma eventually_ntot (hk : k.Valid) (hH : k.HorizonOK) {c1 : ℝ} (hc1 : 0 < c1)
    (hc1' : c1 ≤ 1 / (200 * (a + 3))) :
    ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → exp (-(D : ℝ) ^ c1) ≤ G →
      G < (D : ℝ) ^ (-(7 / 15 : ℝ)) →
      ((topP k C a D G).Ntot + 3) * topDelta D G ≤ 1 / 1000 ∧
        (topD1 k D G / topR0 k C a D G) ^ 2 * ((topP k C a D G).Ntot * topDelta D G) ≤ 1 := by
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hpos : (0 : ℝ) < 200 * ((a : ℝ) + 3) := by positivity
  have hac : ((a : ℝ) + 3) * c1 ≤ 1 / 200 := by
    have h := (le_div_iff₀ hpos).1 hc1'
    linarith
  have hac0 : 0 ≤ (a : ℝ) * c1 := mul_nonneg ha0 hc1.le
  have hc600 : c1 ≤ 1 / 600 := by linarith
  obtain ⟨E1, hE1⟩ := eventually_polylog_le (topAD k) (2 + 1 / c1) (1 / 5) 1 c1 3
    (by norm_num; linarith)
  obtain ⟨E2, hE2⟩ := topSmall_eventually_pow 400000000000 4 (by norm_num)
  refine ⟨E1 + E2 + 2, fun D hD G hG hG1 hexp hGD => ?_⟩
  have hD2 : 2 ≤ D := by omega
  have hD1 : 1 ≤ D := by omega
  have hDE1 : E1 ≤ D := by omega
  have hDE2 : E2 ≤ D := by omega
  have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD2
  have hDpos : (0 : ℝ) < D := by linarith
  have hDne : (D : ℝ) ≠ 0 := hDpos.ne'
  have hDr1 : (1 : ℝ) ≤ D := by linarith
  have hℓ0 : 0 ≤ log (2 * (D : ℝ) / G) := by linarith [one_le_ell hD2 hG hG1]
  have hℓ : log (2 * (D : ℝ) / G) ≤ (2 + 1 / c1) * (D : ℝ) ^ c1 := ell_le_rpow hc1 hD1 hG hexp
  have hD4 : (400000000000 : ℝ) ≤ (D : ℝ) ^ 4 := hE2 D hDE2
  have hr0 : 0 ≤ topD1 k D G / topR0 k C a D G :=
    div_nonneg (topD1_pos hk hD1 G).le (topR0_pos (C := C) (a := a) hk hD1 hG hGD).le
  have hrD : topD1 k D G / topR0 k C a D G ≤ (D : ℝ) := by
    have h1 := topRatio_le_ell (C := C) (a := a) hk hH hD1 hG hG1 hGD
    have h2 := hE1 D hDE1 (log (2 * (D : ℝ) / G)) hℓ0 hℓ
    rw [Real.rpow_one] at h2
    linarith
  have hN := topP_Ntot_le (C := C) (a := a) hk hD1 hG hGD
  have hr2 : (topD1 k D G / topR0 k C a D G) ^ 2 ≤ (D : ℝ) ^ 2 := pow_le_pow_left₀ hr0 hrD 2
  have hs2 : √(2 : ℝ) ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h8 : 8 * √2 * (topD1 k D G / topR0 k C a D G) ≤ 12 * (topD1 k D G / topR0 k C a D G) :=
    mul_le_mul_of_nonneg_right (by linarith) hr0
  have hDD : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
  have hD2sq : (1 : ℝ) ≤ (D : ℝ) ^ 2 := one_le_pow₀ hDr1
  have hNt3 : ((topP k C a D G).Ntot : ℝ) + 3 ≤ 392000 * (D : ℝ) ^ 2 := by
    linarith [hN, h8, hr2, hrD, hDD, hD2sq]
  have hδ0 : 0 ≤ topDelta D G := div_nonneg hG.le (pow_nonneg hDpos.le 6)
  have hD6 : (D : ℝ) ^ 6 = (D : ℝ) ^ 2 * (D : ℝ) ^ 4 := by ring
  have key1 : 392000 * (D : ℝ) ^ 2 * topDelta D G ≤ 1 / 1000 := by
    unfold topDelta
    rw [show 392000 * (D : ℝ) ^ 2 * (G / (D : ℝ) ^ 6) = 392000 * G / (D : ℝ) ^ 4 by
      rw [hD6]
      field_simp]
    rw [div_le_iff₀ (pow_pos hDpos 4)]
    linarith
  have hD2big : (392000 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith [hD4, sq_nonneg (D : ℝ)]
  have hN0 : (0 : ℝ) ≤ ((topP k C a D G).Ntot : ℝ) := Nat.cast_nonneg _
  have hNδ : ((topP k C a D G).Ntot : ℝ) * topDelta D G ≤ 392000 * (D : ℝ) ^ 2 * topDelta D G :=
    mul_le_mul_of_nonneg_right (by linarith [hNt3]) hδ0
  have key2 : (D : ℝ) ^ 2 * (392000 * (D : ℝ) ^ 2 * topDelta D G) ≤ 1 := by
    unfold topDelta
    rw [show (D : ℝ) ^ 2 * (392000 * (D : ℝ) ^ 2 * (G / (D : ℝ) ^ 6)) = 392000 * G / (D : ℝ) ^ 2 by
      rw [hD6]
      field_simp]
    rw [div_le_iff₀ (pow_pos hDpos 2)]
    linarith
  have hA : ((topP k C a D G).Ntot + 3 : ℝ) * topDelta D G ≤ 392000 * (D : ℝ) ^ 2 * topDelta D G :=
    mul_le_mul_of_nonneg_right hNt3 hδ0
  refine ⟨by linarith [hA, key1], ?_⟩
  calc (topD1 k D G / topR0 k C a D G) ^ 2 * (((topP k C a D G).Ntot : ℝ) * topDelta D G)
      ≤ (D : ℝ) ^ 2 * (392000 * (D : ℝ) ^ 2 * topDelta D G) :=
        mul_le_mul hr2 hNδ (mul_nonneg hN0 hδ0) (sq_nonneg _)
    _ ≤ 1 := key2

/-- The failure budget of the run for large `D`. -/
lemma eventually_fail (hk : k.Valid) (hH : k.HorizonOK) {c1 : ℝ} (hc1 : 0 < c1)
    (hc1' : c1 ≤ 1 / (200 * (a + 3))) :
    ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → exp (-(D : ℝ) ^ c1) ≤ G →
      G < (D : ℝ) ^ (-(7 / 15 : ℝ)) →
      max C 0 / topN1 k D G + max C 0 / topN2 k D G + ((topP k C a D G).Ntot + 3) * topDelta D G ≤ 29 / 1000 := by
  obtain ⟨E1, hE1⟩ := eventually_ntot (C := C) (a := a) hk hH hc1 hc1'
  obtain ⟨E2, hE2⟩ := topSmall_eventually_pow (10000 * max C 0 / k.Chor) 3 (by norm_num)
  refine ⟨E1 + E2 + 2, fun D hD G hG hG1 hexp hGD => ?_⟩
  have hD2 : 2 ≤ D := by omega
  have hD1 : 1 ≤ D := by omega
  have hDE1 : E1 ≤ D := by omega
  have hDE2 : E2 ≤ D := by omega
  have hNt := (hE1 D hDE1 G hG hG1 hexp hGD).1
  have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD2
  have hDpos : (0 : ℝ) < D := by linarith
  have hC : 0 < k.Chor := chor_pos hH
  have hY : 0 < k.Chor * (D : ℝ) ^ 3 := mul_pos hC (pow_pos hDpos 3)
  have hpow : 10000 * max C 0 / k.Chor ≤ (D : ℝ) ^ 3 := hE2 D hDE2
  have hpow' : 10000 * max C 0 ≤ k.Chor * (D : ℝ) ^ 3 := by
    have h := (div_le_iff₀ hC).1 hpow
    linarith
  have hu0 : 0 ≤ max C 0 / (k.Chor * (D : ℝ) ^ 3) := div_nonneg (le_max_right _ _) hY.le
  have hu1 : max C 0 / (k.Chor * (D : ℝ) ^ 3) ≤ 1 / 10000 := by
    rw [div_le_iff₀ hY]
    linarith
  have hN1 : max C 0 / topN1 k D G ≤ 256 * topH1 D G ^ 2 * (max C 0 / (k.Chor * (D : ℝ) ^ 3)) := by
    have h := inv_topN1_le hH hD1 hG hGD
    have hT : topN1 k D G = (anchorHorizon k D (topH1 D G) : ℝ) := rfl
    calc max C 0 / topN1 k D G = max C 0 * (1 / (anchorHorizon k D (topH1 D G) : ℝ)) := by
          rw [hT, div_eq_mul_one_div (max C 0)]
      _ ≤ max C 0 * (256 * topH1 D G ^ 2 / (k.Chor * (D : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left h (le_max_right _ _)
      _ = 256 * topH1 D G ^ 2 * (max C 0 / (k.Chor * (D : ℝ) ^ 3)) := by ring
  have hN2 : max C 0 / topN2 k D G ≤ 256 * topH2 D G ^ 2 * (max C 0 / (k.Chor * (D : ℝ) ^ 3)) := by
    have h := inv_topN2_le hH hD1 hG hGD
    have hT : topN2 k D G = (anchorHorizon k D (topH2 D G) : ℝ) := rfl
    calc max C 0 / topN2 k D G = max C 0 * (1 / (anchorHorizon k D (topH2 D G) : ℝ)) := by
          rw [hT, div_eq_mul_one_div (max C 0)]
      _ ≤ max C 0 * (256 * topH2 D G ^ 2 / (k.Chor * (D : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left h (le_max_right _ _)
      _ = 256 * topH2 D G ^ 2 * (max C 0 / (k.Chor * (D : ℝ) ^ 3)) := by ring
  have hh1 := (topH1_bounds hD1 hG hGD).2
  have hh1sq : topH1 D G ^ 2 ≤ 1 / 6400 := by
    have h0 := (topH1_pos hD1 hG).le
    calc topH1 D G ^ 2 ≤ (1 / 80) ^ 2 := pow_le_pow_left₀ h0 hh1 2
      _ = 1 / 6400 := by norm_num
  have hh2sq : topH2 D G ^ 2 ≤ 1 := by
    have h0 := (topH2_pos hD1 hG).le
    have h1 := topSizes_H2_le_one hD1 hGD
    calc topH2 D G ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 1 := one_pow 2
  have t1 : topH1 D G ^ 2 * (max C 0 / (k.Chor * (D : ℝ) ^ 3)) ≤
      1 / 6400 * (max C 0 / (k.Chor * (D : ℝ) ^ 3)) :=
    mul_le_mul_of_nonneg_right hh1sq hu0
  have t2 : topH2 D G ^ 2 * (max C 0 / (k.Chor * (D : ℝ) ^ 3)) ≤
      1 * (max C 0 / (k.Chor * (D : ℝ) ^ 3)) :=
    mul_le_mul_of_nonneg_right hh2sq hu0
  have hfail : max C 0 / topN1 k D G + max C 0 / topN2 k D G ≤ 257 / 10000 := by
    linarith [hN1, hN2, t1, t2, hu1]
  linarith [hfail, hNt]

end BcoDim.Oct30.TopOct
