/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Lead
public import Mathlib.Tactic.Lemma

/-! # Lemma 7.14 of the paper: the lead of the kept parts summed over a run

At a stage `j`, Lemma 7.12 of the paper bounds the lead `ℓ j` by `2 Λ j` plus the frame terms, and Lemma 7.13 of the
paper bounds `Λ j`. Completing the squares in the stage's `w j` and multiplying by `lam` gives
`lam ℓ j ≤ 2 lam Z j + Q` with one constant `Q` for the whole run. Summing over the `k + 1` stages and using
`k + 1 ≤ K` gives `LeadSumSpec`.
-/

public section

open Finset

namespace BcoDim.Count

/-- One stage of Lemma 7.14 of the paper on reals: `lam * l ≤ 2 * lam * Z + Q`. -/
private lemma leadSum_term (lam κf ε Lc lev Nmax cm P Lm l Λ Z N c p L t : ℝ)
    (hlam : 0 < lam) (hε : 0 < ε)
    (hl : l = 2 * Λ + κf / lam ^ 2 * Lc + (c + ε * t) * p)
    (hΛ : Λ ≤ Z + N / lam + κf / lam ^ 2 * lev + (c + L) * t - ε * t ^ 2)
    (hN : 0 ≤ N ∧ N ≤ Nmax) (hc : 0 ≤ c ∧ c ≤ cm) (hp : 0 ≤ p ∧ lam * p ≤ P)
    (hL : 0 ≤ L ∧ L ≤ Lm) :
    lam * l ≤ 2 * lam * Z + (2 * Nmax + κf / lam * (2 * lev + Lc) + 2 * cm * P + lam * cm ^ 2 / ε
      + ε * P ^ 2 / (4 * lam) + lam * Lm ^ 2 / ε) := by
  obtain ⟨hN0, hNm⟩ := hN
  obtain ⟨hc0, hcm⟩ := hc
  obtain ⟨hp0, hpP⟩ := hp
  obtain ⟨hL0, hLm⟩ := hL
  have hlp : 0 ≤ lam * p := mul_nonneg hlam.le hp0
  have hP0 : 0 ≤ P := le_trans hlp hpP
  have hcm0 : 0 ≤ cm := le_trans hc0 hcm
  have hLm0 : 0 ≤ Lm := le_trans hL0 hLm
  have hε0 : ε ≠ 0 := hε.ne'
  have hlam0 : lam ≠ 0 := hlam.ne'
  -- completing the squares in `t`
  have sq1 : 2 * L * t - ε * t ^ 2 ≤ L ^ 2 / ε := by
    rw [le_div_iff₀ hε]
    nlinarith [sq_nonneg (L - ε * t)]
  have sq2 : (2 * c + ε * p) * t - ε * t ^ 2 ≤ c ^ 2 / ε + c * p + ε * p ^ 2 / 4 := by
    have h : ε * ((2 * c + ε * p) * t - ε * t ^ 2) ≤ (2 * c + ε * p) ^ 2 / 4 := by
      nlinarith [sq_nonneg (2 * c + ε * p - 2 * ε * t)]
    have e : (2 * c + ε * p) ^ 2 / 4 / ε = c ^ 2 / ε + c * p + ε * p ^ 2 / 4 := by
      field_simp
      ring
    rw [← e, le_div_iff₀ hε]
    linarith [h, mul_comm ε ((2 * c + ε * p) * t - ε * t ^ 2)]
  -- the stage bound on `ℓ`
  have hl_le : l ≤ 2 * Z + 2 * (N / lam) + κf / lam ^ 2 * (2 * lev + Lc) + 2 * c * p
      + c ^ 2 / ε + ε * p ^ 2 / 4 + L ^ 2 / ε := by
    rw [hl]
    linarith [sq1, sq2, hΛ]
  have hmain := mul_le_mul_of_nonneg_left hl_le hlam.le
  -- multiplying by `lam` and bounding each term by its maximum
  have e1 : lam * (2 * (N / lam)) = 2 * N := by
    field_simp
  have e2 : lam * (κf / lam ^ 2 * (2 * lev + Lc)) = κf / lam * (2 * lev + Lc) := by
    field_simp
  have eq : lam * (2 * Z + 2 * (N / lam) + κf / lam ^ 2 * (2 * lev + Lc) + 2 * c * p
      + c ^ 2 / ε + ε * p ^ 2 / 4 + L ^ 2 / ε)
      = 2 * lam * Z + (2 * N + κf / lam * (2 * lev + Lc) + 2 * c * (lam * p) + lam * (c ^ 2 / ε)
        + lam * (ε * p ^ 2 / 4) + lam * (L ^ 2 / ε)) := by
    linear_combination e1 + e2
  have b1 : 2 * N ≤ 2 * Nmax := by linarith
  have b2 : 2 * c * (lam * p) ≤ 2 * cm * P := by
    have h := mul_le_mul hcm hpP hlp hcm0
    calc 2 * c * (lam * p) = 2 * (c * (lam * p)) := by ring
      _ ≤ 2 * (cm * P) := by linarith
      _ = 2 * cm * P := by ring
  have hc2 : c ^ 2 ≤ cm ^ 2 := by nlinarith [mul_le_mul hcm hcm hc0 hcm0]
  have hL2 : L ^ 2 ≤ Lm ^ 2 := by nlinarith [mul_le_mul hLm hLm hL0 hLm0]
  have hp2 : (lam * p) ^ 2 ≤ P ^ 2 := by nlinarith [mul_le_mul hpP hpP hlp hP0]
  have b3 : lam * (c ^ 2 / ε) ≤ lam * cm ^ 2 / ε := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 hlam.le) hε.le
  have b4 : lam * (ε * p ^ 2 / 4) ≤ ε * P ^ 2 / (4 * lam) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hp2 hε.le]
  have b5 : lam * (L ^ 2 / ε) ≤ lam * Lm ^ 2 / ε := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 hlam.le) hε.le
  linarith [hmain, eq, b1, b2, b3, b4, b5]

/-- Lemma 7.14 of the paper on reals: the lead summed over the stages `0, ..., k` of a run of at most `K` stages. -/
theorem mul_sum_lead_le : LeadSumSpec := by
  intro k K ℓ Λ Z N cn pn L wn lam κf ε Lc lev Zs Nmax cm P Lm hlam hκf hε hLc hlev hkK hℓ hΛ hwn hN hcn hpn
    hL hZ
  have hN0 : 0 ≤ Nmax := le_trans (hN 0 (Nat.zero_le k)).1 (hN 0 (Nat.zero_le k)).2
  have hcm0 : 0 ≤ cm := le_trans (hcn 0 (Nat.zero_le k)).1 (hcn 0 (Nat.zero_le k)).2
  have hP0 : 0 ≤ P := le_trans (mul_nonneg hlam.le (hpn 0 (Nat.zero_le k)).1) (hpn 0 (Nat.zero_le k)).2
  have hLm0 : 0 ≤ Lm := le_trans (hL 0 (Nat.zero_le k)).1 (hL 0 (Nat.zero_le k)).2
  have hQ : 0 ≤ 2 * Nmax + κf / lam * (2 * lev + Lc) + 2 * cm * P + lam * cm ^ 2 / ε
      + ε * P ^ 2 / (4 * lam) + lam * Lm ^ 2 / ε := by
    have a1 : 0 ≤ κf / lam * (2 * lev + Lc) := mul_nonneg (div_nonneg hκf.le hlam.le) (by linarith)
    have a2 : 0 ≤ 2 * cm * P := mul_nonneg (mul_nonneg (by norm_num) hcm0) hP0
    have a3 : 0 ≤ lam * cm ^ 2 / ε := div_nonneg (mul_nonneg hlam.le (sq_nonneg _)) hε.le
    have a4 : 0 ≤ ε * P ^ 2 / (4 * lam) := div_nonneg (mul_nonneg hε.le (sq_nonneg _)) (by linarith)
    have a5 : 0 ≤ lam * Lm ^ 2 / ε := div_nonneg (mul_nonneg hlam.le (sq_nonneg _)) hε.le
    linarith
  set Q : ℝ := 2 * Nmax + κf / lam * (2 * lev + Lc) + 2 * cm * P + lam * cm ^ 2 / ε
      + ε * P ^ 2 / (4 * lam) + lam * Lm ^ 2 / ε with hQdef
  have hterm : ∀ j ∈ range (k + 1), lam * ℓ j ≤ 2 * lam * Z j + Q := by
    intro j hj
    have hjk : j ≤ k := by have := mem_range.mp hj; omega
    exact leadSum_term lam κf ε Lc lev Nmax cm P Lm (ℓ j) (Λ j) (Z j) (N j) (cn j) (pn j) (L j) (wn j)
      hlam hε (hℓ j hjk) (hΛ j hjk) (hN j hjk) (hcn j hjk) (hpn j hjk) (hL j hjk)
  have hsum : ∑ j ∈ range (k + 1), (2 * lam * Z j + Q)
      = 2 * lam * ∑ j ∈ range (k + 1), Z j + ((k : ℝ) + 1) * Q := by
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  have hKk : (k : ℝ) + 1 ≤ K := by exact_mod_cast hkK
  have hZs : 2 * lam * ∑ j ∈ range (k + 1), Z j ≤ 2 * lam * Zs :=
    mul_le_mul_of_nonneg_left hZ (by linarith)
  have hQK : ((k : ℝ) + 1) * Q ≤ K * Q := mul_le_mul_of_nonneg_right hKk hQ
  calc lam * ∑ j ∈ range (k + 1), ℓ j = ∑ j ∈ range (k + 1), lam * ℓ j := by rw [mul_sum]
    _ ≤ ∑ j ∈ range (k + 1), (2 * lam * Z j + Q) := sum_le_sum hterm
    _ = 2 * lam * ∑ j ∈ range (k + 1), Z j + ((k : ℝ) + 1) * Q := hsum
    _ ≤ 2 * lam * Zs + K * Q := by linarith

end BcoDim.Count
