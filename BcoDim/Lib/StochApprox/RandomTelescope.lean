/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Spec
public import Mathlib.Tactic.Lemma

/-!
# The randomised telescoping estimator: unbiasedness and moments

The level `Λ` of the randomised telescoping sum has law `P(Λ = l) = 2^{-(l+1)}` for `l < L` and
`P(Λ = L) = 2^{-L}`, so `P(Λ ≥ l) = 2^{-l}` for `l ≤ L`. Summing the telescoping estimator over
that law gives back the top level `ξ L`. The mean number of plays is `E 2^Λ = 1 + L/2`, and
`E 2^{Λ/2} ≤ 2.71`, the geometric series of `(√2/2)^k` being at most `1/(1 - √2/2)` in total
(McLeish 2011; Rhee and Glynn 2015).
-/

public section

namespace BcoDim.Lib

/-- One step of the telescoping sum: the coefficient `p = 2c` of the lower level and the
coefficient `c` of the upper level with `c t = 1` combine to the increment `d`. -/
private lemma rt_telescope_step {E : Type} [AddCommGroup E] [Module ℝ E] (c p t : ℝ) (x y s d : E)
    (hp : p = 2 * c) (hct : c * t = 1) (hxy : x + d = y) :
    x - p • s + c • s + c • (s + t • d) = y := by
  rw [← hxy, hp, smul_add, smul_smul, hct, one_smul]
  module

/-- The randomised telescoping sum is unbiased for the top level: `∑_{k ≤ L} P(Λ = k) S_k = ξ L`,
where `S_k = ξ 0 + ∑_{l=1}^{k} 2^l (ξ l - ξ (l-1))`. -/
theorem sum_rtLaw_smul_telescope : RtUnbiasedSpec := by
  intro E _ _ L ξ
  induction L with
  | zero => simp [rtLaw]
  | succ L ih =>
    have ha : ∀ k, k < L → rtLaw (L + 1) k = rtLaw L k := by
      intro k hk
      rw [rtLaw, rtLaw, ite_eq_left (by omega : k < L + 1), ite_eq_left hk]
    have hb : rtLaw (L + 1) L = (2 : ℝ)⁻¹ ^ (L + 1) := by
      rw [rtLaw, ite_eq_left (by omega : L < L + 1)]
    have hc : rtLaw (L + 1) (L + 1) = (2 : ℝ)⁻¹ ^ (L + 1) := by
      rw [rtLaw, ite_eq_right (by omega : ¬ (L + 1 < L + 1)), ite_eq_left rfl]
    have hd : rtLaw L L = (2 : ℝ)⁻¹ ^ L := by
      rw [rtLaw, ite_eq_right (lt_irrefl L), ite_eq_left rfl]
    have hsum : ∑ k ∈ Finset.range L, rtLaw (L + 1) k •
          (ξ 0 + ∑ l ∈ Finset.Icc 1 k, (2 : ℝ) ^ l • (ξ l - ξ (l - 1)))
        = ∑ k ∈ Finset.range L, rtLaw L k •
          (ξ 0 + ∑ l ∈ Finset.Icc 1 k, (2 : ℝ) ^ l • (ξ l - ξ (l - 1))) :=
      Finset.sum_congr rfl (fun k hk => by rw [ha k (Finset.mem_range.mp hk)])
    have hS : ξ 0 + ∑ l ∈ Finset.Icc 1 (L + 1), (2 : ℝ) ^ l • (ξ l - ξ (l - 1))
        = (ξ 0 + ∑ l ∈ Finset.Icc 1 L, (2 : ℝ) ^ l • (ξ l - ξ (l - 1)))
          + (2 : ℝ) ^ (L + 1) • (ξ (L + 1) - ξ L) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1), Nat.add_sub_cancel]
      abel
    have hp : (2 : ℝ)⁻¹ ^ L = 2 * (2 : ℝ)⁻¹ ^ (L + 1) := by
      rw [pow_succ]
      ring
    have hct : (2 : ℝ)⁻¹ ^ (L + 1) * (2 : ℝ) ^ (L + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum, hb, hc, hS]
    rw [Finset.sum_range_succ, hd] at ih
    rw [eq_sub_iff_add_eq.mpr ih]
    exact rt_telescope_step _ _ _ _ _ _ _ hp hct (by abel)

/-- The first moment of the level: `E 2^Λ = 1 + L/2`. -/
private lemma rt_first_moment (L : ℕ) :
    ∑ k ∈ Finset.range (L + 1), rtLaw L k * (2 : ℝ) ^ k = 1 + (L : ℝ) / 2 := by
  rw [Finset.sum_range_succ]
  have h1 : ∑ k ∈ Finset.range L, rtLaw L k * (2 : ℝ) ^ k
      = ∑ k ∈ Finset.range L, (2 : ℝ)⁻¹ := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < L := Finset.mem_range.mp hk
    have hxy : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    rw [rtLaw, ite_eq_left hk', pow_succ]
    linear_combination (2 : ℝ)⁻¹ * hxy
  have hL : rtLaw L L * (2 : ℝ) ^ L = 1 := by
    rw [rtLaw, ite_eq_right (lt_irrefl L), ite_eq_left rfl, ← mul_pow]
    norm_num
  rw [h1, hL, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- `√(2^k) = (√2)^k`. -/
private lemma sqrt_two_pow (k : ℕ) : Real.sqrt ((2 : ℝ) ^ k) = Real.sqrt 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Real.sqrt_mul (pow_nonneg (by norm_num) k) 2, ih, pow_succ]

/-- The geometric bound: for `0 ≤ r ≤ 0.7075`, `2⁻¹ ∑_{k<L} r^k + r^L ≤ 2.71`. -/
private lemma geom_moment_bound (r : ℝ) (L : ℕ) (hr0 : 0 ≤ r) (hr : r ≤ 0.7075) :
    2⁻¹ * ∑ k ∈ Finset.range L, r ^ k + r ^ L ≤ 2.71 := by
  have hS := geom_sum_mul r L
  have hSnn : 0 ≤ ∑ k ∈ Finset.range L, r ^ k :=
    Finset.sum_nonneg (fun k _ => pow_nonneg hr0 k)
  have hxL0 : 0 ≤ r ^ L := pow_nonneg hr0 L
  have hxL1 : r ^ L ≤ 1 := pow_le_one₀ hr0 (by linarith)
  nlinarith [mul_nonneg hSnn (show (0 : ℝ) ≤ 1 - r - 0.2925 by linarith)]

/-- The second moment: `E (2^{Λ/2}) ≤ 2.71`. -/
private lemma rt_second_moment (L : ℕ) :
    ∑ k ∈ Finset.range (L + 1), rtLaw L k * Real.sqrt ((2 : ℝ) ^ k) ≤ 2.71 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs : Real.sqrt 2 ≤ 1.415 := by nlinarith
  have hr : Real.sqrt 2 * 2⁻¹ ≤ 0.7075 := by linarith
  have hr0 : 0 ≤ Real.sqrt 2 * 2⁻¹ := by positivity
  have hterm : ∀ k, k < L → rtLaw L k * Real.sqrt ((2 : ℝ) ^ k)
      = 2⁻¹ * (Real.sqrt 2 * 2⁻¹) ^ k := by
    intro k hk
    rw [rtLaw, ite_eq_left hk, sqrt_two_pow]
    ring
  have hlast : rtLaw L L * Real.sqrt ((2 : ℝ) ^ L) = (Real.sqrt 2 * 2⁻¹) ^ L := by
    rw [rtLaw, ite_eq_right (lt_irrefl L), ite_eq_left rfl, sqrt_two_pow]
    ring
  have hsum : ∑ k ∈ Finset.range L, rtLaw L k * Real.sqrt ((2 : ℝ) ^ k)
      = ∑ k ∈ Finset.range L, 2⁻¹ * (Real.sqrt 2 * 2⁻¹) ^ k :=
    Finset.sum_congr rfl (fun k hk => hterm k (Finset.mem_range.mp hk))
  rw [Finset.sum_range_succ, hlast, hsum, ← Finset.mul_sum]
  exact geom_moment_bound _ L hr0 hr

/-- The mean number of plays of the randomised telescoping sum, `E 2^Λ = 1 + L/2`, and the
bound `E 2^{Λ/2} ≤ 2.71`. -/
theorem rtLaw_moments : RtLevelSpec := by
  intro L
  exact ⟨rt_first_moment L, rt_second_moment L⟩

end BcoDim.Lib
