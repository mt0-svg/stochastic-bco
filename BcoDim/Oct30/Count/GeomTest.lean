/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.ValueTest

@[expose] public section

/-!
# The value test with geometric levels

Case S: every value test of Case S of Lemma 7.7 of the paper (the checks between inner octaves, the test of
Lemma 7.6 of the paper, the final test) is the multi-level test with the
half-widths `w_k = w₀/2^k` and `n_k = ⌈m 4^k/w₀²⌉` reads at level `k ≤ L` (`geomVP`), so that `n_k w_k² ≥ m` and its
bill is uniform in the point read: level `k ≥ 1` is read on the good event only for a value within `4 w_k` of `lo`,
and level `0` costs `n_0 ≤ m/w₀² + 1` reads.

* `geomVP_not_good_le`: under every noise of the class N3 the good event fails with probability at most
  `2 (L + 1) exp(-m/2)`;
* `geomVP_hL`: `lo ≤ hi - 2 w_L` once `2 w₀/2^L ≤ hi - lo`;
* `geomVP_N_le`: at most `m 4^{L+1}/(3 w₀²) + L + 1` reads in all;
* `geomVP_bill_le`: for a bill `x ≤ v + c` at a value `v` (the test reads `v`, the bill is `x`), `x ≤ b_max` and
  `0 ≤ lo + c`, the bound of `vtest_ecostN_le` is at most
  `(m/w₀² + 1) b_max⁺ + (4/3) m (lo + c) 4^L/w₀² + 8 m 2^L/w₀ + L (lo + c) + 4 w₀ + N b_max⁺ δ`.
-/

open MeasureTheory Real
open scoped ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30

/-- The value test with geometric levels: half-widths `w₀/2^k` and `⌈m (2^k)²/w₀²⌉` reads at level `k ≤ L`. -/
noncomputable def geomVP (lo hi w0 m : ℝ) (L : ℕ) : VTestPar where
  L := L
  n := fun k => ⌈m * (2 ^ k) ^ 2 / w0 ^ 2⌉₊
  w := fun k => w0 / 2 ^ k
  lo := lo
  hi := hi

variable {lo hi w0 m : ℝ} {L : ℕ}

lemma geomVP_n_ne (hm : 0 < m) (hw0 : 0 < w0) (k : ℕ) : (geomVP lo hi w0 m L).n k ≠ 0 := by
  show ⌈m * (2 ^ k) ^ 2 / w0 ^ 2⌉₊ ≠ 0
  exact (Nat.ceil_pos.2 (by positivity)).ne'

lemma geomVP_w_nonneg (hw0 : 0 ≤ w0) (k : ℕ) : 0 ≤ (geomVP lo hi w0 m L).w k := by
  show 0 ≤ w0 / 2 ^ k
  positivity

lemma geomVP_hL (h : 2 * (w0 / 2 ^ L) ≤ hi - lo) :
    (geomVP lo hi w0 m L).lo ≤ (geomVP lo hi w0 m L).hi - 2 * (geomVP lo hi w0 m L).w (geomVP lo hi w0 m L).L := by
  show lo ≤ hi - 2 * (w0 / 2 ^ L)
  linarith

lemma geomVP_n_le (hm : 0 ≤ m) (k : ℕ) :
    ((geomVP lo hi w0 m L).n k : ℝ) ≤ m * (2 ^ k) ^ 2 / w0 ^ 2 + 1 := by
  show (⌈m * (2 ^ k) ^ 2 / w0 ^ 2⌉₊ : ℝ) ≤ m * (2 ^ k) ^ 2 / w0 ^ 2 + 1
  exact (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hm (by positivity)) (by positivity))).le

lemma geomVP_nw (hw0 : 0 < w0) (k : ℕ) :
    m ≤ (geomVP lo hi w0 m L).n k * (geomVP lo hi w0 m L).w k ^ 2 := by
  show m ≤ (⌈m * (2 ^ k) ^ 2 / w0 ^ 2⌉₊ : ℝ) * (w0 / 2 ^ k) ^ 2
  have h := Nat.le_ceil (m * (2 ^ k) ^ 2 / w0 ^ 2)
  have e : m = m * (2 ^ k) ^ 2 / w0 ^ 2 * (w0 / 2 ^ k) ^ 2 := by field_simp
  calc m = m * (2 ^ k) ^ 2 / w0 ^ 2 * (w0 / 2 ^ k) ^ 2 := e
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

/-- The good event of the test fails with probability at most `2 (L + 1) exp(-m/2)` under every noise of N3. -/
theorem geomVP_not_good_le (hm : 0 < m) (hw0 : 0 < w0) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    noiseOf N {z | ¬ (geomVP lo hi w0 m L).Good z} ≤ 2 * (L + 1) * ENNReal.ofReal (exp (-m / 2)) := by
  have h := (geomVP lo hi w0 m L).noiseOf_not_good_le hN (fun k _ => geomVP_n_ne hm hw0 k)
    (fun k _ => geomVP_w_nonneg hw0.le k)
  refine h.trans ?_
  have hk : ∀ k ∈ Finset.range ((geomVP lo hi w0 m L).L + 1),
      2 * ENNReal.ofReal (exp (-((geomVP lo hi w0 m L).n k * (geomVP lo hi w0 m L).w k ^ 2) / 2)) ≤
        2 * ENNReal.ofReal (exp (-m / 2)) := by
    intro k _
    gcongr
    have := geomVP_nw (lo := lo) (hi := hi) (m := m) (L := L) hw0 k
    linarith
  refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  show ((L + 1 : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal (exp (-m / 2))) = 2 * (L + 1) * ENNReal.ofReal (exp (-m / 2))
  push_cast
  ring

lemma sum_sq_two_pow (L : ℕ) : ∑ j ∈ Finset.range L, ((2 : ℝ) ^ j) ^ 2 = (((2 : ℝ) ^ L) ^ 2 - 1) / 3 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- At most `m 4^{L+1}/(3 w₀²) + L + 1` reads in all. -/
lemma geomVP_N_le (hm : 0 ≤ m) :
    ((geomVP lo hi w0 m L).N : ℝ) ≤ m * ((2 : ℝ) ^ (L + 1)) ^ 2 / (3 * w0 ^ 2) + (L + 1) := by
  show ((∑ j ∈ Finset.range (L + 1), ⌈m * (2 ^ j) ^ 2 / w0 ^ 2⌉₊ : ℕ) : ℝ) ≤ _
  push_cast
  have h : ∀ j ∈ Finset.range (L + 1), (⌈m * (2 ^ j) ^ 2 / w0 ^ 2⌉₊ : ℝ) ≤ m / w0 ^ 2 * ((2 : ℝ) ^ j) ^ 2 + 1 :=
    fun j _ => (Nat.ceil_lt_add_one (by positivity)).le.trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sq_two_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  push_cast
  have key : 0 ≤ m * (w0⁻¹) ^ 2 := by positivity
  ring_nf
  linarith

/-- The bill of the levels `1` to `L` read in their bands. -/
lemma sum_band_bill (A : ℝ) (L : ℕ) :
    ∑ k ∈ Finset.range L, (m * ((2 : ℝ) ^ (k + 1)) ^ 2 / w0 ^ 2 + 1) * (A + 4 * w0 / 2 ^ (k + 1)) =
      4 / 3 * m * A * (((2 : ℝ) ^ L) ^ 2 - 1) / w0 ^ 2 + 8 * m * ((2 : ℝ) ^ L - 1) / w0 + L * A +
        4 * w0 * (1 - 1 / 2 ^ L) := by
  by_cases hw : w0 = 0
  · subst hw
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      simp only [zero_pow two_ne_zero, div_zero, mul_zero, zero_div, zero_mul, zero_add, add_zero]
      ring
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    field_simp
    ring

/-- **The bill of the test**, uniform in the point read: for a bill `x ≤ v + c` at the value `v`, with `x ≤ b_max`
and `0 ≤ lo + c`. -/
theorem geomVP_bill_le (hm : 0 ≤ m) (hw0 : 0 < w0) {v c x bmax : ℝ} (hxv : x ≤ v + c) (hxb : x ≤ bmax)
    (hc : 0 ≤ lo + c) (δ : ℝ≥0∞) :
    ∑ k ∈ Finset.range ((geomVP lo hi w0 m L).L + 1), ((geomVP lo hi w0 m L).n k : ℝ≥0∞) *
        (if (geomVP lo hi w0 m L).Band k v then ENNReal.ofReal x else 0) +
      (geomVP lo hi w0 m L).N * ENNReal.ofReal x * δ ≤
      ENNReal.ofReal ((m / w0 ^ 2 + 1) * max bmax 0 + 4 / 3 * m * (lo + c) * ((2 : ℝ) ^ L) ^ 2 / w0 ^ 2 +
          8 * m * 2 ^ L / w0 + L * (lo + c) + 4 * w0) +
        ENNReal.ofReal (m * ((2 : ℝ) ^ (L + 1)) ^ 2 / (3 * w0 ^ 2) + (L + 1)) * ENNReal.ofReal (max bmax 0) * δ := by
  set VP := geomVP lo hi w0 m L with hVP
  have hb0 : 0 ≤ max bmax 0 := le_max_right _ _
  have hx : ENNReal.ofReal x ≤ ENNReal.ofReal (max bmax 0) := ENNReal.ofReal_le_ofReal (hxb.trans (le_max_left _ _))
  -- the second term
  have h2 : (VP.N : ℝ≥0∞) * ENNReal.ofReal x * δ ≤
      ENNReal.ofReal (m * ((2 : ℝ) ^ (L + 1)) ^ 2 / (3 * w0 ^ 2) + (L + 1)) * ENNReal.ofReal (max bmax 0) * δ := by
    gcongr
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (geomVP_N_le hm)
  -- each level
  set a : ℕ → ℝ := fun k => if k = 0 then (m / w0 ^ 2 + 1) * max bmax 0 else
    (m * ((2 : ℝ) ^ k) ^ 2 / w0 ^ 2 + 1) * (lo + c + 4 * w0 / 2 ^ k) with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    simp only [ha]
    split_ifs
    · positivity
    · have : 0 ≤ 4 * w0 / 2 ^ k := by positivity
      have : 0 ≤ lo + c + 4 * w0 / 2 ^ k := by linarith
      positivity
  have hterm : ∀ k ∈ Finset.range (VP.L + 1), (VP.n k : ℝ≥0∞) * (if VP.Band k v then ENNReal.ofReal x else 0) ≤
      ENNReal.ofReal (a k) := by
    intro k _
    have hn := geomVP_n_le (lo := lo) (hi := hi) (w0 := w0) (L := L) hm k
    rw [← ENNReal.ofReal_natCast]
    split_ifs with hB
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        have e : a 0 = (m / w0 ^ 2 + 1) * max bmax 0 := by rw [ha]; simp
        rw [e, ENNReal.ofReal_mul (by positivity)]
        gcongr
        refine hn.trans (le_of_eq ?_)
        simp
      · have e : a k = (m * ((2 : ℝ) ^ k) ^ 2 / w0 ^ 2 + 1) * (lo + c + 4 * w0 / 2 ^ k) := by
          rw [ha]; simp [hk.ne']
        have hv : v ≤ lo + 4 * w0 / 2 ^ k := by
          rcases hB with h0 | ⟨-, h⟩
          · omega
          · have e2 : VP.w (k - 1) = 2 * (w0 / 2 ^ k) := by
              show w0 / 2 ^ (k - 1) = 2 * (w0 / 2 ^ k)
              obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
              simp only [zero_add, Nat.add_sub_cancel]
              rw [pow_succ]
              field_simp
            have : VP.lo = lo := rfl
            rw [e2, this] at h
            have e4 : 4 * w0 / 2 ^ k = 2 * (2 * (w0 / 2 ^ k)) := by ring
            linarith
        have hpos : 0 ≤ lo + c + 4 * w0 / 2 ^ k := by have : 0 ≤ 4 * w0 / 2 ^ k := by positivity
                                                      linarith
        rw [e, ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hn) (ENNReal.ofReal_le_ofReal (by linarith))
    · rw [mul_zero]
      exact zero_le
  have h1 : ∑ k ∈ Finset.range (VP.L + 1), (VP.n k : ℝ≥0∞) * (if VP.Band k v then ENNReal.ofReal x else 0) ≤
      ENNReal.ofReal ((m / w0 ^ 2 + 1) * max bmax 0 + 4 / 3 * m * (lo + c) * ((2 : ℝ) ^ L) ^ 2 / w0 ^ 2 +
          8 * m * 2 ^ L / w0 + L * (lo + c) + 4 * w0) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => ha0 k)]
    refine ENNReal.ofReal_le_ofReal ?_
    show ∑ k ∈ Finset.range (L + 1), a k ≤ _
    rw [Finset.sum_range_succ']
    have e0 : a 0 = (m / w0 ^ 2 + 1) * max bmax 0 := by rw [ha]; simp
    have es : ∀ k ∈ Finset.range L, a (k + 1) =
        (m * ((2 : ℝ) ^ (k + 1)) ^ 2 / w0 ^ 2 + 1) * ((lo + c) + 4 * w0 / 2 ^ (k + 1)) := by
      intro k _
      rw [ha]
      simp
    rw [Finset.sum_congr rfl es, sum_band_bill, e0]
    have h2L : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
    have hq : 0 ≤ 4 * w0 * (1 / 2 ^ L) := by positivity
    have hA : 0 ≤ 4 / 3 * m * (lo + c) / w0 ^ 2 := by positivity
    have hB : 0 ≤ 8 * m / w0 := by positivity
    have e1 : 4 / 3 * m * (lo + c) * (((2 : ℝ) ^ L) ^ 2 - 1) / w0 ^ 2 =
        4 / 3 * m * (lo + c) * ((2 : ℝ) ^ L) ^ 2 / w0 ^ 2 - 4 / 3 * m * (lo + c) / w0 ^ 2 := by ring
    have e2 : 8 * m * ((2 : ℝ) ^ L - 1) / w0 = 8 * m * 2 ^ L / w0 - 8 * m / w0 := by ring
    rw [e1, e2]
    nlinarith
  exact add_le_add h1 h2

end BcoDim.Oct30.Count
