/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Moments.SpecMoment

@[expose] public section

/-!
# Young's inequality for the terms of the one-step moment inequality

The terms `c*_{q,k} x^{2q-k} y^k`, `2 ≤ k ≤ 2q`, of the one-step moment inequality (BcoDim.Lib.Probability.Moments) are
bounded pathwise, so that the moment recursions of item 3 at the moment `2q` are linear:

* `sum_cStar_le`: `Σ_{2 ≤ k ≤ 2q} c*_{q,k} ≤ 4^q` (the sum is `4^q - 1 - 2q`);
* `young_pow`: `x^{2q-k} y^k ≤ θ x^{2q} + y^{2q}/θ^{q-1}` for `0 < θ ≤ 1` (if `y ≤ θ^{1/2} x` the left side is at most
  `θ x^{2q}`, otherwise `x < y/θ^{1/2}` and it is at most `y^{2q}/θ^{(2q-k)/2} ≤ y^{2q}/θ^{q-1}`);
* `sum_cStar_mul_le`: the two together;
* `pow_succ_ge`: `j^q + q j^{q-1} ≤ (j + 1)^q`.
-/

namespace BcoDim.Stage.Mom

open BcoDim.Lib

/-- The coefficients `c*_{q,k}` are nonnegative. -/
theorem young_cStar_nonneg (q k : ℕ) : 0 ≤ cStar q k := by
  unfold cStar
  refine add_nonneg (by split_ifs <;> positivity) (Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => ?_)
  split_ifs <;> positivity

/-- `Σ_{i ≤ j} C(j,i) 2^i = 3^j`. -/
theorem young_sum_choose_two (j : ℕ) : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * 2 ^ i = 3 ^ j := by
  have h := add_pow (2 : ℝ) 1 j
  simp only [one_pow, mul_one] at h
  rw [show (3 : ℝ) = 2 + 1 by norm_num, h]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `4^q = Σ_{j ≤ q} C(q,j) 3^j`. -/
theorem young_four_pow (q : ℕ) : (4 : ℝ) ^ q = ∑ j ∈ Finset.range (q + 1), (q.choose j : ℝ) * 3 ^ j := by
  have h := add_pow (3 : ℝ) 1 q
  simp only [one_pow, mul_one] at h
  rw [show (4 : ℝ) = 3 + 1 by norm_num, h]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `j^(n+1) + (n+1) j^n ≤ (j+1)^(n+1)` for `j ≥ 0`. -/
theorem young_bernoulli (j : ℝ) (hj : 0 ≤ j) (n : ℕ) :
    j ^ (n + 1) + ((n : ℝ) + 1) * j ^ n ≤ (j + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hj1 : (0 : ℝ) ≤ j + 1 := by linarith
    have hpn : 0 ≤ j ^ n := pow_nonneg hj n
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have key := mul_le_mul_of_nonneg_right ih hj1
    have e1 : j ^ (n + 1) = j ^ n * j := by ring
    have e2 : j ^ (n + 1 + 1) = j ^ n * j * j := by ring
    have e3 : (j + 1) ^ (n + 1 + 1) = (j + 1) ^ (n + 1) * (j + 1) := by ring
    rw [e1] at key
    rw [e2, e3, e1]
    push_cast
    nlinarith [mul_nonneg hn hpn]

/-- `Σ_{2 ≤ k ≤ 2q} c*_{q,k} ≤ 4^q`. -/
theorem sum_cStar_le (q : ℕ) : ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k ≤ 4 ^ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [Finset.Icc_eq_empty_of_lt (show (2 * 0 : ℕ) < 2 by norm_num)]
    simp
  simp only [cStar]
  rw [Finset.sum_add_distrib]
  have hA : ∑ k ∈ Finset.Icc 2 (2 * q), (if k = 2 then (q : ℝ) else 0) ≤ q := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp
  have hB : ∑ k ∈ Finset.Icc 2 (2 * q), ∑ j ∈ Finset.Icc 2 q, ∑ i ∈ Finset.range (j + 1),
      (if 2 * j - i = k then (q.choose j : ℝ) * (j.choose i : ℝ) * 2 ^ i else 0)
      ≤ ∑ j ∈ Finset.Icc 2 q, ∑ i ∈ Finset.range (j + 1), (q.choose j : ℝ) * (j.choose i : ℝ) * 2 ^ i := by
    calc ∑ k ∈ Finset.Icc 2 (2 * q), ∑ j ∈ Finset.Icc 2 q, ∑ i ∈ Finset.range (j + 1),
          (if 2 * j - i = k then (q.choose j : ℝ) * (j.choose i : ℝ) * 2 ^ i else 0)
        = ∑ j ∈ Finset.Icc 2 q, ∑ k ∈ Finset.Icc 2 (2 * q), ∑ i ∈ Finset.range (j + 1),
          (if 2 * j - i = k then (q.choose j : ℝ) * (j.choose i : ℝ) * 2 ^ i else 0) := Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 2 q, ∑ i ∈ Finset.range (j + 1), ∑ k ∈ Finset.Icc 2 (2 * q),
          (if 2 * j - i = k then (q.choose j : ℝ) * (j.choose i : ℝ) * 2 ^ i else 0) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.Icc 2 q, ∑ i ∈ Finset.range (j + 1), (q.choose j : ℝ) * (j.choose i : ℝ) * 2 ^ i := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_ite_eq]
          split_ifs <;> first | exact le_rfl | positivity
  have hC : ∑ j ∈ Finset.Icc 2 q, ∑ i ∈ Finset.range (j + 1), (q.choose j : ℝ) * (j.choose i : ℝ) * 2 ^ i
      = ∑ j ∈ Finset.Icc 2 q, (q.choose j : ℝ) * 3 ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← young_sum_choose_two j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsub : Finset.range 2 ⊆ Finset.range (q + 1) := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  have hset : Finset.range (q + 1) \ Finset.range 2 = Finset.Icc 2 q := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc]
    omega
  have hsplit : ∑ j ∈ Finset.Icc 2 q, (q.choose j : ℝ) * 3 ^ j + ∑ j ∈ Finset.range 2, (q.choose j : ℝ) * 3 ^ j
      = ∑ j ∈ Finset.range (q + 1), (q.choose j : ℝ) * 3 ^ j := by
    rw [← hset]
    exact Finset.sum_sdiff hsub
  have h2 : ∑ j ∈ Finset.range 2, (q.choose j : ℝ) * 3 ^ j = 1 + 3 * q := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right,
      pow_zero, pow_one, Nat.cast_one, one_mul, zero_add]
    ring
  have hD : ∑ j ∈ Finset.Icc 2 q, (q.choose j : ℝ) * 3 ^ j + (1 + 3 * q) = 4 ^ q := by
    rw [young_four_pow q, ← hsplit, h2]
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  linarith [hA, hB, hC, hD]

/-- Young's inequality with the weight `θ`: `x^{2q-k} y^k ≤ θ x^{2q} + y^{2q}/θ^{q-1}` for `2 ≤ k ≤ 2q`,
`0 < θ ≤ 1`. -/
theorem young_pow {q k : ℕ} (hk : 2 ≤ k) (hkq : k ≤ 2 * q) {x y θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) : x ^ (2 * q - k) * y ^ k ≤ θ * x ^ (2 * q) + y ^ (2 * q) / θ ^ (q - 1) := by
  have hq : 1 ≤ q := by omega
  obtain ⟨t, htpos, ht2, ht1⟩ : ∃ t : ℝ, 0 < t ∧ t ^ 2 = θ ∧ t ≤ 1 :=
    ⟨Real.sqrt θ, Real.sqrt_pos.mpr hθ, Real.sq_sqrt hθ.le, by
      calc Real.sqrt θ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hθ1
        _ = 1 := Real.sqrt_one⟩
  subst ht2
  have hpos : 0 < (t ^ 2) ^ (q - 1) := pow_pos (pow_pos htpos 2) _
  have hsq : 0 ≤ t ^ 2 * x ^ (2 * q) := mul_nonneg (sq_nonneg t) (pow_nonneg hx _)
  have hdiv : 0 ≤ y ^ (2 * q) / (t ^ 2) ^ (q - 1) := div_nonneg (pow_nonneg hy _) hpos.le
  rcases le_or_gt y (t * x) with hyt | hyt
  · have h1 : y ^ k ≤ t ^ 2 * x ^ k := by
      calc y ^ k ≤ (t * x) ^ k := pow_le_pow_left₀ hy hyt k
        _ = t ^ k * x ^ k := mul_pow t x k
        _ ≤ t ^ 2 * x ^ k :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one htpos.le ht1 hk) (pow_nonneg hx k)
    have h2 : x ^ (2 * q - k) * y ^ k ≤ t ^ 2 * x ^ (2 * q) := by
      calc x ^ (2 * q - k) * y ^ k ≤ x ^ (2 * q - k) * (t ^ 2 * x ^ k) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg hx _)
        _ = t ^ 2 * (x ^ (2 * q - k) * x ^ k) := by ring
        _ = t ^ 2 * x ^ (2 * q) := by rw [pow_sub_mul_pow x hkq]
    linarith
  · have hA : (t * x) ^ (2 * q - k) ≤ y ^ (2 * q - k) :=
      pow_le_pow_left₀ (mul_nonneg htpos.le hx) hyt.le _
    have hpow1 : (t ^ 2) ^ (q - 1) = t ^ (2 * q - 2) := by
      rw [← pow_mul]
      congr 1
      omega
    have hle : t ^ (2 * q - 2) ≤ t ^ (2 * q - k) := pow_le_pow_of_le_one htpos.le ht1 (by omega)
    have h4 : x ^ (2 * q - k) * y ^ k ≤ y ^ (2 * q) / (t ^ 2) ^ (q - 1) := by
      rw [le_div_iff₀ hpos]
      calc x ^ (2 * q - k) * y ^ k * (t ^ 2) ^ (q - 1)
          = x ^ (2 * q - k) * y ^ k * t ^ (2 * q - 2) := by rw [hpow1]
        _ ≤ x ^ (2 * q - k) * y ^ k * t ^ (2 * q - k) :=
            mul_le_mul_of_nonneg_left hle (mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _))
        _ = (t * x) ^ (2 * q - k) * y ^ k := by rw [mul_pow]; ring
        _ ≤ y ^ (2 * q - k) * y ^ k := mul_le_mul_of_nonneg_right hA (pow_nonneg hy _)
        _ = y ^ (2 * q) := by rw [← pow_add, Nat.sub_add_cancel hkq]
    linarith

/-- The terms of the one-step moment inequality: `Σ_k c*_{q,k} x^{2q-k} y^k ≤ 4^q (θ x^{2q} + y^{2q}/θ^{q-1})`. -/
theorem sum_cStar_mul_le (q : ℕ) {x y θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k * x ^ (2 * q - k) * y ^ k ≤
      4 ^ q * (θ * x ^ (2 * q) + y ^ (2 * q) / θ ^ (q - 1)) := by
  have hbr : 0 ≤ θ * x ^ (2 * q) + y ^ (2 * q) / θ ^ (q - 1) :=
    add_nonneg (mul_nonneg hθ.le (pow_nonneg hx _)) (div_nonneg (pow_nonneg hy _) (pow_nonneg hθ.le _))
  calc ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k * x ^ (2 * q - k) * y ^ k
      ≤ ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k * (θ * x ^ (2 * q) + y ^ (2 * q) / θ ^ (q - 1)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (young_pow hk.1 hk.2 hx hy hθ hθ1) (young_cStar_nonneg q k)
    _ = (∑ k ∈ Finset.Icc 2 (2 * q), cStar q k) * (θ * x ^ (2 * q) + y ^ (2 * q) / θ ^ (q - 1)) := by
        rw [Finset.sum_mul]
    _ ≤ 4 ^ q * (θ * x ^ (2 * q) + y ^ (2 * q) / θ ^ (q - 1)) :=
        mul_le_mul_of_nonneg_right (sum_cStar_le q) hbr

/-- Bernoulli's inequality on the naturals: `j^q + q j^{q-1} ≤ (j + 1)^q`. -/
theorem pow_succ_ge (j q : ℕ) : (j : ℝ) ^ q + q * (j : ℝ) ^ (q - 1) ≤ ((j : ℝ) + 1) ^ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    have h := young_bernoulli (j : ℝ) (Nat.cast_nonneg j) n
    simp only [Nat.add_sub_cancel]
    push_cast
    linarith

end BcoDim.Stage.Mom
