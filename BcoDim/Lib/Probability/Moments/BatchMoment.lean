/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Moments.SpecMoment
public import Mathlib.Tactic.Lemma

/-!
# The batch moment bound on real sequences

If `M_1 ≤ μ`, `M_{j+1}^{2q} ≤ M_j^{2q} + ∑_k c*_{q,k} M_j^{2q-k} μ^k` and
`∑_k c*_{q,k} γ^{-k} ≤ q` with `γ ≥ 1`, then `M_j ≤ γ j^{1/2} μ` for `j ≥ 1`: at
`y = γ j^{1/2} μ` the right side is at most `γ^{2q} μ^{2q} (j^q + q j^{q-1}) ≤ (γ (j+1)^{1/2} μ)^{2q}`.
-/

public section

namespace BcoDim.Lib

/-- The coefficients `c*_{q,k}` are nonnegative. -/
theorem cStar_nonneg (q k : ℕ) : 0 ≤ cStar q k := by
  unfold cStar
  refine add_nonneg (by split_ifs <;> positivity) (Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => ?_)
  split_ifs <;> positivity

/-- `j^(n+1) + (n+1) j^n ≤ (j+1)^(n+1)` for `j ≥ 0`. -/
private lemma pow_add_mul_pow_le (j : ℝ) (hj : 0 ≤ j) (n : ℕ) :
    j ^ (n + 1) + (n + 1) * j ^ n ≤ (j + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : 0 ≤ j ^ n := pow_nonneg hj n
    have h1 : 0 ≤ j + 1 := by linarith
    calc j ^ (n + 1 + 1) + ((n + 1 : ℕ) + 1 : ℝ) * j ^ (n + 1)
        ≤ (j + 1) * (j ^ (n + 1) + (n + 1) * j ^ n) := by
          push_cast
          have : j ^ (n + 1 + 1) = j * j ^ (n + 1) := by ring
          rw [this, pow_succ]
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h0]
      _ ≤ (j + 1) * (j + 1) ^ (n + 1) := mul_le_mul_of_nonneg_left ih h1
      _ = (j + 1) ^ (n + 1 + 1) := by ring

/-- The batch moment bound on real sequences. -/
theorem le_mul_sqrt_of_batchMom : BatchMomRecursionSpec := by
  intro q μ γ M hq hμ hγ hcond hM0 hM1 hrec j hj
  have hγ0 : 0 < γ := lt_of_lt_of_le one_pos hγ
  induction j, hj using Nat.le_induction with
  | base => simpa using hM1.trans (le_mul_of_one_le_left hμ hγ)
  | succ j hj ih =>
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hs1 : 1 ≤ Real.sqrt j := by simpa using Real.sqrt_le_sqrt hjr
    have hsq : Real.sqrt j ^ 2 = j := Real.sq_sqrt (by linarith)
    set y := γ * Real.sqrt j * μ with hy
    have hy0 : 0 ≤ y := by positivity
    -- the right side at `y`
    have hstep : M (j + 1) ^ (2 * (n + 1)) ≤ y ^ (2 * (n + 1)) +
        ∑ k ∈ Finset.Icc 2 (2 * (n + 1)), cStar (n + 1) k * y ^ (2 * (n + 1) - k) * μ ^ k := by
      refine (hrec j hj).trans (add_le_add (pow_le_pow_left₀ (hM0 j) ih _)
        (Finset.sum_le_sum fun k _ => ?_))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hM0 j) ih _) (cStar_nonneg _ _)) (pow_nonneg hμ _)
    -- each term
    have hterm : ∀ k ∈ Finset.Icc 2 (2 * (n + 1)),
        cStar (n + 1) k * y ^ (2 * (n + 1) - k) * μ ^ k ≤
          cStar (n + 1) k * γ⁻¹ ^ k * (γ ^ (2 * (n + 1)) * μ ^ (2 * (n + 1)) * j ^ n) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hc := cStar_nonneg (n + 1) k
      have hsplit : y ^ (2 * (n + 1) - k) * μ ^ k =
          γ ^ (2 * (n + 1)) * γ⁻¹ ^ k * Real.sqrt j ^ (2 * (n + 1) - k) * μ ^ (2 * (n + 1)) := by
        have hμk := pow_sub_mul_pow μ hk.2
        have hγk : γ ^ (2 * (n + 1) - k) = γ ^ (2 * (n + 1)) * γ⁻¹ ^ k := by
          rw [pow_sub₀ γ hγ0.ne' hk.2, inv_pow]
        rw [hy, mul_pow, mul_pow, hγk, ← hμk]
        ring
      have hroot : Real.sqrt j ^ (2 * (n + 1) - k) ≤ j ^ n := by
        calc Real.sqrt j ^ (2 * (n + 1) - k) ≤ Real.sqrt j ^ (2 * n) :=
              pow_le_pow_right₀ hs1 (by omega)
          _ = j ^ n := by rw [pow_mul, hsq]
      calc cStar (n + 1) k * y ^ (2 * (n + 1) - k) * μ ^ k
          = cStar (n + 1) k * (y ^ (2 * (n + 1) - k) * μ ^ k) := by ring
        _ = cStar (n + 1) k * γ⁻¹ ^ k * (γ ^ (2 * (n + 1)) * μ ^ (2 * (n + 1)) *
              Real.sqrt j ^ (2 * (n + 1) - k)) := by rw [hsplit]; ring
        _ ≤ cStar (n + 1) k * γ⁻¹ ^ k * (γ ^ (2 * (n + 1)) * μ ^ (2 * (n + 1)) * j ^ n) := by
              gcongr
    have hsum : ∑ k ∈ Finset.Icc 2 (2 * (n + 1)),
        cStar (n + 1) k * y ^ (2 * (n + 1) - k) * μ ^ k ≤
          (n + 1 : ℝ) * (γ ^ (2 * (n + 1)) * μ ^ (2 * (n + 1)) * j ^ n) := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have hA : 0 ≤ γ ^ (2 * (n + 1)) * μ ^ (2 * (n + 1)) * j ^ n := by positivity
      have := mul_le_mul_of_nonneg_right hcond hA
      push_cast at this
      linarith
    have hyq : y ^ (2 * (n + 1)) = γ ^ (2 * (n + 1)) * μ ^ (2 * (n + 1)) * j ^ (n + 1) := by
      rw [hy, mul_pow, mul_pow, pow_mul (Real.sqrt j), hsq]; ring
    have hbin := pow_add_mul_pow_le (j : ℝ) (by linarith) n
    have hA : 0 ≤ γ ^ (2 * (n + 1)) * μ ^ (2 * (n + 1)) := by positivity
    have htarget : (γ * Real.sqrt ((j + 1 : ℕ) : ℝ) * μ) ^ (2 * (n + 1)) =
        γ ^ (2 * (n + 1)) * μ ^ (2 * (n + 1)) * ((j : ℝ) + 1) ^ (n + 1) := by
      rw [mul_pow, mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)]; push_cast; ring
    have hfin : M (j + 1) ^ (2 * (n + 1)) ≤
        (γ * Real.sqrt ((j + 1 : ℕ) : ℝ) * μ) ^ (2 * (n + 1)) := by
      rw [htarget]
      calc M (j + 1) ^ (2 * (n + 1)) ≤ y ^ (2 * (n + 1)) + (n + 1 : ℝ) *
            (γ ^ (2 * (n + 1)) * μ ^ (2 * (n + 1)) * j ^ n) := hstep.trans (by linarith)
        _ = γ ^ (2 * (n + 1)) * μ ^ (2 * (n + 1)) * (j ^ (n + 1) + (n + 1) * j ^ n) := by
            rw [hyq]; ring
        _ ≤ γ ^ (2 * (n + 1)) * μ ^ (2 * (n + 1)) * ((j : ℝ) + 1) ^ (n + 1) :=
            mul_le_mul_of_nonneg_left hbin hA
    exact (pow_le_pow_iff_left₀ (hM0 _) (by positivity) (by omega)).1 hfin

end BcoDim.Lib
