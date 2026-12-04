/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Spec
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Lemma

/-!
# The level identity of a proximal step and the square-root sum of the levels

For a proximal step, `ψ X - ψ Y` splits into the difference of the levels
`(1/2)‖X - a‖² + ψ X` and a cross term minus `(1/2)‖X - Y‖²`: a polarization of the squared norm.
The levels `Q/(t - 1 + ts)` of the steps have square-root sum at most `2 (Q N)^{1/2}`, by comparison
with `∑ 1/√s ≤ 2 √M`.
-/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The level identity of a proximal step: `ψ X - ψ Y` equals the difference of the levels plus the
cross term minus `‖X - Y‖²/2`. -/
theorem prox_level_identity : LevelIdentitySpec := by
  intro E _ _ ψ a X Y
  have h := norm_add_sq_real (X - Y) (Y - a)
  have e1 : X - Y + (Y - a) = X - a := by abel
  have e2 : a - Y = -(Y - a) := by abel
  have hc : ⟪Y - a, X - Y⟫ = ⟪X - Y, Y - a⟫ := real_inner_comm _ _
  rw [e1] at h
  rw [e2, inner_neg_left, hc]
  linarith

/-- One increment of `∑ 1/√s`: `1/√(M+1) ≤ 2 (√(M+1) - √M)`. -/
private lemma inv_sqrt_succ_le (M : ℕ) :
    1 / Real.sqrt ((M + 1 : ℕ) : ℝ) ≤ 2 * (Real.sqrt ((M + 1 : ℕ) : ℝ) - Real.sqrt (M : ℝ)) := by
  have ha : 0 < Real.sqrt ((M + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have ha2 : Real.sqrt ((M + 1 : ℕ) : ℝ) ^ 2 = (M : ℝ) + 1 := by
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hb2 : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt (by positivity)
  rw [div_le_iff₀ ha]
  nlinarith [sq_nonneg (Real.sqrt ((M + 1 : ℕ) : ℝ) - Real.sqrt (M : ℝ))]

/-- The harmonic-type sum `∑_{t=2}^{N+1} 1/√(t-1) ≤ 2 √N`. -/
private lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ t ∈ Finset.Icc 2 (N + 1), 1 / Real.sqrt ((t - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ N + 1 + 1)]
    have h1 : N + 1 + 1 - 1 = N + 1 := by omega
    rw [h1]
    have := inv_sqrt_succ_le N
    linarith

/-- Each term of the square-root sum is at most `√Q / √(t-1)`. -/
private lemma sqrt_term_le (Q : ℝ) (hQ : 0 ≤ Q) (ts t : ℕ) (ht : 2 ≤ t) :
    Real.sqrt (Q / ((t - 1 + ts : ℕ) : ℝ)) ≤ Real.sqrt Q * (1 / Real.sqrt ((t - 1 : ℕ) : ℝ)) := by
  have hm : (1 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
    have : 1 ≤ t - 1 := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by linarith
  have hle : ((t - 1 : ℕ) : ℝ) ≤ ((t - 1 + ts : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right (t - 1) ts
  have h1 : Real.sqrt (Q / ((t - 1 + ts : ℕ) : ℝ)) ≤ Real.sqrt (Q / ((t - 1 : ℕ) : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hQ hmpos hle)
  rw [Real.sqrt_div hQ ((t - 1 : ℕ) : ℝ)] at h1
  rw [mul_one_div]
  exact h1

/-- The square-root sum of the levels: `∑_{t=2}^{N} (Q/(t - 1 + ts))^{1/2} ≤ 2 (Q N)^{1/2}`. -/
theorem sum_sqrt_div_le_two_sqrt : SqrtSumSpec := by
  intro Q ts N hQ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hsub : Real.sqrt (M : ℝ) ≤ Real.sqrt ((M + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by push_cast; linarith)
  calc ∑ t ∈ Finset.Icc 2 (M + 1), Real.sqrt (Q / ((t - 1 + ts : ℕ) : ℝ))
      ≤ ∑ t ∈ Finset.Icc 2 (M + 1), Real.sqrt Q * (1 / Real.sqrt ((t - 1 : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [Finset.mem_Icc] at ht
        exact sqrt_term_le Q hQ ts t ht.1
    _ = Real.sqrt Q * ∑ t ∈ Finset.Icc 2 (M + 1), 1 / Real.sqrt ((t - 1 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ Real.sqrt Q * (2 * Real.sqrt (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_le M) (Real.sqrt_nonneg Q)
    _ ≤ 2 * Real.sqrt (Q * ((M + 1 : ℕ) : ℝ)) := by
        rw [Real.sqrt_mul hQ]
        have h3 := mul_le_mul_of_nonneg_left hsub (Real.sqrt_nonneg Q)
        linarith

end BcoDim.Lib
