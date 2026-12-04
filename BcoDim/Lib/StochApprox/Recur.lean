/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecRecur
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Positivity.Finset

/-!
# Recursive regularisation, pathwise: proof of `RecurSpec`

Proves the recursive regularisation in the form `BcoDim.Lib.RecurSpec`:
each round objective is sandwiched between two quadratic models, its minimiser has a vanishing
field and the field is strongly monotone; these bound the moves of the centres, the gradient at
the output, the value bound and the distance travelled.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

namespace BcoDim.Lib

/-- The weights of the centres of round `r` sum to `λ (2^{r+1} - 1)`. -/
private lemma recur_lam_sum (lam : ℝ) (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), lam * 2 ^ k = lam * (2 ^ (r + 1) - 1) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Adding the centre `x̂ (r+1)` to the round objective. -/
private lemma recur_reg_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (lam : ℝ) (xhat : ℕ → E) (r : ℕ) (x : E) :
    recurReg F lam xhat (r + 1) x =
      recurReg F lam xhat r x + lam * 2 ^ (r + 1) / 2 * ‖x - xhat (r + 1)‖ ^ 2 := by
  unfold recurReg
  rw [Finset.sum_range_succ]
  ring

/-- The round objective of round `0`. -/
private lemma recur_reg_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (lam : ℝ) (xhat : ℕ → E) (x : E) :
    recurReg F lam xhat 0 x = F x + lam / 2 * ‖x - xhat 0‖ ^ 2 := by
  unfold recurReg
  simp

/-- The distance to a centre `c` after a move from `x` to `y`. -/
private lemma norm_sq_centre {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y c : E) :
    ‖y - c‖ ^ 2 = ‖x - c‖ ^ 2 + 2 * ⟪x - c, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
  have h : y - c = (x - c) + (y - x) := by abel
  rw [h, norm_add_sq_real]

/-- The exact expansion of the round objective along the segment from `x` to `y`. -/
private lemma recur_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g : E → E) (lam : ℝ) (xhat : ℕ → E) (x y : E) (r : ℕ) :
    recurReg F lam xhat r y - recurReg F lam xhat r x -
        ⟪g x + ∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (x - xhat k), y - x⟫_ℝ =
      (F y - (F x + ⟪g x, y - x⟫_ℝ)) + lam * (2 ^ (r + 1) - 1) / 2 * ‖y - x‖ ^ 2 := by
  induction r with
  | zero =>
    rw [recur_reg_zero, recur_reg_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      inner_add_left, real_inner_smul_left, norm_sq_centre x y (xhat 0)]
    ring
  | succ r ih =>
    rw [recur_reg_succ, recur_reg_succ, Finset.sum_range_succ, ← add_assoc (g x),
      inner_add_left, real_inner_smul_left, norm_sq_centre x y (xhat (r + 1))]
    linear_combination ih

/-- Lower quadratic model of the round objective at `x`. -/
private lemma recur_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g G : E → E) (lam : ℝ) (xhat : ℕ → E) (r : ℕ)
    (hG : ∀ z, G z = g z + ∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (z - xhat k))
    (hlow : ∀ x y, F x + ⟪g x, y - x⟫_ℝ ≤ F y) (x y : E) :
    recurReg F lam xhat r x + ⟪G x, y - x⟫_ℝ + lam * (2 ^ (r + 1) - 1) / 2 * ‖y - x‖ ^ 2 ≤
      recurReg F lam xhat r y := by
  have h := recur_identity F g lam xhat x y r
  have h2 := hlow x y
  rw [hG x]
  linarith

/-- Upper quadratic model of the round objective at `x`. -/
private lemma recur_upper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g G : E → E) (β lam : ℝ) (xhat : ℕ → E) (r : ℕ)
    (hG : ∀ z, G z = g z + ∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (z - xhat k))
    (hup : ∀ x y, F y ≤ F x + ⟪g x, y - x⟫_ℝ + β / 2 * ‖y - x‖ ^ 2) (x y : E) :
    recurReg F lam xhat r y ≤
      recurReg F lam xhat r x + ⟪G x, y - x⟫_ℝ + (β + lam * (2 ^ (r + 1) - 1)) / 2 * ‖y - x‖ ^ 2 := by
  have h := recur_identity F g lam xhat x y r
  have h2 := hup x y
  rw [hG x]
  have h3 : (β + lam * (2 ^ (r + 1) - 1)) / 2 * ‖y - x‖ ^ 2 =
      β / 2 * ‖y - x‖ ^ 2 + lam * (2 ^ (r + 1) - 1) / 2 * ‖y - x‖ ^ 2 := by ring
  rw [h3]
  linarith

/-- Divide `c a² ≤ b a` by `a`, for `c > 0`, `a ≥ 0`, `b ≥ 0`. -/
private lemma le_of_mul_sq_le_mul {a b c : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (h : c * a ^ 2 ≤ b * a) : c * a ≤ b := by
  by_contra hcon
  rw [not_le] at hcon
  have hapos : 0 < a := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr hcon) hapos]

/-- The triangle inequality through a middle point. -/
private lemma norm_sub_le_three {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  have h := norm_add_le (a - b) (b - c)
  rwa [sub_add_sub_cancel] at h

/-- The weight `λ (2^{r+1} - 1)` of round `r` is positive. -/
private lemma recur_lam_pos (lam : ℝ) (hlam : 0 < lam) (r : ℕ) :
    0 < lam * (2 ^ (r + 1) - 1) := by
  have h1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ (r + 1) = 2 ^ r * 2 := pow_succ _ _
  have h3 : (0 : ℝ) < 2 ^ (r + 1) - 1 := by linarith
  exact mul_pos hlam h3

/-- The algebra of the gradient bound: with `s⁻¹` the step, `N² ≤ 2 s (R z - R w)`. -/
private lemma recur_grad_alg {s N Rz Rw Ry : ℝ} (hs : 0 < s)
    (hu : Ry ≤ Rz + -(s⁻¹ * N ^ 2) + s / 2 * (s⁻¹ * N) ^ 2) (hw : Rw ≤ Ry) :
    N ^ 2 ≤ 2 * s * (Rz - Rw) := by
  have hq : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have e1 : s / 2 * (s⁻¹ * N) ^ 2 = s⁻¹ * N ^ 2 / 2 := by
    linear_combination (s⁻¹ * N ^ 2 / 2) * hq
  have e2 : s⁻¹ * N ^ 2 / 2 ≤ Rz - Rw := by linarith
  have e3 : s * (s⁻¹ * N ^ 2 / 2) ≤ s * (Rz - Rw) := mul_le_mul_of_nonneg_left e2 hs.le
  have e4 : s * (s⁻¹ * N ^ 2 / 2) = N ^ 2 / 2 := by
    linear_combination (N ^ 2 / 2) * hq
  nlinarith

/-- At any point `z`, the squared field is at most `2 (β + Λ_r)` times the excess of the round
objective over its value at a minimiser `w`. -/
private lemma recur_grad_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g G : E → E) (β lam : ℝ) (xhat : ℕ → E) (r : ℕ)
    (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hG : ∀ z, G z = g z + ∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (z - xhat k))
    (hup : ∀ x y, F y ≤ F x + ⟪g x, y - x⟫_ℝ + β / 2 * ‖y - x‖ ^ 2)
    (z w : E) (hw : ∀ y, recurReg F lam xhat r w ≤ recurReg F lam xhat r y) :
    ‖G z‖ ^ 2 ≤ 2 * (β + lam * (2 ^ (r + 1) - 1)) *
      (recurReg F lam xhat r z - recurReg F lam xhat r w) := by
  have hs : 0 < β + lam * (2 ^ (r + 1) - 1) := by
    linarith [recur_lam_pos lam hlam r]
  have hu := recur_upper F g G β lam xhat r hG hup z
    (z - (β + lam * (2 ^ (r + 1) - 1))⁻¹ • G z)
  have hw' := hw (z - (β + lam * (2 ^ (r + 1) - 1))⁻¹ • G z)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le] at hu
  exact recur_grad_alg hs hu hw'

/-- The field vanishes at a minimiser of the round objective. -/
private lemma recur_grad_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g G : E → E) (β lam : ℝ) (xhat : ℕ → E) (r : ℕ)
    (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hG : ∀ z, G z = g z + ∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (z - xhat k))
    (hup : ∀ x y, F y ≤ F x + ⟪g x, y - x⟫_ℝ + β / 2 * ‖y - x‖ ^ 2)
    (w : E) (hw : ∀ y, recurReg F lam xhat r w ≤ recurReg F lam xhat r y) :
    G w = 0 := by
  have h := recur_grad_sq F g G β lam xhat r hβ hlam hG hup w w hw
  rw [sub_self, mul_zero] at h
  have h0 : ‖G w‖ ^ 2 = 0 := le_antisymm h (sq_nonneg _)
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0)

/-- Strong monotonicity of the field of the round objective. -/
private lemma recur_strong_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g G : E → E) (lam : ℝ) (xhat : ℕ → E) (r : ℕ)
    (hG : ∀ z, G z = g z + ∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (z - xhat k))
    (hlow : ∀ x y, F x + ⟪g x, y - x⟫_ℝ ≤ F y) (x y : E) :
    lam * (2 ^ (r + 1) - 1) * ‖x - y‖ ^ 2 ≤ ⟪G x - G y, x - y⟫_ℝ := by
  have h1 := recur_lower F g G lam xhat r hG hlow x y
  have h2 := recur_lower F g G lam xhat r hG hlow y x
  rw [norm_sub_rev y x] at h1
  rw [inner_sub_left]
  have e1 : ⟪G x, y - x⟫_ℝ = -⟪G x, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  linarith

/-- The field at `z` dominates the modulus times the distance to a zero `w` of the field. -/
private lemma recur_grad_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g G : E → E) (lam : ℝ) (xhat : ℕ → E) (r : ℕ) (hlam : 0 < lam)
    (hG : ∀ z, G z = g z + ∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (z - xhat k))
    (hlow : ∀ x y, F x + ⟪g x, y - x⟫_ℝ ≤ F y) (z w : E) (hGw : G w = 0) :
    lam * (2 ^ (r + 1) - 1) * ‖z - w‖ ≤ ‖G z‖ := by
  have h := recur_strong_mono F g G lam xhat r hG hlow z w
  rw [hGw, sub_zero] at h
  have hc : ⟪G z, z - w⟫_ℝ ≤ ‖G z‖ * ‖z - w‖ := real_inner_le_norm _ _
  exact le_of_mul_sq_le_mul (recur_lam_pos lam hlam r) (norm_nonneg _) (h.trans hc)

/-- The field of round `m+1` is the field of round `m` plus the new centre term. -/
private lemma recur_field_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g G H : E → E) (lam : ℝ) (xhat : ℕ → E) (m : ℕ)
    (hG : ∀ z, G z = g z + ∑ k ∈ Finset.range (m + 1 + 1), (lam * 2 ^ k) • (z - xhat k))
    (hH : ∀ z, H z = g z + ∑ k ∈ Finset.range (m + 1), (lam * 2 ^ k) • (z - xhat k)) (z : E) :
    G z = H z + (lam * 2 ^ (m + 1)) • (z - xhat (m + 1)) := by
  rw [hG z, hH z, Finset.sum_range_succ (fun k => (lam * 2 ^ k) • (z - xhat k)) (m + 1), add_assoc]

/-- The step of the centres: the minimisers of two consecutive rounds satisfy
`Λ_m ‖x*(m+1) - x*m‖² ≤ λ_{m+1} ⟪x̂(m+1) - x*(m+1), x*(m+1) - x*m⟫`. -/
private lemma recur_step_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g : E → E) (β lam : ℝ) (xhat xstar : ℕ → E) (m : ℕ)
    (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hlow : ∀ x y, F x + ⟪g x, y - x⟫_ℝ ≤ F y)
    (hup : ∀ x y, F y ≤ F x + ⟪g x, y - x⟫_ℝ + β / 2 * ‖y - x‖ ^ 2)
    (hmin : ∀ r y, recurReg F lam xhat r (xstar r) ≤ recurReg F lam xhat r y) :
    lam * (2 ^ (m + 1) - 1) * ‖xstar (m + 1) - xstar m‖ ^ 2 ≤
      lam * 2 ^ (m + 1) * ⟪xhat (m + 1) - xstar (m + 1), xstar (m + 1) - xstar m⟫_ℝ := by
  obtain ⟨G, hG⟩ : ∃ G : E → E, ∀ z, G z =
      g z + ∑ k ∈ Finset.range (m + 1 + 1), (lam * 2 ^ k) • (z - xhat k) :=
    ⟨fun z => g z + ∑ k ∈ Finset.range (m + 1 + 1), (lam * 2 ^ k) • (z - xhat k), fun z => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : E → E, ∀ z, H z =
      g z + ∑ k ∈ Finset.range (m + 1), (lam * 2 ^ k) • (z - xhat k) :=
    ⟨fun z => g z + ∑ k ∈ Finset.range (m + 1), (lam * 2 ^ k) • (z - xhat k), fun z => rfl⟩
  have hrel := recur_field_succ g G H lam xhat m hG hH
  have hG0 := recur_grad_zero F g G β lam xhat (m + 1) hβ hlam hG hup (xstar (m + 1))
    (hmin (m + 1))
  have hH0 := recur_grad_zero F g H β lam xhat m hβ hlam hH hup (xstar m) (hmin m)
  have hHP : H (xstar (m + 1)) = (lam * 2 ^ (m + 1)) • (xhat (m + 1) - xstar (m + 1)) := by
    have h1 := hrel (xstar (m + 1))
    rw [hG0] at h1
    have h2 : H (xstar (m + 1)) = -((lam * 2 ^ (m + 1)) • (xstar (m + 1) - xhat (m + 1))) :=
      eq_neg_of_add_eq_zero_left h1.symm
    rw [h2, ← smul_neg, neg_sub]
  have hsm := recur_strong_mono F g H lam xhat m hH hlow (xstar (m + 1)) (xstar m)
  rw [hH0, sub_zero, hHP, real_inner_smul_left] at hsm
  exact hsm

/-- The centre moves less than the distance `δ (m+1) = ‖x̂(m+1) - x*m‖`. -/
private lemma recur_conj1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g : E → E) (β lam : ℝ) (xhat xstar : ℕ → E) (m : ℕ)
    (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hlow : ∀ x y, F x + ⟪g x, y - x⟫_ℝ ≤ F y)
    (hup : ∀ x y, F y ≤ F x + ⟪g x, y - x⟫_ℝ + β / 2 * ‖y - x‖ ^ 2)
    (hmin : ∀ r y, recurReg F lam xhat r (xstar r) ≤ recurReg F lam xhat r y) :
    ‖xstar (m + 1) - xhat (m + 1)‖ ≤ ‖xhat (m + 1) - xstar m‖ := by
  have hstep := recur_step_inner F g β lam xhat xstar m hβ hlam hlow hup hmin
  have hL := recur_lam_pos lam hlam m
  have hΛ : 0 ≤ lam * (2 ^ (m + 1) - 1) * ‖xstar (m + 1) - xstar m‖ ^ 2 :=
    mul_nonneg hL.le (sq_nonneg _)
  have hpos : 0 < lam * 2 ^ (m + 1) := mul_pos hlam (by positivity)
  have hip : 0 ≤ ⟪xhat (m + 1) - xstar (m + 1), xstar (m + 1) - xstar m⟫_ℝ :=
    (mul_nonneg_iff_of_pos_left hpos).mp (hΛ.trans hstep)
  have hw : xhat (m + 1) - xstar m =
      (xhat (m + 1) - xstar (m + 1)) + (xstar (m + 1) - xstar m) := by abel
  have hu2 : ‖xhat (m + 1) - xstar (m + 1)‖ ^ 2 ≤
      ⟪xhat (m + 1) - xstar (m + 1), xhat (m + 1) - xstar m⟫_ℝ := by
    rw [hw, inner_add_right, real_inner_self_eq_norm_sq]
    linarith
  have hcs := real_inner_le_norm (xhat (m + 1) - xstar (m + 1)) (xhat (m + 1) - xstar m)
  have key := le_of_mul_sq_le_mul (a := ‖xhat (m + 1) - xstar (m + 1)‖)
    (b := ‖xhat (m + 1) - xstar m‖) (c := 1) one_pos (norm_nonneg _) (by linarith)
  rw [norm_sub_rev (xstar (m + 1)) (xhat (m + 1))]
  linarith

/-- The moves of the centres: `‖x*(m+1) - x*m‖ ≤ 2 δ (m+1)`. -/
private lemma recur_conj2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g : E → E) (β lam : ℝ) (xhat xstar : ℕ → E) (m : ℕ)
    (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hlow : ∀ x y, F x + ⟪g x, y - x⟫_ℝ ≤ F y)
    (hup : ∀ x y, F y ≤ F x + ⟪g x, y - x⟫_ℝ + β / 2 * ‖y - x‖ ^ 2)
    (hmin : ∀ r y, recurReg F lam xhat r (xstar r) ≤ recurReg F lam xhat r y) :
    ‖xstar (m + 1) - xstar m‖ ≤ 2 * ‖xhat (m + 1) - xstar m‖ := by
  have hstep := recur_step_inner F g β lam xhat xstar m hβ hlam hlow hup hmin
  have h1 := recur_conj1 F g β lam xhat xstar m hβ hlam hlow hup hmin
  have hcs := real_inner_le_norm (xhat (m + 1) - xstar (m + 1)) (xstar (m + 1) - xstar m)
  have hN1 : ‖xhat (m + 1) - xstar (m + 1)‖ = ‖xstar (m + 1) - xhat (m + 1)‖ :=
    norm_sub_rev _ _
  have hu' : (2 : ℝ) ≤ 2 ^ (m + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : 0 < lam * 2 ^ (m + 1) := mul_pos hlam (by positivity)
  have hA : lam * ((2 ^ (m + 1) - 1) * ‖xstar (m + 1) - xstar m‖ ^ 2) ≤
      lam * (2 ^ (m + 1) * (‖xhat (m + 1) - xstar (m + 1)‖ * ‖xstar (m + 1) - xstar m‖)) := by
    nlinarith [mul_le_mul_of_nonneg_left hcs hpos.le]
  have hB := le_of_mul_le_mul_left hA hlam
  have hN := norm_nonneg (xhat (m + 1) - xstar (m + 1))
  have hp := norm_nonneg (xstar (m + 1) - xstar m)
  have hpN : ‖xstar (m + 1) - xstar m‖ ≤ 2 * ‖xhat (m + 1) - xstar (m + 1)‖ := by
    by_contra hc
    rw [not_le] at hc
    have hD : 0 < ‖xstar (m + 1) - xstar m‖ - 2 * ‖xhat (m + 1) - xstar (m + 1)‖ :=
      sub_pos.mpr hc
    have hu1 : (0 : ℝ) < 2 ^ (m + 1) - 1 := by linarith
    have hpp : 0 < ‖xstar (m + 1) - xstar m‖ := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (mul_nonneg hN hp),
      mul_pos (mul_pos hu1 hpp) hD]
  linarith

/-- The round objective at the centre `x̂(m+1)` exceeds its value at `x*m` by `Λ_m/2 δ²`. -/
private lemma recur_delta_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g : E → E) (β lam : ℝ) (xhat xstar : ℕ → E) (m : ℕ)
    (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hlow : ∀ x y, F x + ⟪g x, y - x⟫_ℝ ≤ F y)
    (hup : ∀ x y, F y ≤ F x + ⟪g x, y - x⟫_ℝ + β / 2 * ‖y - x‖ ^ 2)
    (hmin : ∀ r y, recurReg F lam xhat r (xstar r) ≤ recurReg F lam xhat r y) :
    lam * (2 ^ (m + 1) - 1) / 2 * ‖xhat (m + 1) - xstar m‖ ^ 2 ≤
      recurErr F lam xhat xstar (m + 1) := by
  obtain ⟨H, hH⟩ : ∃ H : E → E, ∀ z, H z =
      g z + ∑ k ∈ Finset.range (m + 1), (lam * 2 ^ k) • (z - xhat k) :=
    ⟨fun z => g z + ∑ k ∈ Finset.range (m + 1), (lam * 2 ^ k) • (z - xhat k), fun z => rfl⟩
  have hH0 := recur_grad_zero F g H β lam xhat m hβ hlam hH hup (xstar m) (hmin m)
  have h := recur_lower F g H lam xhat m hH hlow (xstar m) (xhat (m + 1))
  rw [hH0, inner_zero_left, add_zero] at h
  unfold recurErr
  simp only [Nat.add_sub_cancel]
  linarith

/-- The third bound: `δ (m+1) ≤ (2 e (m+1) / Λ_m)^{1/2}`. -/
private lemma recur_conj3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g : E → E) (β lam : ℝ) (xhat xstar : ℕ → E) (m : ℕ)
    (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hlow : ∀ x y, F x + ⟪g x, y - x⟫_ℝ ≤ F y)
    (hup : ∀ x y, F y ≤ F x + ⟪g x, y - x⟫_ℝ + β / 2 * ‖y - x‖ ^ 2)
    (hmin : ∀ r y, recurReg F lam xhat r (xstar r) ≤ recurReg F lam xhat r y) :
    ‖xhat (m + 1) - xstar m‖ ≤
      Real.sqrt (2 * recurErr F lam xhat xstar (m + 1) / (lam * (2 ^ (m + 1) - 1))) := by
  have hd := recur_delta_sq F g β lam xhat xstar m hβ hlam hlow hup hmin
  have hL := recur_lam_pos lam hlam m
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  rw [le_div_iff₀ hL]
  linarith

/-- The value bound: `F^{(r)}(x*r) ≤ F(x̂0) + ∑_{1≤k≤r} e k`. -/
private lemma recur_value {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (lam : ℝ) (xhat xstar : ℕ → E)
    (hmin : ∀ r y, recurReg F lam xhat r (xstar r) ≤ recurReg F lam xhat r y) (r : ℕ) :
    recurReg F lam xhat r (xstar r) ≤
      F (xhat 0) + ∑ k ∈ Finset.Icc 1 r, recurErr F lam xhat xstar k := by
  induction r with
  | zero =>
    have h := hmin 0 (xhat 0)
    have e0 : recurReg F lam xhat 0 (xhat 0) = F (xhat 0) := by
      rw [recur_reg_zero, sub_self]
      simp
    rw [e0] at h
    rw [Finset.Icc_eq_empty (show ¬ (1 : ℕ) ≤ 0 by norm_num), Finset.sum_empty, add_zero]
    exact h
  | succ r ih =>
    have h1 := hmin (r + 1) (xhat (r + 1))
    have h2 : recurReg F lam xhat (r + 1) (xhat (r + 1)) = recurReg F lam xhat r (xhat (r + 1)) := by
      rw [recur_reg_succ, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    have h3 : recurErr F lam xhat xstar (r + 1) =
        recurReg F lam xhat r (xhat (r + 1)) - recurReg F lam xhat r (xstar r) := by
      unfold recurErr
      simp only [Nat.add_sub_cancel]
    rw [Finset.sum_Icc_succ_top (show 1 ≤ r + 1 by omega)]
    linarith

/-- The first centre is close to the minimiser of round `0`: `λ ‖x*0 - x̂0‖² ≤ 2Δ`. -/
private lemma recur_dist_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (lam Δ : ℝ) (xhat xstar : ℕ → E)
    (hΔ : ∀ y, F (xhat 0) - F y ≤ Δ)
    (hmin : ∀ r y, recurReg F lam xhat r (xstar r) ≤ recurReg F lam xhat r y) :
    lam * ‖xstar 0 - xhat 0‖ ^ 2 ≤ 2 * Δ := by
  have h := hmin 0 (xhat 0)
  have e0 : recurReg F lam xhat 0 (xhat 0) = F (xhat 0) := by
    rw [recur_reg_zero, sub_self]
    simp
  rw [recur_reg_zero, e0] at h
  have hd := hΔ (xstar 0)
  linarith

/-- The key step of the gradient bound: `λ_t δ_t ≤ 2 (λ_t e_t)^{1/2}`, from
`Λ_{t-1} δ_t² / 2 ≤ e_t` and `λ_t ≤ 2 Λ_{t-1}`. -/
private lemma recur_lam_delta_le (lam u d e : ℝ) (hlam : 0 < lam) (hu : 2 ≤ u) (hd : 0 ≤ d)
    (h : lam * (u - 1) / 2 * d ^ 2 ≤ e) :
    lam * u * d ≤ 2 * Real.sqrt (lam * u * e) := by
  have hk : 0 ≤ lam * (u - 1) / 2 * d ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg hlam.le (by linarith)) (by norm_num)) (sq_nonneg _)
  have he : 0 ≤ e := le_trans hk h
  have hlu : 0 ≤ lam * u := mul_nonneg hlam.le (by linarith)
  have h1 : lam * u * d ^ 2 ≤ 4 * e := by
    nlinarith [mul_nonneg (mul_nonneg hlam.le (sub_nonneg.mpr hu)) (sq_nonneg d)]
  have h2 : (lam * u * d) ^ 2 ≤ 4 * (lam * u * e) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hlu]
  have hs0 : 0 ≤ lam * u * e := mul_nonneg hlu he
  have hs : Real.sqrt (lam * u * e) ^ 2 = lam * u * e := Real.sq_sqrt hs0
  have hX : 0 ≤ lam * u * d := mul_nonneg hlu hd
  nlinarith [Real.sqrt_nonneg (lam * u * e)]

/-- `2 ≤ 2^(m+1)`. -/
private lemma recur_two_le_pow (m : ℕ) : (2 : ℝ) ≤ 2 ^ (m + 1) := by
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- The sum of the centre terms splits into the sum of the weights times `x - p`. -/
private lemma recur_sum_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (xhat : ℕ → E) (x p : E) (S : ℕ) :
    ∑ k ∈ Finset.range (S + 1), (lam * 2 ^ k) • (x - xhat k) =
      (lam * (2 ^ (S + 1) - 1)) • (x - p) +
        ∑ k ∈ Finset.range (S + 1), (lam * 2 ^ k) • (p - xhat k) := by
  rw [← recur_lam_sum lam S, Finset.sum_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← smul_add, sub_add_sub_cancel]

/-- The moves of the centres telescope: `‖x*S - x*0‖ ≤ 2 ∑_{1≤t≤S} δ t`. -/
private lemma recur_telescope {E : Type*} [NormedAddCommGroup E] (xstar xhat : ℕ → E)
    (hB : ∀ m : ℕ, ‖xstar (m + 1) - xstar m‖ ≤ 2 * ‖xhat (m + 1) - xstar m‖) (S : ℕ) :
    ‖xstar S - xstar 0‖ ≤ 2 * ∑ t ∈ Finset.Icc 1 S, ‖xhat t - xstar (t - 1)‖ := by
  induction S with
  | zero =>
    rw [Finset.Icc_eq_empty (show ¬ (1 : ℕ) ≤ 0 by norm_num), Finset.sum_empty, mul_zero,
      sub_self, norm_zero]
  | succ S ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ S + 1 by omega), Nat.add_sub_cancel]
    have h1 := norm_sub_le_three (xstar (S + 1)) (xstar S) (xstar 0)
    have h2 := hB S
    linarith

/-- The weighted distances from `x*S` to the centres:
`∑_{k≤S} λ_k ‖x*S - x̂k‖ ≤ λ ‖x*0 - x̂0‖ + ∑_{1≤t≤S} (λ_t + 2 Λ_{t-1}) δ t`. -/
private lemma recur_triangle {E : Type*} [NormedAddCommGroup E] (lam : ℝ) (hlam : 0 ≤ lam)
    (xstar xhat : ℕ → E)
    (hA : ∀ m : ℕ, ‖xstar (m + 1) - xhat (m + 1)‖ ≤ ‖xhat (m + 1) - xstar m‖)
    (hB : ∀ m : ℕ, ‖xstar (m + 1) - xstar m‖ ≤ 2 * ‖xhat (m + 1) - xstar m‖) (S : ℕ) :
    ∑ k ∈ Finset.range (S + 1), lam * 2 ^ k * ‖xstar S - xhat k‖ ≤
      lam * ‖xstar 0 - xhat 0‖ + ∑ t ∈ Finset.Icc 1 S,
        (lam * 2 ^ t + 2 * (lam * (2 ^ t - 1))) * ‖xhat t - xstar (t - 1)‖ := by
  induction S with
  | zero =>
    rw [Finset.Icc_eq_empty (show ¬ (1 : ℕ) ≤ 0 by norm_num), Finset.sum_empty, add_zero]
    simp
  | succ S ih =>
    have hsplit : ∑ k ∈ Finset.range (S + 1 + 1), lam * 2 ^ k * ‖xstar (S + 1) - xhat k‖ =
        ∑ k ∈ Finset.range (S + 1), lam * 2 ^ k * ‖xstar (S + 1) - xhat k‖ +
          lam * 2 ^ (S + 1) * ‖xstar (S + 1) - xhat (S + 1)‖ :=
      Finset.sum_range_succ _ _
    have hbound1 : ∑ k ∈ Finset.range (S + 1), lam * 2 ^ k * ‖xstar (S + 1) - xhat k‖ ≤
        ∑ k ∈ Finset.range (S + 1), lam * 2 ^ k * ‖xstar S - xhat k‖ +
          lam * (2 ^ (S + 1) - 1) * (2 * ‖xhat (S + 1) - xstar S‖) := by
      rw [← recur_lam_sum lam S, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      have hk : 0 ≤ lam * 2 ^ k := mul_nonneg hlam (by positivity)
      have t1 := norm_sub_le_three (xstar (S + 1)) (xstar S) (xhat k)
      have t3 := mul_le_mul_of_nonneg_left t1 hk
      have t4 := mul_le_mul_of_nonneg_left (hB S) hk
      nlinarith
    have hbound2 : lam * 2 ^ (S + 1) * ‖xstar (S + 1) - xhat (S + 1)‖ ≤
        lam * 2 ^ (S + 1) * ‖xhat (S + 1) - xstar S‖ :=
      mul_le_mul_of_nonneg_left (hA S) (mul_nonneg hlam (by positivity))
    have hc : (lam * 2 ^ (S + 1) + 2 * (lam * (2 ^ (S + 1) - 1))) * ‖xhat (S + 1) - xstar S‖ =
        lam * 2 ^ (S + 1) * ‖xhat (S + 1) - xstar S‖ +
          lam * (2 ^ (S + 1) - 1) * (2 * ‖xhat (S + 1) - xstar S‖) := by
      ring
    rw [Finset.sum_Icc_succ_top (show 1 ≤ S + 1 by omega), Nat.add_sub_cancel, hsplit]
    linarith

/-- The distance travelled, the sixth bound of the recursive regularisation. -/
private lemma recur_conj6 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g : E → E) (β lam Δ : ℝ) (xhat xstar : ℕ → E)
    (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hlow : ∀ x y, F x + ⟪g x, y - x⟫_ℝ ≤ F y)
    (hup : ∀ x y, F y ≤ F x + ⟪g x, y - x⟫_ℝ + β / 2 * ‖y - x‖ ^ 2)
    (hΔ : ∀ y, F (xhat 0) - F y ≤ Δ)
    (hmin : ∀ r y, recurReg F lam xhat r (xstar r) ≤ recurReg F lam xhat r y) (S : ℕ) :
    ‖xhat (S + 1) - xhat 0‖ ≤ Real.sqrt (2 * Δ / lam) +
      2 * ∑ t ∈ Finset.Icc 1 S, ‖xhat t - xstar (t - 1)‖ +
      Real.sqrt (2 * recurErr F lam xhat xstar (S + 1) / (lam * (2 ^ (S + 1) - 1))) := by
  have hB : ∀ m : ℕ, ‖xstar (m + 1) - xstar m‖ ≤ 2 * ‖xhat (m + 1) - xstar m‖ :=
    fun m => recur_conj2 F g β lam xhat xstar m hβ hlam hlow hup hmin
  have h1 := norm_sub_le_three (xhat (S + 1)) (xstar S) (xhat 0)
  have h2 := norm_sub_le_three (xstar S) (xstar 0) (xhat 0)
  have h3 := recur_conj3 F g β lam xhat xstar S hβ hlam hlow hup hmin
  have h4 := recur_telescope xstar xhat hB S
  have h0 := recur_dist_zero F lam Δ xhat xstar hΔ hmin
  have h5 : ‖xstar 0 - xhat 0‖ ≤ Real.sqrt (2 * Δ / lam) := by
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    rw [le_div_iff₀ hlam]
    linarith
  linarith

/-- The gradient at the output, the fourth bound of the recursive regularisation. -/
private lemma recur_conj4 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g : E → E) (β lam Δ : ℝ) (xhat xstar : ℕ → E)
    (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hlow : ∀ x y, F x + ⟪g x, y - x⟫_ℝ ≤ F y)
    (hup : ∀ x y, F y ≤ F x + ⟪g x, y - x⟫_ℝ + β / 2 * ‖y - x‖ ^ 2)
    (hΔ : ∀ y, F (xhat 0) - F y ≤ Δ)
    (hmin : ∀ r y, recurReg F lam xhat r (xstar r) ≤ recurReg F lam xhat r y) (S : ℕ) :
    ‖g (xhat (S + 1))‖ ≤ Real.sqrt (2 * lam * Δ) +
      6 * ∑ t ∈ Finset.Icc 1 S, Real.sqrt (lam * 2 ^ t * recurErr F lam xhat xstar t) +
      2 * Real.sqrt (2 * (β + lam * (2 ^ (S + 1) - 1)) * recurErr F lam xhat xstar (S + 1)) := by
  obtain ⟨G, hG⟩ : ∃ G : E → E, ∀ z, G z =
      g z + ∑ k ∈ Finset.range (S + 1), (lam * 2 ^ k) • (z - xhat k) :=
    ⟨fun z => g z + ∑ k ∈ Finset.range (S + 1), (lam * 2 ^ k) • (z - xhat k), fun z => rfl⟩
  have hA : ∀ m : ℕ, ‖xstar (m + 1) - xhat (m + 1)‖ ≤ ‖xhat (m + 1) - xstar m‖ :=
    fun m => recur_conj1 F g β lam xhat xstar m hβ hlam hlow hup hmin
  have hB : ∀ m : ℕ, ‖xstar (m + 1) - xstar m‖ ≤ 2 * ‖xhat (m + 1) - xstar m‖ :=
    fun m => recur_conj2 F g β lam xhat xstar m hβ hlam hlow hup hmin
  have hL := recur_lam_pos lam hlam S
  -- the field at the output
  have hGz : ‖G (xhat (S + 1))‖ ≤
      Real.sqrt (2 * (β + lam * (2 ^ (S + 1) - 1)) * recurErr F lam xhat xstar (S + 1)) := by
    have h := recur_grad_sq F g G β lam xhat S hβ hlam hG hup (xhat (S + 1)) (xstar S)
      (hmin S)
    have he : recurErr F lam xhat xstar (S + 1) =
        recurReg F lam xhat S (xhat (S + 1)) - recurReg F lam xhat S (xstar S) := by
      unfold recurErr
      simp only [Nat.add_sub_cancel]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    rw [he]
    exact h
  -- the field vanishes at the minimiser of round S, and the centre moves are bounded by it
  have hGP : G (xstar S) = 0 :=
    recur_grad_zero F g G β lam xhat S hβ hlam hG hup (xstar S) (hmin S)
  have hmove := recur_grad_norm_le F g G lam xhat S hlam hG hlow (xhat (S + 1)) (xstar S) hGP
  -- the field of the objective splits off the centre terms
  have hgz : g (xhat (S + 1)) = G (xhat (S + 1)) -
      (lam * (2 ^ (S + 1) - 1)) • (xhat (S + 1) - xstar S) -
      ∑ k ∈ Finset.range (S + 1), (lam * 2 ^ k) • (xstar S - xhat k) := by
    have h := hG (xhat (S + 1))
    rw [recur_sum_split lam xhat (xhat (S + 1)) (xstar S) S] at h
    rw [h]
    abel
  have hnorm : ‖g (xhat (S + 1))‖ ≤ ‖G (xhat (S + 1))‖ +
      lam * (2 ^ (S + 1) - 1) * ‖xhat (S + 1) - xstar S‖ +
      ∑ k ∈ Finset.range (S + 1), lam * 2 ^ k * ‖xstar S - xhat k‖ := by
    rw [hgz]
    have h1 := norm_sub_le (G (xhat (S + 1)) - (lam * (2 ^ (S + 1) - 1)) •
      (xhat (S + 1) - xstar S)) (∑ k ∈ Finset.range (S + 1), (lam * 2 ^ k) • (xstar S - xhat k))
    have h2 := norm_sub_le (G (xhat (S + 1))) ((lam * (2 ^ (S + 1) - 1)) •
      (xhat (S + 1) - xstar S))
    have h3 : ‖(lam * (2 ^ (S + 1) - 1)) • (xhat (S + 1) - xstar S)‖ =
        lam * (2 ^ (S + 1) - 1) * ‖xhat (S + 1) - xstar S‖ := by
      rw [norm_smul, Real.norm_of_nonneg hL.le]
    have h4 : ‖∑ k ∈ Finset.range (S + 1), (lam * 2 ^ k) • (xstar S - xhat k)‖ ≤
        ∑ k ∈ Finset.range (S + 1), lam * 2 ^ k * ‖xstar S - xhat k‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hlam.le (by positivity))]
    linarith
  -- the weighted distances of the centres
  have hQ := recur_triangle lam hlam.le xstar xhat hA hB S
  have hT : ∑ t ∈ Finset.Icc 1 S, (lam * 2 ^ t + 2 * (lam * (2 ^ t - 1))) *
      ‖xhat t - xstar (t - 1)‖ ≤
      ∑ t ∈ Finset.Icc 1 S, 6 * Real.sqrt (lam * 2 ^ t * recurErr F lam xhat xstar t) := by
    apply Finset.sum_le_sum
    intro t ht
    rw [Finset.mem_Icc] at ht
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hd := recur_delta_sq F g β lam xhat xstar m hβ hlam hlow hup hmin
    have hkey := recur_lam_delta_le lam (2 ^ (m + 1)) ‖xhat (m + 1) - xstar m‖
      (recurErr F lam xhat xstar (m + 1)) hlam (recur_two_le_pow m) (norm_nonneg _) hd
    have hδ := mul_nonneg hlam.le (norm_nonneg (xhat (m + 1) - xstar m))
    linarith
  have h0 := recur_dist_zero F lam Δ xhat xstar hΔ hmin
  have h0' : lam * ‖xstar 0 - xhat 0‖ ≤ Real.sqrt (2 * lam * Δ) := by
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left h0 hlam.le]
  have hsum6 : 6 * ∑ t ∈ Finset.Icc 1 S, Real.sqrt (lam * 2 ^ t * recurErr F lam xhat xstar t) =
      ∑ t ∈ Finset.Icc 1 S, 6 * Real.sqrt (lam * 2 ^ t * recurErr F lam xhat xstar t) :=
    Finset.mul_sum _ _ _
  linarith

/-- The recursive regularisation: the six bounds of `RecurSpec`, for the
round objectives `recurReg` and their minimisers `xstar`. -/
theorem recur_bounds : RecurSpec := by
  intro E _ _ F g β lam Δ xhat xstar hβ hlam hlow hup hΔ hmin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact recur_conj1 F g β lam xhat xstar m hβ hlam hlow hup hmin
  · intro r hr
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact recur_conj2 F g β lam xhat xstar m hβ hlam hlow hup hmin
  · intro r hr
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact recur_conj3 F g β lam xhat xstar m hβ hlam hlow hup hmin
  · intro S
    exact recur_conj4 F g β lam Δ xhat xstar hβ hlam hlow hup hΔ hmin S
  · exact recur_value F lam xhat xstar hmin
  · intro S
    exact recur_conj6 F g β lam Δ xhat xstar hβ hlam hlow hup hΔ hmin S

end BcoDim.Lib
