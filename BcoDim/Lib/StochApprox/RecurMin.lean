/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecDescent
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.Style

/-!
# Recursive regularisation: the minimisers of the round objectives (proof of `RecurMinSpec`)

Proves `BcoDim.Lib.RecurMinSpec`: the objective `recurReg F lam c r` of round `r` is continuous and tends to infinity
in a finite dimensional space, so it has a minimiser `m c`. At a minimiser the field plus the weighted pulls to the
centres vanishes; with the monotonicity of the field this gives `Λ_r ‖m c - m c'‖ ≤ ∑ λ_k ‖c k - c' k‖`, where
`Λ_r = λ (2^{r+1} - 1)` is the sum of the weights `λ 2^k`, `k ≤ r`.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace
open Filter Topology

namespace BcoDim.Lib

/-- The weights `λ 2^k` of the centres `k ≤ r` sum to `λ (2^{r+1} - 1)`. -/
private lemma recur_min_lam_sum (lam : ℝ) (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), lam * 2 ^ k = lam * (2 ^ (r + 1) - 1) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The total weight `λ (2^{r+1} - 1)` is positive when `λ > 0`. -/
private lemma recur_min_lam_pos {lam : ℝ} (hlam : 0 < lam) (r : ℕ) :
    0 < lam * (2 ^ (r + 1) - 1) := by
  have h : (1 : ℝ) < 2 ^ (r + 1) := one_lt_pow₀ one_lt_two (Nat.succ_ne_zero r)
  exact mul_pos hlam (by linarith)

/-- The squared distance after a move `u - t G` from `u`. -/
private lemma recur_min_norm_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u G : E) (t : ℝ) :
    ‖u - t • G‖ ^ 2 = ‖u‖ ^ 2 - 2 * t * ⟪u, G⟫_ℝ + t ^ 2 * ‖G‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- Half the squared norm of `y` minus the squared norm of a centre bounds the squared distance from `y` to it. -/
private lemma recur_min_norm_sq_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y c : E) : ‖y‖ ^ 2 / 2 - ‖c‖ ^ 2 ≤ ‖y - c‖ ^ 2 := by
  have h1 : ‖y‖ ≤ ‖y - c‖ + ‖c‖ := by
    calc ‖y‖ = ‖(y - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
  have h2 : ‖y‖ * ‖y‖ ≤ (‖y - c‖ + ‖c‖) * (‖y - c‖ + ‖c‖) :=
    mul_self_le_mul_self (norm_nonneg _) h1
  nlinarith [sq_nonneg (‖y - c‖ - ‖c‖)]

/-- A field with the two bounds of `RecurSpec` makes `F` continuous. -/
private lemma recur_min_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g : E → E) (β : ℝ) (hβ : 0 ≤ β)
    (hlow : ∀ x y, F x + ⟪g x, y - x⟫_ℝ ≤ F y)
    (hup : ∀ x y, F y ≤ F x + ⟪g x, y - x⟫_ℝ + β / 2 * ‖y - x‖ ^ 2) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  show Tendsto F (𝓝 x) (𝓝 (F x))
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hb : ∀ y, ‖F y - F x‖ ≤ ‖g x‖ * ‖y - x‖ + β / 2 * ‖y - x‖ ^ 2 := by
    intro y
    have h1 := hlow x y
    have h2 := hup x y
    have h3 := abs_le.1 (abs_real_inner_le_norm (g x) (y - x))
    have hB : 0 ≤ β / 2 * ‖y - x‖ ^ 2 := mul_nonneg (div_nonneg hβ zero_le_two) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [h3.1]
    · linarith [h3.2]
  have hc : Continuous (fun y : E => ‖y - x‖) := (continuous_id.sub continuous_const).norm
  have h0 : Tendsto (fun y : E => ‖y - x‖) (𝓝 x) (𝓝 0) := by
    have := hc.tendsto x
    simpa using this
  have hA : Tendsto (fun y : E => ‖g x‖ * ‖y - x‖ + β / 2 * ‖y - x‖ ^ 2) (𝓝 x) (𝓝 0) := by
    have := (h0.const_mul ‖g x‖).add ((h0.pow 2).const_mul (β / 2))
    simpa using this
  exact squeeze_zero (fun y => norm_nonneg _) hb hA

/-- The objective of round `r` is bounded below by a function of `‖y‖` tending to infinity. -/
private lemma recur_min_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g : E → E) (lam : ℝ) (hlam : 0 < lam) (c : ℕ → E) (r : ℕ)
    (hlow : ∀ x y, F x + ⟪g x, y - x⟫_ℝ ≤ F y) (y : E) :
    ‖y‖ * (lam * (2 ^ (r + 1) - 1) * ‖y‖ / 4 - ‖g 0‖) +
        (F 0 - ∑ k ∈ Finset.range (r + 1), lam * 2 ^ k / 2 * ‖c k‖ ^ 2) ≤ recurReg F lam c r y := by
  unfold recurReg
  have h1 := hlow 0 y
  rw [sub_zero] at h1
  have h2 := abs_le.1 (abs_real_inner_le_norm (g 0) y)
  have h3 : ∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k * (‖y‖ ^ 2 / 4) - lam * 2 ^ k / 2 * ‖c k‖ ^ 2) ≤
      ∑ k ∈ Finset.range (r + 1), lam * 2 ^ k / 2 * ‖y - c k‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro k _
    have hw : 0 ≤ lam * 2 ^ k / 2 := div_nonneg (mul_nonneg hlam.le (by positivity)) (by norm_num)
    have := mul_le_mul_of_nonneg_left (recur_min_norm_sq_lower y (c k)) hw
    nlinarith [this]
  have hA : ∑ k ∈ Finset.range (r + 1), lam * 2 ^ k * (‖y‖ ^ 2 / 4) =
      lam * (2 ^ (r + 1) - 1) * ‖y‖ ^ 2 / 4 := by
    rw [← Finset.sum_mul, recur_min_lam_sum lam r]
    ring
  rw [Finset.sum_sub_distrib, hA] at h3
  linarith [h1, h2.1, h3]

/-- The objective of round `r` has a minimiser, as it is continuous and tends to infinity. -/
private lemma recur_min_exists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → ℝ) (g : E → E) (β : ℝ) (hβ : 0 ≤ β) (lam : ℝ) (hlam : 0 < lam)
    (hlow : ∀ x y, F x + ⟪g x, y - x⟫_ℝ ≤ F y)
    (hup : ∀ x y, F y ≤ F x + ⟪g x, y - x⟫_ℝ + β / 2 * ‖y - x‖ ^ 2) (c : ℕ → E) (r : ℕ) :
    ∃ y : E, ∀ z : E, recurReg F lam c r y ≤ recurReg F lam c r z := by
  have hF : Continuous F := recur_min_continuous F g β hβ hlow hup
  have hcont : Continuous (recurReg F lam c r) := by
    unfold recurReg
    fun_prop
  have hΛpos := recur_min_lam_pos hlam r
  have hid : Tendsto (fun t : ℝ => t) atTop atTop := tendsto_id
  have hφ : Tendsto (fun t : ℝ => t * (lam * (2 ^ (r + 1) - 1) * t / 4 - ‖g 0‖) +
      (F 0 - ∑ k ∈ Finset.range (r + 1), lam * 2 ^ k / 2 * ‖c k‖ ^ 2)) atTop atTop := by
    have h1 : Tendsto (fun t : ℝ => lam * (2 ^ (r + 1) - 1) * t / 4 - ‖g 0‖) atTop atTop := by
      have h := (hid.const_mul_atTop hΛpos).atTop_div_const (by norm_num : (0 : ℝ) < 4)
      have h' := tendsto_atTop_add_const_right atTop (-‖g 0‖) h
      simpa [sub_eq_add_neg] using h'
    have h2 := hid.atTop_mul_atTop₀ h1
    exact tendsto_atTop_add_const_right atTop _ h2
  obtain ⟨y, hy⟩ := hcont.exists_forall_le
    (tendsto_atTop_mono (fun y => recur_min_lower F g lam hlam c r hlow y)
      (hφ.comp tendsto_norm_cocompact_atTop))
  exact ⟨y, hy⟩

/-- First-order condition at a minimiser of the round objective: the field plus the weighted pulls to the centres
vanishes. -/
private lemma recur_min_foc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (g : E → E) (β lam Λ : ℝ) (r : ℕ) (hβ : 0 ≤ β) (hΛ : 0 < Λ)
    (hsum : ∑ k ∈ Finset.range (r + 1), lam * 2 ^ k = Λ)
    (hup : ∀ x y, F y ≤ F x + ⟪g x, y - x⟫_ℝ + β / 2 * ‖y - x‖ ^ 2)
    (c : ℕ → E) (y : E) (hy : ∀ z, recurReg F lam c r y ≤ recurReg F lam c r z) :
    g y + ∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (y - c k) = 0 := by
  obtain ⟨H, hH⟩ : ∃ H : E, H = ∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (y - c k) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : E, G = g y + H := ⟨_, rfl⟩
  rw [← hH, ← hG]
  have hpos : 0 < β + Λ := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (β + Λ) := ⟨_, rfl⟩
  have ht_pos : 0 < t := by
    rw [ht]
    exact div_pos one_pos hpos
  have hst : (β + Λ) * t = 1 := by
    rw [ht]
    exact mul_one_div_cancel hpos.ne'
  have hshift : ∀ k : ℕ, ‖y - t • G - c k‖ ^ 2 =
      ‖y - c k‖ ^ 2 - 2 * t * ⟪y - c k, G⟫_ℝ + t ^ 2 * ‖G‖ ^ 2 := by
    intro k
    rw [sub_right_comm, recur_min_norm_shift]
  have hterm : ∀ k ∈ Finset.range (r + 1), lam * 2 ^ k / 2 * ‖y - t • G - c k‖ ^ 2 =
      lam * 2 ^ k / 2 * ‖y - c k‖ ^ 2 - t * ⟪(lam * 2 ^ k) • (y - c k), G⟫_ℝ +
        (lam * 2 ^ k) * (t ^ 2 * ‖G‖ ^ 2 / 2) := by
    intro k _
    rw [hshift k, real_inner_smul_left]
    ring
  have hQ : ∑ k ∈ Finset.range (r + 1), lam * 2 ^ k / 2 * ‖y - t • G - c k‖ ^ 2 =
      ∑ k ∈ Finset.range (r + 1), lam * 2 ^ k / 2 * ‖y - c k‖ ^ 2 - t * ⟪H, G⟫_ℝ +
        Λ * (t ^ 2 * ‖G‖ ^ 2 / 2) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner, ← hH, ← Finset.sum_mul, hsum]
  have hF2 : F (y - t • G) ≤ F y - t * ⟪g y, G⟫_ℝ + β / 2 * (t ^ 2 * ‖G‖ ^ 2) := by
    have h := hup y (y - t • G)
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht_pos, mul_pow] at h
    linarith
  have hGG : ⟪G, G⟫_ℝ = ⟪g y, G⟫_ℝ + ⟪H, G⟫_ℝ := by
    have h : ⟪g y + H, G⟫_ℝ = ⟪g y, G⟫_ℝ + ⟪H, G⟫_ℝ := inner_add_left _ _ _
    rw [← hG] at h
    exact h
  have hGGt : t * ‖G‖ ^ 2 = t * ⟪g y, G⟫_ℝ + t * ⟪H, G⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hGG, mul_add]
  have hz := hy (y - t • G)
  unfold recurReg at hz
  rw [hQ] at hz
  have key : 0 ≤ -(t * ‖G‖ ^ 2) + (β + Λ) / 2 * t ^ 2 * ‖G‖ ^ 2 := by
    linarith
  have hsN : (β + Λ) / 2 * t ^ 2 * ‖G‖ ^ 2 = t * ‖G‖ ^ 2 / 2 := by
    linear_combination (t * ‖G‖ ^ 2 / 2) * hst
  have hle : t * ‖G‖ ^ 2 ≤ 0 := by linarith
  have hN0 : ‖G‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (by rw [mul_zero]; exact hle) ht_pos
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm hN0 (sq_nonneg _)))

/-- Claim `RecurMinSpec`: the minimisers of the round objectives, as functions of the centres, are Lipschitz with
constant `Λ_r` on the left and the weighted moves of the centres on the right. -/
theorem exists_lipschitz_recurReg_min : RecurMinSpec := by
  unfold RecurMinSpec
  intro E _ _ _ F g β lam hβ hlam hlow hup r
  have hex : ∀ c : ℕ → E, ∃ y : E, ∀ z : E, recurReg F lam c r y ≤ recurReg F lam c r z :=
    fun c => recur_min_exists F g β hβ lam hlam hlow hup c r
  choose m hm using hex
  refine ⟨m, hm, fun c c' => ?_⟩
  have hΛ := recur_min_lam_pos hlam r
  have hsum := recur_min_lam_sum lam r
  have hG1 := recur_min_foc F g β lam (lam * (2 ^ (r + 1) - 1)) r hβ hΛ hsum hup c (m c) (hm c)
  have hG2 := recur_min_foc F g β lam (lam * (2 ^ (r + 1) - 1)) r hβ hΛ hsum hup c' (m c') (hm c')
  -- the vector identity: `g (m c) - g (m c') = V - Λ (m c - m c')` with `V = ∑ λ_k (c k - c' k)`
  have hterm : ∀ k : ℕ, (lam * 2 ^ k) • (m c - c k) - (lam * 2 ^ k) • (m c' - c' k) =
      (lam * 2 ^ k) • (m c - m c') - (lam * 2 ^ k) • (c k - c' k) := by
    intro k
    simp only [smul_sub]
    abel
  have e1 : ∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (m c - c k) -
      ∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (m c' - c' k) =
      (lam * (2 ^ (r + 1) - 1)) • (m c - m c') -
        ∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (c k - c' k) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_sub_distrib,
      ← Finset.sum_smul, hsum]
  have h1 : g (m c) = -∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (m c - c k) :=
    eq_neg_of_add_eq_zero_left hG1
  have h2 : g (m c') = -∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (m c' - c' k) :=
    eq_neg_of_add_eq_zero_left hG2
  have e3 : g (m c) - g (m c') = -(∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (m c - c k) -
      ∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (m c' - c' k)) := by
    rw [h1, h2]
    abel
  have hvec : g (m c) - g (m c') = (∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (c k - c' k)) -
      (lam * (2 ^ (r + 1) - 1)) • (m c - m c') := by
    rw [e3, e1, neg_sub]
  -- monotonicity of the field
  have hmono : 0 ≤ ⟪g (m c) - g (m c'), m c - m c'⟫_ℝ := by
    have h1 := hlow (m c) (m c')
    have h2 := hlow (m c') (m c)
    have h3 : ⟪g (m c), m c' - m c⟫_ℝ = -⟪g (m c), m c - m c'⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    rw [inner_sub_left]
    linarith
  have hkey : (lam * (2 ^ (r + 1) - 1)) * ‖m c - m c'‖ ^ 2 ≤
      ⟪∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (c k - c' k), m c - m c'⟫_ℝ := by
    have h := hmono
    rw [hvec, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    linarith
  have hV : ‖∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (c k - c' k)‖ ≤
      ∑ k ∈ Finset.range (r + 1), lam * 2 ^ k * ‖c k - c' k‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hlam (by positivity))]
  have hS : 0 ≤ ∑ k ∈ Finset.range (r + 1), lam * 2 ^ k * ‖c k - c' k‖ :=
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg hlam.le (by positivity)) (norm_nonneg _)
  have hcs := real_inner_le_norm (∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (c k - c' k)) (m c - m c')
  rcases eq_or_lt_of_le (norm_nonneg (m c - m c')) with h0 | hpos
  · rw [← h0, mul_zero]
    exact hS
  · refine le_of_mul_le_mul_right ?_ hpos
    nlinarith [mul_le_mul_of_nonneg_right hV (norm_nonneg (m c - m c'))]

end BcoDim.Lib
