/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecDescentStep
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.Style

/-!
# The convex pieces of a descent step: proofs

Proves the five statements of `BcoDim.Lib.StochApprox.SpecDescentStep` on the regularised objective and on
convexity: the exact two-sided quadratic bounds of `recurReg` (polarization of the squared distances), the
Jensen step for the running mean, continuity of a convex function with a two-sided quadratic bound, continuity
of `recurReg` in the centres and the point, and continuity of a map of the centres that is Lipschitz in the
first `r + 1` of them.
-/

public section

open Filter Topology
open scoped RealInnerProductSpace

namespace BcoDim.Lib

private lemma sum_two_pow (n : ℕ) : ∑ k ∈ Finset.range n, (2 : ℝ) ^ k = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_lam_two_pow_div (lam : ℝ) (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), lam * 2 ^ k / 2 = lam * (2 ^ (r + 1) - 1) / 2 := by
  rw [← Finset.sum_div, ← Finset.mul_sum, sum_two_pow]

private lemma regulariser_expand {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (lam : ℝ)
    (c : ℕ → E) (r : ℕ) (y z : E) :
    ∑ k ∈ Finset.range (r + 1), lam * 2 ^ k / 2 * ‖z - c k‖ ^ 2 =
      ∑ k ∈ Finset.range (r + 1), lam * 2 ^ k / 2 * ‖y - c k‖ ^ 2
        + ⟪∑ k ∈ Finset.range (r + 1), (lam * 2 ^ k) • (y - c k), z - y⟫
        + lam * (2 ^ (r + 1) - 1) / 2 * ‖z - y‖ ^ 2 := by
  have hpt : ∀ k : ℕ, lam * 2 ^ k / 2 * ‖z - c k‖ ^ 2 =
      lam * 2 ^ k / 2 * ‖y - c k‖ ^ 2 + lam * 2 ^ k * ⟪y - c k, z - y⟫
        + lam * 2 ^ k / 2 * ‖z - y‖ ^ 2 := by
    intro k
    have h1 : z - c k = (y - c k) + (z - y) := by abel
    rw [h1, norm_add_sq_real]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, sum_lam_two_pow_div, sum_inner]
  simp only [real_inner_smul_left]

private lemma convex_two_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : E → ℝ)
    (G : E → E) (h : ∀ y z, Φ y + ⟪G y, z - y⟫ ≤ Φ z) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (u w : E) :
    Φ (a • u + (1 - a) • w) ≤ a * Φ u + (1 - a) * Φ w := by
  set p := a • u + (1 - a) • w with hp
  have h1 := h p u
  have h2 := h p w
  have hsum : a • (u - p) + (1 - a) • (w - p) = 0 := by
    rw [hp]
    module
  have key : a * ⟪G p, u - p⟫ + (1 - a) * ⟪G p, w - p⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hsum, inner_zero_right]
  have e1 := mul_le_mul_of_nonneg_left h1 ha0
  have e2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 ha1)
  linarith

private lemma running_mean_arith (m P Q X v a : ℝ) (hm : 0 < m) (ha : m * a = m - 1)
    (hP : P ≤ a * Q + (1 - a) * X) : m * (P - v) ≤ (m - 1) * (Q - v) + (X - v) := by
  have e1 := mul_le_mul_of_nonneg_left hP hm.le
  have e2 : m * (a * Q + (1 - a) * X) = (m - 1) * Q + X := by
    linear_combination (Q - X) * ha
  linarith

/-- The objective of round `r` is `λ (2^{r+1} - 1)`-strongly convex and `(β + λ (2^{r+1} - 1))`-smooth with the field
`recurGrad`: the exact polarization of the squared distances adds `λ (2^{r+1} - 1) / 2 ‖z - y‖²` to the
first-order expansion of `F`. -/
theorem recurReg_bounds : RecurRegBoundsSpec := by
  intro E _ _ F g β lam c r hlow hup
  refine ⟨fun y z => ?_, fun y z => ?_⟩
  · have h := hlow y z
    unfold recurReg recurGrad
    rw [inner_add_left, regulariser_expand lam c r y z]
    linarith
  · have h := hup y z
    unfold recurReg recurGrad
    rw [inner_add_left, regulariser_expand lam c r y z]
    linarith

/-- The running mean under a function above its tangents: `k (Φ((s + x)/k) - v) ≤ (k - 1)(Φ(s/(k-1)) - v) + (Φ x - v)`,
by convexity at the weights `(k-1)/k` and `1/k`; at `k = 1` both sides are `Φ x - v`. -/
theorem avg_step_le : AvgStepSpec := by
  intro E _ _ Φ G h k s x v hk hs1
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · have hk1 : k = 1 := by omega
    subst hk1
    have hs0 := hs1 rfl
    subst hs0
    simp
  · have hm2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
    set m : ℝ := (k : ℝ) with hm_def
    have hm0 : 0 < m := by linarith
    have hmne : m ≠ 0 := hm0.ne'
    have hm1ne : m - 1 ≠ 0 := (by linarith : (0 : ℝ) < m - 1).ne'
    have ha0 : 0 ≤ (m - 1) / m := div_nonneg (by linarith) hm0.le
    have ha1 : (m - 1) / m ≤ 1 := (div_le_one hm0).2 (by linarith)
    have hma : m * ((m - 1) / m) = m - 1 := by
      field_simp
    have hsplit : (1 / m) • (s + x) = ((m - 1) / m) • ((1 / (m - 1)) • s) + (1 - (m - 1) / m) • x := by
      have e1 : (m - 1) / m * (1 / (m - 1)) = 1 / m := by
        field_simp
      have e2 : 1 - (m - 1) / m = 1 / m := by
        field_simp
        ring
      rw [smul_smul, e1, e2, smul_add]
    rw [hsplit]
    exact running_mean_arith m _ _ _ v ((m - 1) / m) hm0 hma (convex_two_point Φ G h _ ha0 ha1 _ _)

/-- A function with the two-sided quadratic bounds of a convex smooth function is continuous: `|F y - F x|` is at
most `‖g x‖ ‖y - x‖ + |β|/2 ‖y - x‖²`, which tends to `0`. -/
theorem continuous_of_bounds : ContinuousOfBoundsSpec := by
  intro E _ _ F g β hlow hup
  refine continuous_iff_continuousAt.2 fun x => ?_
  show Tendsto F (𝓝 x) (𝓝 (F x))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun y : E => ‖g x‖ * ‖y - x‖ + |β| / 2 * ‖y - x‖ ^ 2) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : E => ‖g x‖ * ‖y - x‖ + |β| / 2 * ‖y - x‖ ^ 2) := by
      fun_prop
    have h0 := hc.tendsto x
    simpa using h0
  have hbound : ∀ y : E, ‖F y - F x‖ ≤ ‖g x‖ * ‖y - x‖ + |β| / 2 * ‖y - x‖ ^ 2 := by
    intro y
    have hl := hlow x y
    have hu := hup x y
    have hi := abs_real_inner_le_norm (g x) (y - x)
    have hneg := neg_abs_le ⟪g x, y - x⟫
    have hpos := le_abs_self ⟪g x, y - x⟫
    have hb : β / 2 * ‖y - x‖ ^ 2 ≤ |β| / 2 * ‖y - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self β]) (sq_nonneg _)
    have hN : 0 ≤ |β| / 2 * ‖y - x‖ ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith
    · linarith
  exact squeeze_zero (fun y => norm_nonneg _) hbound hlim

/-- `recurReg` is continuous in the centres (product topology) and the point, and reads only the first `r + 1`
centres. -/
theorem recurReg_continuous : RecurRegContinuousSpec := by
  intro E _ _ F lam r hF
  refine ⟨?_, ?_⟩
  · unfold recurReg
    fun_prop
  · intro c c' h
    funext x
    unfold recurReg
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [h k (by have := Finset.mem_range.mp hk; omega)]

/-- A map of the centres Lipschitz in the first `r + 1` of them is continuous for the product topology and reads only
those: the bound makes the map continuous at each centre, and it is constant on the centres that agree up to `r`. -/
theorem min_continuous : MinContinuousSpec := by
  intro E _ m r A w hA hLip
  have hloc : ∀ c c' : ℕ → E, (∀ k ≤ r, c k = c' k) → m c = m c' := by
    intro c c' h
    have h0 : ∑ k ∈ Finset.range (r + 1), w k * ‖c k - c' k‖ = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [h k (by have := Finset.mem_range.mp hk; omega), sub_self, norm_zero, mul_zero]
    have hn : ‖m c - m c'‖ ≤ 0 := by
      have hL := hLip c c'
      rw [h0] at hL
      by_contra hc
      rw [not_le] at hc
      have := mul_pos hA hc
      linarith
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hn)
  refine ⟨?_, hloc⟩
  rw [continuous_iff_continuousAt]
  intro c
  show Tendsto m (𝓝 c) (𝓝 (m c))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hG : Continuous (fun c' : ℕ → E => A⁻¹ * ∑ k ∈ Finset.range (r + 1), w k * ‖c' k - c k‖) := by
    fun_prop
  have hG0 : Tendsto (fun c' : ℕ → E => A⁻¹ * ∑ k ∈ Finset.range (r + 1), w k * ‖c' k - c k‖) (𝓝 c) (𝓝 0) := by
    have h0 := hG.tendsto c
    simpa using h0
  have hA0 : A ≠ 0 := hA.ne'
  refine squeeze_zero (fun c' => norm_nonneg _) (fun c' => ?_) hG0
  show ‖m c' - m c‖ ≤ A⁻¹ * ∑ k ∈ Finset.range (r + 1), w k * ‖c' k - c k‖
  calc ‖m c' - m c‖ = A⁻¹ * (A * ‖m c' - m c‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hA0, one_mul]
    _ ≤ A⁻¹ * ∑ k ∈ Finset.range (r + 1), w k * ‖c' k - c k‖ :=
        mul_le_mul_of_nonneg_left (hLip c' c) (inv_nonneg.2 hA.le)

end BcoDim.Lib
