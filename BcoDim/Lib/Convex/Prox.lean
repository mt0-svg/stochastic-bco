/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.Spec
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Lemma

/-!
# The proximal point of a differentiable convex function exists and is unique

For a convex differentiable `ψ` on a finite-dimensional inner product space and a point `a`, the
function `x ↦ (1/2)‖x - a‖² + ψ x` has a unique minimiser `Y`, and `a - Y` is a subgradient of `ψ`
at `Y` (Moreau, Bull. Soc. Math. France 1965). The proof uses convexity along segments, the
first-order bound `ψ 0 + ψ'(0) x ≤ ψ x` for the existence of a minimiser, and compactness.
-/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

namespace ProxAux

/-- Minimality of the proximal point gives the subgradient inequality at it. -/
private lemma subgrad_of_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (a Y : E) (hψ : ConvexOn ℝ Set.univ ψ)
    (hmin : ∀ x, (1 / 2) * ‖Y - a‖ ^ 2 + ψ Y ≤ (1 / 2) * ‖x - a‖ ^ 2 + ψ x) (z : E) :
    ψ Y + ⟪a - Y, z - Y⟫ ≤ ψ z := by
  by_contra hcon
  have hcon' : ψ z < ψ Y + ⟪a - Y, z - Y⟫ := not_le.1 hcon
  have hK : 0 < ⟪a - Y, z - Y⟫ - (ψ z - ψ Y) := by linarith
  obtain ⟨s, hs0, hs1, hsk⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      s * (‖z - Y‖ ^ 2 + 1) ≤ ⟪a - Y, z - Y⟫ - (ψ z - ψ Y) := by
    have hD : 0 < ‖z - Y‖ ^ 2 + 1 := by positivity
    refine ⟨min 1 ((⟪a - Y, z - Y⟫ - (ψ z - ψ Y)) / (‖z - Y‖ ^ 2 + 1)),
      lt_min one_pos (div_pos hK hD), min_le_left _ _, ?_⟩
    have h := min_le_right 1 ((⟪a - Y, z - Y⟫ - (ψ z - ψ Y)) / (‖z - Y‖ ^ 2 + 1))
    rwa [le_div_iff₀ hD] at h
  -- convexity along the segment from `Y` to `z`
  have hconv : ψ (Y + s • (z - Y)) ≤ ψ Y + s * (ψ z - ψ Y) := by
    have h := hψ.2 (Set.mem_univ Y) (Set.mem_univ z) (by linarith : (0 : ℝ) ≤ 1 - s) hs0.le
      (by ring : (1 - s) + s = 1)
    have e : (1 - s) • Y + s • z = Y + s • (z - Y) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [e] at h
    simp only [smul_eq_mul] at h
    nlinarith [h]
  -- expansion of the quadratic term along the segment
  have hq : ‖Y + s • (z - Y) - a‖ ^ 2
      = ‖Y - a‖ ^ 2 - 2 * s * ⟪a - Y, z - Y⟫ + s ^ 2 * ‖z - Y‖ ^ 2 := by
    have e : Y + s • (z - Y) - a = s • (z - Y) - (a - Y) := by abel
    rw [e, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs0.le, real_inner_smul_left,
      norm_sub_rev a Y, real_inner_comm (a - Y) (z - Y)]
    ring
  have hm := hmin (Y + s • (z - Y))
  rw [hq] at hm
  have E1 : 0 ≤ s * (ψ z - ψ Y) - s * ⟪a - Y, z - Y⟫ + s ^ 2 / 2 * ‖z - Y‖ ^ 2 := by
    nlinarith [hm, hconv]
  nlinarith [E1, mul_le_mul_of_nonneg_left hsk hs0.le, mul_pos hs0 hK, mul_pos hs0 hs0]

/-- Two points that both satisfy the subgradient inequality of `ψ` at `a - Y` coincide. -/
private lemma eq_of_subgrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (a Y Y' : E) (h1 : ∀ z, ψ Y + ⟪a - Y, z - Y⟫ ≤ ψ z)
    (h2 : ∀ z, ψ Y' + ⟪a - Y', z - Y'⟫ ≤ ψ z) : Y = Y' := by
  have k1 := h1 Y'
  have k2 := h2 Y
  have e1 : a - Y = (a - Y') + (Y' - Y) := by abel
  have e2 : Y - Y' = -(Y' - Y) := by abel
  rw [e1, inner_add_left] at k1
  rw [e2, inner_neg_right] at k2
  have hle : ⟪Y' - Y, Y' - Y⟫ ≤ 0 := by linarith
  rw [real_inner_self_eq_norm_sq] at hle
  have hn : ‖Y' - Y‖ = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hle (sq_nonneg _))
  exact (sub_eq_zero.1 (norm_eq_zero.1 hn)).symm

/-- A differentiable convex function lies above its tangent at `0`. -/
private lemma tangent_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (hψ : ConvexOn ℝ Set.univ ψ) (hψd : Differentiable ℝ ψ) (x : E) :
    ψ 0 + fderiv ℝ ψ 0 x ≤ ψ x := by
  have hl : HasFDerivAt ψ (fderiv ℝ ψ 0) 0 := (hψd 0).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).smul_const x
    rwa [one_smul] at h
  have hd : HasDerivAt (fun t : ℝ => ψ (t • x)) (fderiv ℝ ψ 0 x) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (hl := hl) (hf := hline) (hy := by simp)
  have hc : ConvexOn ℝ Set.univ (fun t : ℝ => ψ (t • x)) := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
    have h := hψ.2 (Set.mem_univ (s • x)) (Set.mem_univ (t • x)) ha hb hab
    have e : a • (s • x) + b • (t • x) = (a * s + b * t) • x := by
      rw [smul_smul, smul_smul, add_smul]
    rw [e] at h
    simpa [smul_eq_mul] using h
  have hs := hc.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one hd
  rw [slope_def_field] at hs
  simp only [one_smul, zero_smul, sub_zero, div_one] at hs
  linarith

/-- Pure real arithmetic: a parabola `(1/2)t² - M t + K` is positive beyond `2M + |K| + 1`. -/
private lemma quad_pos (t M K : ℝ) (hM : 0 ≤ M) (ht : 2 * M + |K| + 1 < t) :
    0 < (1 / 2) * t ^ 2 - M * t + K := by
  have hK := abs_nonneg K
  have hq : 0 ≤ |K| + 1 := by linarith
  have hA : 0 ≤ t - (|K| + 1) := by linarith
  have hB : 0 ≤ t / 2 - M - (|K| + 1) / 2 := by linarith
  nlinarith [mul_nonneg hA hB, mul_nonneg hA hq, mul_nonneg hq hB, sq_nonneg |K|, neg_abs_le K]

/-- The function `x ↦ (1/2)‖x - a‖² + ψ x` of a convex differentiable `ψ` on a finite-dimensional
space has a global minimiser. -/
private lemma exists_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ψ : E → ℝ) (a : E) (hψ : ConvexOn ℝ Set.univ ψ)
    (hψd : Differentiable ℝ ψ) :
    ∃ Y : E, ∀ x, (1 / 2) * ‖Y - a‖ ^ 2 + ψ Y ≤ (1 / 2) * ‖x - a‖ ^ 2 + ψ x := by
  have hψc : Continuous ψ := hψd.continuous
  have hcont : Continuous (fun x : E => (1 / 2) * ‖x - a‖ ^ 2 + ψ x) := by
    fun_prop
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖fderiv ℝ ψ 0‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact norm_nonneg _
  have hop : ∀ x : E, |fderiv ℝ ψ 0 x| ≤ M * ‖x‖ := fun x => by
    rw [hM, ← Real.norm_eq_abs]
    exact (fderiv ℝ ψ 0).le_opNorm x
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 * M + |ψ 0 - M * ‖a‖ - ψ a| + 1 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    have := abs_nonneg (ψ 0 - M * ‖a‖ - ψ a)
    linarith
  -- outside the ball of radius `R` about `a`, the function is above its value at `a`
  have hout : ∀ x : E, R < ‖x - a‖ → ψ a < (1 / 2) * ‖x - a‖ ^ 2 + ψ x := by
    intro x hx
    have h1 := tangent_le ψ hψ hψd x
    have h2 := (abs_le.1 (hop x)).1
    have hxa : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by
      have := norm_add_le (x - a) a
      rwa [sub_add_cancel] at this
    have h3 : M * ‖x‖ ≤ M * (‖x - a‖ + ‖a‖) := mul_le_mul_of_nonneg_left hxa hM0
    have h4 := quad_pos ‖x - a‖ M (ψ 0 - M * ‖a‖ - ψ a) hM0 (by linarith)
    linarith
  obtain ⟨m, -, hm⟩ := (isCompact_closedBall a R).exists_isMinOn
    ⟨a, Metric.mem_closedBall_self hR0⟩ hcont.continuousOn
  refine ⟨m, fun x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall a R
  · exact isMinOn_iff.1 hm x hx
  · have hxR : R < ‖x - a‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
      exact hx
    have h1 : (1 / 2) * ‖m - a‖ ^ 2 + ψ m ≤ (1 / 2) * ‖a - a‖ ^ 2 + ψ a :=
      isMinOn_iff.1 hm a (Metric.mem_closedBall_self hR0)
    have h0 : (1 / 2) * ‖a - a‖ ^ 2 + ψ a = ψ a := by simp
    have h2 := hout x hxR
    linarith

end ProxAux

/-- The proximal point of a differentiable convex function on a finite-dimensional space exists
and is unique, and its optimality condition holds. -/
theorem existsUnique_prox : ProxSpec := by
  intro E _ _ _ ψ a hψ hψd
  obtain ⟨m, hm⟩ := ProxAux.exists_min ψ a hψ hψd
  have hsub : ∀ z, ψ m + ⟪a - m, z - m⟫ ≤ ψ z := ProxAux.subgrad_of_min ψ a m hψ hm
  refine ExistsUnique.intro m ⟨hm, hsub⟩ fun Y' hY' => ?_
  exact (ProxAux.eq_of_subgrad ψ a m Y' hsub hY'.2).symm

end BcoDim.Lib
