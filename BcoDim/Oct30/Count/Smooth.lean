/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Smooth convex functions: first-order inequalities, the descent lemma, Baillon and Haddad

A convex function `Φ` on a real inner product space with a gradient map `g` that is `L`-Lipschitz satisfies the two
first-order inequalities (`FirstOrder`)

* `Φ x + ⟪g x, y - x⟫ ≤ Φ y` (convexity), and
* `Φ y ≤ Φ x + ⟪g x, y - x⟫ + L/2 ‖y - x‖²` (the descent lemma, Nesterov 2018, Lemma 1.2.3).

From these alone: `‖g x‖² / (2L) ≤ Φ x - f⋆` for a lower bound `f⋆` of `Φ`, and the co-coercivity of Baillon and
Haddad, `‖g x - g y‖² / L ≤ ⟪g x - g y, x - y⟫` (the proof through the tilted function `Φ - ⟪g x, ·⟫`, as in the
local step `hstar` of `norm_gradient_sub_le_of_quadratic_upper_bound` of kls-lean, written here from scratch).

Used by Theorem 6.2 of the paper (its hypothesis (H1) and Step 1) and by the contraction of a stage step.
-/

namespace BcoDim.Oct30.Count

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first-order description of a convex `L`-smooth function `Φ` with gradient map `g`. -/
structure FirstOrder (Φ : E → ℝ) (g : E → E) (L : ℝ) : Prop where
  convex : ∀ x y, Φ x + ⟪g x, y - x⟫ ≤ Φ y
  descent : ∀ x y, Φ y ≤ Φ x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2

namespace FirstOrder

variable {Φ : E → ℝ} {g : E → E} {L : ℝ}

/-- `‖g x‖² / (2L) ≤ Φ x - f⋆` for a lower bound `f⋆` of `Φ`. -/
lemma sq_norm_le (h : FirstOrder Φ g L) (hL : 0 < L) {fs : ℝ} (hfs : ∀ y, fs ≤ Φ y) (x : E) :
    ‖g x‖ ^ 2 / (2 * L) ≤ Φ x - fs := by
  have hd := h.descent x (x - L⁻¹ • g x)
  have h1 : x - L⁻¹ • g x - x = -(L⁻¹ • g x) := by abel
  rw [h1, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos hL] at hd
  have := hfs (x - L⁻¹ • g x)
  have e : L / 2 * (L⁻¹ * ‖g x‖) ^ 2 = ‖g x‖ ^ 2 / (2 * L) := by field_simp
  have e2 : L⁻¹ * ‖g x‖ ^ 2 = 2 * (‖g x‖ ^ 2 / (2 * L)) := by field_simp
  rw [e] at hd
  linarith

/-- The tilted function `Φ - ⟪g x₀, ·⟫` is again first-order, with gradient `g - g x₀`. -/
lemma tilt (h : FirstOrder Φ g L) (x₀ : E) :
    FirstOrder (fun z => Φ z - ⟪g x₀, z⟫) (fun z => g z - g x₀) L where
  convex x y := by
    have := h.convex x y
    simp only [inner_sub_left, inner_sub_right] at this ⊢
    linarith
  descent x y := by
    have := h.descent x y
    simp only [inner_sub_left, inner_sub_right] at this ⊢
    linarith

/-- The Bregman bound of Baillon and Haddad: `‖g y - g x‖² / (2L) ≤ Φ y - Φ x - ⟪g x, y - x⟫`. -/
lemma bregman_ge (h : FirstOrder Φ g L) (hL : 0 < L) (x y : E) :
    ‖g y - g x‖ ^ 2 / (2 * L) ≤ Φ y - Φ x - ⟪g x, y - x⟫ := by
  have ht := h.tilt x
  have hmin : ∀ z, Φ x - ⟪g x, x⟫ ≤ Φ z - ⟪g x, z⟫ := by
    intro z
    have := h.convex x z
    rw [inner_sub_right] at this
    linarith
  have := ht.sq_norm_le hL hmin y
  rw [inner_sub_right]
  linarith

/-- Co-coercivity (Baillon and Haddad): `‖g x - g y‖² / L ≤ ⟪g x - g y, x - y⟫`. -/
lemma cocoercive (h : FirstOrder Φ g L) (hL : 0 < L) (x y : E) :
    ‖g x - g y‖ ^ 2 / L ≤ ⟪g x - g y, x - y⟫ := by
  have h1 := h.bregman_ge hL x y
  have h2 := h.bregman_ge hL y x
  have hn : ‖g x - g y‖ = ‖g y - g x‖ := norm_sub_rev _ _
  have e : ⟪g x - g y, x - y⟫ = -⟪g x, y - x⟫ - ⟪g y, x - y⟫ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [e]
  have e2 : ‖g x - g y‖ ^ 2 / L = ‖g y - g x‖ ^ 2 / (2 * L) + ‖g x - g y‖ ^ 2 / (2 * L) := by
    rw [hn]; field_simp; ring
  rw [e2]
  linarith

/-- The gradient of a first-order function is `L`-Lipschitz. -/
lemma norm_sub_le (h : FirstOrder Φ g L) (hL : 0 < L) (x y : E) :
    ‖g x - g y‖ ≤ L * ‖x - y‖ := by
  have hc := h.cocoercive hL x y
  have hcs := real_inner_le_norm (g x - g y) (x - y)
  have : ‖g x - g y‖ ^ 2 ≤ L * (‖g x - g y‖ * ‖x - y‖) := by
    have := le_trans hc hcs
    rwa [div_le_iff₀ hL, mul_comm] at this
  rcases (norm_nonneg (g x - g y)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

end FirstOrder

section OfConvex

variable [CompleteSpace E] {Φ : E → ℝ} {g : E → E} {L : ℝ}

/-- The derivative of `t ↦ Φ (x + t • d)`. -/
lemma hasDerivAt_line (hg : ∀ x, HasGradientAt Φ (g x) x) (x d : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Φ (x + t • d)) ⟪g (x + t • d), d⟫ t := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have h2 := (hasGradientAt_iff_hasFDerivAt.mp (hg (x + t • d))).comp_hasDerivAt t h1
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h2

/-- A convex differentiable function satisfies the first-order convexity inequality. -/
lemma convex_ineq (hc : ConvexOn ℝ Set.univ Φ) (hg : ∀ x, HasGradientAt Φ (g x) x) (x y : E) :
    Φ x + ⟪g x, y - x⟫ ≤ Φ y := by
  set d := y - x
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => Φ (x + t • d)) := by
    have h := hc.comp_affineMap (AffineMap.lineMap x y)
    have e : (Φ ∘ AffineMap.lineMap x y) = fun t : ℝ => Φ (x + t • d) := by
      funext t
      simp only [Function.comp_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, d]
      rw [add_comm]
    rw [e, Set.preimage_univ] at h
    exact h
  have hd := hasDerivAt_line hg x d 0
  have := hconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one (by simpa using hd)
  rw [slope_def_field] at this
  simp only [zero_smul, add_zero, one_smul, sub_zero, div_one] at this
  have hy : x + d = y := by simp [d]
  rw [hy] at this
  linarith

/-- The descent lemma for a gradient that is `L`-Lipschitz. -/
lemma descent_ineq (hg : ∀ x, HasGradientAt Φ (g x) x) (hL : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (x y : E) :
    Φ y ≤ Φ x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  set d := y - x
  let h : ℝ → ℝ := fun t => Φ (x + t • d) - t * ⟪g x, d⟫ - L / 2 * t ^ 2 * ‖d‖ ^ 2
  have hder : ∀ t, HasDerivAt h (⟪g (x + t • d), d⟫ - ⟪g x, d⟫ - L * t * ‖d‖ ^ 2) t := by
    intro t
    have h1 := hasDerivAt_line hg x d t
    have h2 : HasDerivAt (fun t : ℝ => t * ⟪g x, d⟫) ⟪g x, d⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪g x, d⟫
    have h3 : HasDerivAt (fun t : ℝ => L / 2 * t ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖d‖ ^ 2)
      convert this using 1; push_cast; ring
    exact (h1.sub h2).sub h3
  have hmono : AntitoneOn h (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun t _ => (hder t).continuousAt.continuousWithinAt
    · exact fun t _ => (hder t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hder t).deriv]
      have hlip := hL (x + t • d) x
      have e : x + t • d - x = t • d := by abel
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hlip
      have hcs := real_inner_le_norm (g (x + t • d) - g x) d
      rw [inner_sub_left] at hcs
      nlinarith [norm_nonneg d]
  have := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [h, zero_smul, add_zero, zero_mul, sub_zero, one_smul, one_mul, one_pow, mul_one] at this
  have hy : x + d = y := by simp [d]
  rw [hy] at this
  norm_num at this
  linarith

/-- A convex function with an `L`-Lipschitz gradient map is first-order. -/
lemma FirstOrder.of_convexOn (hc : ConvexOn ℝ Set.univ Φ) (hg : ∀ x, HasGradientAt Φ (g x) x)
    (hL : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) : FirstOrder Φ g L :=
  ⟨convex_ineq hc hg, descent_ineq hg hL⟩

end OfConvex

end BcoDim.Oct30.Count
