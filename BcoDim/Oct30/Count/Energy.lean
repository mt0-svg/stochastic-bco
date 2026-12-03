/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.Smooth

@[expose] public section

/-!
# Step 1 of Theorem 6.2 of the paper: the identities of the accelerated method with an inexact gradient

The identities (1) to (5), each stated on variables (one step of the method). The
smooth convex `Φ` has gradient map `∇` with `FirstOrder Φ ∇ (1/γ)`, `γ = 2 γa`; a step uses a direction `g` in place
of `∇ y`, with error `δ = g - ∇ y`; the new point is `y - γa • g`.

* (1) `momentum`: the mirror point minus the new point is `((a - γa)/γa)` times the last step.
* (2) `descent_step`: `Φ (y - γa g) - Φ y ≤ -(3γa/4)‖g‖² + γa ⟪δ, g⟫`.
* (3) `energy_step`: the energy `Φ x - f⋆ + ‖x - x₋‖²/(2γa)` decreases up to the error terms.
* (4) `value_mirror_le`: `Φ y - f⋆ ≤ 2 (Φ x₋ - f⋆) + ‖y - x₋‖²/γ`.
* (5) `potential_step`: the potential `A (Φ x - Φ u) + ‖z - u‖²/2` increases at most by the error terms.
-/

namespace BcoDim.Oct30.Count

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Momentum

/-- Item (1), first half: with `A' = A + a`, `a² = γa A'` and `A' y = A x₋ + a z`, the new mirror point minus the new
point is `((a - γa)/γa)` times the last step: `γa (z' - x) = (a - γa) (x - x₋)`, `x = y - γa g`, `z' = z - a g`. -/
lemma momentum {γa A A' a : ℝ} (ha : a ≠ 0) (hA : A' = A + a) (hsq : a ^ 2 = γa * A')
    {xm z y g : E} (hy : A' • y = A • xm + a • z) :
    γa • (z - a • g - (y - γa • g)) = (a - γa) • (y - γa • g - xm) := by
  -- `a (z - y) = A (y - x₋)` and `γa A = a (a - γa)`
  have h1 : a • (z - y) = A • (y - xm) := by
    rw [hA] at hy
    linear_combination (norm := module) -hy
  have h2 : γa * A = a * (a - γa) := by rw [hA] at hsq; linear_combination -hsq
  have h3 : a • (γa • (z - y)) = a • ((a - γa) • (y - xm)) := by
    rw [smul_comm, h1, smul_smul, smul_smul, h2]
  have h4 : γa • (z - y) = (a - γa) • (y - xm) := smul_right_injective E ha h3
  linear_combination (norm := module) h4

end Momentum

section Steps

variable {Φ : E → ℝ} {grad : E → E} {γa : ℝ}

/-- Item (2): one step of length `γa` along `g` from `y`, for `Φ` that is `1/(2γa)`-smooth. -/
lemma descent_step (hΦ : FirstOrder Φ grad (1 / (2 * γa))) (hγ : 0 < γa) (y g : E) :
    Φ (y - γa • g) - Φ y ≤ -(3 * γa / 4) * ‖g‖ ^ 2 + γa * ⟪g - grad y, g⟫ := by
  have hd := hΦ.descent y (y - γa • g)
  have e : y - γa • g - y = -(γa • g) := by abel
  have h1 : ⟪grad y, y - γa • g - y⟫ = -γa * ⟪grad y, g⟫ := by
    rw [e, inner_neg_right, real_inner_smul_right]; ring
  have h2 : ‖y - γa • g - y‖ ^ 2 = γa ^ 2 * ‖g‖ ^ 2 := by
    rw [e, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h3 : ⟪g - grad y, g⟫ = ‖g‖ ^ 2 - ⟪grad y, g⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have h4 : 1 / (2 * γa) / 2 * (γa ^ 2 * ‖g‖ ^ 2) = γa / 4 * ‖g‖ ^ 2 := by
    field_simp
    ring
  rw [h1, h2, h4] at hd
  rw [h3]
  linarith

/-- Item (3), the energy inequality: with `Δ = x₋ - x₋₋`, `y - x₋ = β Δ` and `x = y - γa g`,
`E' - E ≤ -(γa/4)‖g‖² + γa⟪δ, g⟫ - β⟪δ, Δ⟫ - (1 - β²)/(2γa) ‖Δ‖²`, `δ = g - ∇ y`. -/
lemma energy_step (hΦ : FirstOrder Φ grad (1 / (2 * γa))) (hγ : 0 < γa) {xmm xm y g : E} {β : ℝ}
    (hy : y - xm = β • (xm - xmm)) :
    (Φ (y - γa • g) + ‖y - γa • g - xm‖ ^ 2 / (2 * γa)) - (Φ xm + ‖xm - xmm‖ ^ 2 / (2 * γa)) ≤
      -(γa / 4) * ‖g‖ ^ 2 + γa * ⟪g - grad y, g⟫ - β * ⟪g - grad y, xm - xmm⟫ -
        (1 - β ^ 2) / (2 * γa) * ‖xm - xmm‖ ^ 2 := by
  have h2 := descent_step hΦ hγ y g
  have hc := hΦ.convex y xm
  set Δ := xm - xmm
  set δ := g - grad y
  have hgy : grad y = g - δ := by simp [δ]
  have e1 : xm - y = -(β • Δ) := by rw [← hy]; abel
  have e2 : y - γa • g - xm = β • Δ - γa • g := by rw [← hy]; abel
  have hi : ⟪grad y, xm - y⟫ = -β * ⟪g, Δ⟫ + β * ⟪δ, Δ⟫ := by
    rw [e1, inner_neg_right, real_inner_smul_right, hgy, inner_sub_left]; ring
  have hn : ‖y - γa • g - xm‖ ^ 2 / (2 * γa) =
      β ^ 2 * (‖Δ‖ ^ 2 / (2 * γa)) - β * ⟪g, Δ⟫ + γa / 2 * ‖g‖ ^ 2 := by
    rw [e2, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_comm Δ g]
    field_simp
  have hb : (1 - β ^ 2) / (2 * γa) * ‖Δ‖ ^ 2 = ‖Δ‖ ^ 2 / (2 * γa) - β ^ 2 * (‖Δ‖ ^ 2 / (2 * γa)) := by
    ring
  rw [hi] at hc
  rw [hn, hb]
  linarith

/-- Item (4): `Φ y - f⋆ ≤ 2 (Φ x₋ - f⋆) + ‖y - x₋‖² / γ`, `γ = 2 γa`. -/
lemma value_mirror_le (hΦ : FirstOrder Φ grad (1 / (2 * γa))) (hγ : 0 < γa) {fs : ℝ} (hfs : ∀ z, fs ≤ Φ z)
    (xm y : E) : Φ y - fs ≤ 2 * (Φ xm - fs) + ‖y - xm‖ ^ 2 / (2 * γa) := by
  have hd := hΦ.descent xm y
  have hg := hΦ.sq_norm_le (by positivity) hfs xm
  have hcs := real_inner_le_norm (grad xm) (y - xm)
  -- Young: `‖∇‖ ‖d‖ ≤ γa ‖∇‖² + ‖d‖²/(4γa)`
  have hy : ‖grad xm‖ * ‖y - xm‖ ≤ γa * ‖grad xm‖ ^ 2 + ‖y - xm‖ ^ 2 / (4 * γa) := by
    rw [← sub_nonneg]
    have : γa * ‖grad xm‖ ^ 2 + ‖y - xm‖ ^ 2 / (4 * γa) - ‖grad xm‖ * ‖y - xm‖ =
        (2 * γa * ‖grad xm‖ - ‖y - xm‖) ^ 2 / (4 * γa) := by
      field_simp
      ring
    rw [this]
    positivity
  have e : ‖grad xm‖ ^ 2 / (2 * (1 / (2 * γa))) = γa * ‖grad xm‖ ^ 2 := by field_simp
  rw [e] at hg
  have e2 : 1 / (2 * γa) / 2 * ‖y - xm‖ ^ 2 = ‖y - xm‖ ^ 2 / (4 * γa) := by field_simp; ring
  rw [e2] at hd
  have e3 : ‖y - xm‖ ^ 2 / (2 * γa) = ‖y - xm‖ ^ 2 / (4 * γa) + ‖y - xm‖ ^ 2 / (4 * γa) := by
    field_simp
    ring
  rw [e3]
  linarith

/-- Item (5), the potential inequality: with `A' = A + a`, `a² = γa A'`, `A' y = A x₋ + a z`, the new points
`x = y - γa g`, `z' = z - a g` and `δ = g - ∇ y`:
`A'(Φ x - Φ u) + ‖z' - u‖²/2 - (A(Φ x₋ - Φ u) + ‖z - u‖²/2) ≤ A' γa ⟪δ, g⟫ + a ⟪δ, u - z⟫ - (A' γa/4)‖g‖²`. -/
lemma potential_step (hΦ : FirstOrder Φ grad (1 / (2 * γa))) (hγ : 0 < γa) {A A' a : ℝ} (hA0 : 0 ≤ A)
    (ha0 : 0 ≤ a) (hA : A' = A + a) (hsq : a ^ 2 = γa * A') {xm z y g u : E}
    (hy : A' • y = A • xm + a • z) :
    (A' * (Φ (y - γa • g) - Φ u) + ‖z - a • g - u‖ ^ 2 / 2) - (A * (Φ xm - Φ u) + ‖z - u‖ ^ 2 / 2) ≤
      A' * γa * ⟪g - grad y, g⟫ + a * ⟪g - grad y, u - z⟫ - A' * γa / 4 * ‖g‖ ^ 2 := by
  have h2 := descent_step hΦ hγ y g
  have hc1 := hΦ.convex y xm
  have hc2 := hΦ.convex y u
  -- `A (x₋ - y) + a (u - y) = a (u - z)`
  have hcomb : A • (xm - y) + a • (u - y) = a • (u - z) := by
    rw [hA] at hy
    linear_combination (norm := module) -hy
  have hlin : A * ⟪grad y, xm - y⟫ + a * ⟪grad y, u - y⟫ = a * ⟪grad y, u - z⟫ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb, real_inner_smul_right]
  have hn : ‖z - a • g - u‖ ^ 2 = ‖z - u‖ ^ 2 - 2 * a * ⟪z - u, g⟫ + a ^ 2 * ‖g‖ ^ 2 := by
    rw [show z - a • g - u = (z - u) - a • g by abel, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_smul_right]
    ring
  have hδ : ⟪g - grad y, g⟫ = ‖g‖ ^ 2 - ⟪grad y, g⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have hδu : ⟪g - grad y, u - z⟫ = ⟪g, u - z⟫ - ⟪grad y, u - z⟫ := inner_sub_left _ _ _
  have hgu : ⟪g, u - z⟫ = -⟪z - u, g⟫ := by rw [real_inner_comm, ← inner_neg_left, neg_sub]
  have hA'0 : 0 ≤ A' := by rw [hA]; positivity
  rw [hδ] at h2
  have k1 := mul_le_mul_of_nonneg_left hc1 hA0
  have k2 := mul_le_mul_of_nonneg_left hc2 ha0
  have k3 := mul_le_mul_of_nonneg_left h2 hA'0
  rw [hn, hδu, hgu, hδ, hsq]
  subst hA
  linarith

end Steps

end BcoDim.Oct30.Count
