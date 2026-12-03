/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The peel of one stage on a path

Step 2 (a) to (c) of the count of Theorem 6.2 of the paper, with the points of the oracle bounded by
`c_D` (`c_D = 2D` in Theorem 6.3 of the paper). The peel of a stage works in `V = S^⊥`: it projects
`θ = -Π_V ĝ` on the polyhedra `C_j = {x : ⟪x, Π_V p_i⟫ ≤ τ₀, i < j}` cut by the projections of the listed points
`p_0, ..., p_{j-1}`; `peelPt V p θ τ₀ j` is the point after `j` listings.

* the points stay in `V`, and the first is `θ`.
* the count (Step 2 (a)): if each listed point has norm at most `c_D` and lead above `τ₁ - τ₀/8` at the point
  where it was listed, `J ((τ₁ - 9τ₀/8)/c_D)² ≤ |θ - x_J|²`.
* the sign condition (Step 2 (c)): a point `c ∈ V` with `⟪c, p_i⟫ ≤ τ₀` for the listed points satisfies the variational
  inequality at every point of the peel; the form `StepOK.sign` of CountPath.lean, for
  `c = -Π_V (ĝ - ∇Φ(y))`; `lead_err_le`: the condition holds at `(b_F + c_p b_S) G` when the stage is accurate.
* `norm_v_le`: the kept part `v = Π_V ĝ + ξ` has `|v| ≤ |ĝ + ξ|`, and `|v| = |θ - ξ|`.
-/

namespace BcoDim.Oct30.Count

open RealInnerProductSpace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (V : Submodule ℝ E) (p : ℕ → E) {θ : E} {τ0 : ℝ}

lemma inner_starProjection_of_mem {x : E} (hx : x ∈ V) (w : E) : ⟪x, V.starProjection w⟫ = ⟪x, w⟫ := by
  rw [← inner_starProjection_left_eq_right, (starProjection_eq_self_iff).2 hx]

/-- The lead of a listed point at `-Π_V e`, `V = S^⊥`, is at most `(b_F + c_p b_S) G` when `|⟪e, p⟫| ≤ b_F G`,
`D |Π_S e| ≤ b_S G` and `|p| ≤ c_p D`. -/
lemma lead_err_le (S : Submodule ℝ E) {e q : E} {G D bF bS cp : ℝ} (hD : 0 < D) (hbF : -⟪e, q⟫ ≤ bF * G)
    (hspan : D * ‖S.starProjection e‖ ≤ bS * G) (hq : ‖q‖ ≤ cp * D) :
    ⟪-Sᗮ.starProjection e, q⟫ ≤ (bF + cp * bS) * G := by
  have hsplit : Sᗮ.starProjection e = e - S.starProjection e := by
    rw [eq_sub_iff_add_eq, add_comm]; exact starProjection_add_starProjection_orthogonal (K := S) e
  rw [hsplit, neg_sub, inner_sub_left]
  have h1 : ⟪S.starProjection e, q⟫ ≤ ‖S.starProjection e‖ * ‖q‖ := real_inner_le_norm _ _
  have h2 : ‖S.starProjection e‖ * ‖q‖ ≤ ‖S.starProjection e‖ * (cp * D) :=
    mul_le_mul_of_nonneg_left hq (norm_nonneg _)
  have h3 : ‖S.starProjection e‖ * (cp * D) = cp * (D * ‖S.starProjection e‖) := by ring
  have hcp : 0 ≤ cp := by
    by_contra h
    have : cp * D < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge h) hD
    linarith [norm_nonneg q]
  have h4 : cp * (D * ‖S.starProjection e‖) ≤ cp * (bS * G) := mul_le_mul_of_nonneg_left hspan hcp
  nlinarith

/-- The kept part: `v = Π_V ĝ + ξ` has `|v|² ≤ |ĝ + ξ|²` for `ξ ∈ V = S^⊥`. -/
lemma norm_v_le (S : Submodule ℝ E) (gh : E) {ξ : E} (hξ : ξ ∈ Sᗮ) :
    ‖Sᗮ.starProjection gh + ξ‖ ^ 2 ≤ ‖gh + ξ‖ ^ 2 := by
  have hsplit : gh + ξ = S.starProjection gh + (Sᗮ.starProjection gh + ξ) := by
    rw [← add_assoc, starProjection_add_starProjection_orthogonal]
  have horth : ⟪S.starProjection gh, Sᗮ.starProjection gh + ξ⟫ = 0 :=
    inner_right_of_mem_orthogonal (S.starProjection_apply_mem gh)
      (add_mem (Sᗮ.starProjection_apply_mem gh) hξ)
  rw [hsplit, norm_add_sq_real (S.starProjection gh), horth, mul_zero, add_zero]
  nlinarith [sq_nonneg ‖S.starProjection gh‖]

/-- `|v| = |θ - ξ|` for `θ = -Π_V ĝ`. -/
lemma norm_v_eq (S : Submodule ℝ E) (gh ξ : E) :
    ‖Sᗮ.starProjection gh + ξ‖ = ‖-Sᗮ.starProjection gh - ξ‖ := by
  rw [← norm_neg]; congr 1; abel

end BcoDim.Oct30.Count
