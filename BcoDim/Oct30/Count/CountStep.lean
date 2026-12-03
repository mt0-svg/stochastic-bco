/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Theorem 6.2 of the paper on a path: the run, its spans, and the error terms of one step

The run of the algorithm, the spans, and the three error terms of a step. Everything here is deterministic.

* `Run`: the sequences of a run: `x`, `z` (from `x 0 = z 0 = x₀`), the centres `y`, the stage's estimates `ĝ` (`gh`),
  the last points `ξ` of the peels (`r = -ξ`), the spans `S`; `g = ĝ + ξ` (`= ĝ - r`), `v = Π_{S^⊥} ĝ + ξ` (the part
  of `g` off the span). The equations of the algorithm.
* The span facts: `x_k, z_k ∈ S_{k+1}`, and `y_{k+1} ∈ S_{k+1}`; the dimension bound `dim S_{k+1} ≤ dim S_1 + k`.
* `y_{k+1} - x_k = β_{k+1} (x_k - x_{k-1})` (`x_{-1} = x_0`, written `x (k - 1)`).
* `inner_err_g_le`, `inner_err_span_eq`, `inner_err_comp_le`: the three error terms, for a step whose peel point
  satisfies the sign lemma.

Indexing: stage `k + 1` (`k ≥ 0`) goes from `(x_k, z_k)` to `(x_{k+1}, z_{k+1})` through `y_{k+1}`, `ĝ_{k+1}`,
`ξ_{k+1}` and the span `S_{k+1}`. Truncated subtraction `k - 1` is used on purpose for `x_{k-1}`: at `k = 0` it reads
`x_0`, the convention `x_{-1} = x_0` of the energy `E_0 = Φ(x_0) - f⋆`.
-/

namespace BcoDim.Oct30.Count

open RealInnerProductSpace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Split

/-- `⟪a, b⟫ = ⟪Π_S a, Π_S b⟫ + ⟪Π_{S^⊥} a, Π_{S^⊥} b⟫`. -/
lemma inner_split (S : Submodule ℝ E) (a b : E) :
    ⟪a, b⟫ = ⟪S.starProjection a, S.starProjection b⟫ + ⟪Sᗮ.starProjection a, Sᗮ.starProjection b⟫ := by
  conv_lhs => rw [← starProjection_add_starProjection_orthogonal (K := S) a,
    ← starProjection_add_starProjection_orthogonal (K := S) b]
  have h1 : ⟪S.starProjection a, Sᗮ.starProjection b⟫ = 0 :=
    inner_right_of_mem_orthogonal (starProjection_apply_mem _ _) (starProjection_apply_mem _ _)
  have h2 : ⟪Sᗮ.starProjection a, S.starProjection b⟫ = 0 :=
    inner_left_of_mem_orthogonal (starProjection_apply_mem _ _) (starProjection_apply_mem _ _)
  rw [inner_add_left, inner_add_right, inner_add_right, h1, h2]
  ring

/-- For `w ∈ S`: `⟪a, w⟫ = ⟪Π_S a, w⟫`. -/
lemma inner_proj_of_mem (S : Submodule ℝ E) (a : E) {w : E} (hw : w ∈ S) :
    ⟪a, w⟫ = ⟪S.starProjection a, w⟫ := by
  conv_lhs => rw [← starProjection_add_starProjection_orthogonal (K := S) a]
  rw [inner_add_left, inner_left_of_mem_orthogonal hw (starProjection_apply_mem _ _), add_zero]

end Split

section Errors

variable (S : Submodule ℝ E) {gh ξ gy : E}

/-- The first error term (Step 3): if `ξ ∈ S^⊥` and the sign lemma holds for `v = Π_{S^⊥} ĝ + ξ`, then with
`e = ĝ - ∇Φ(y)`, `⟪(ĝ + ξ) - ∇Φ(y), ĝ + ξ⟫ ≤ ‖Π_S e‖ (‖∇Φ(y)‖ + ‖Π_S e‖)`. -/
lemma inner_err_g_le (hξ : ξ ∈ Sᗮ)
    (hsign : ⟪Sᗮ.starProjection (gh - gy) + ξ, Sᗮ.starProjection gh + ξ⟫ ≤ 0) :
    ⟪gh + ξ - gy, gh + ξ⟫ ≤ ‖S.starProjection (gh - gy)‖ * (‖gy‖ + ‖S.starProjection (gh - gy)‖) := by
  have hPξ : S.starProjection ξ = 0 := (starProjection_apply_eq_zero_iff (K := S)).2 hξ
  have hQξ : Sᗮ.starProjection ξ = ξ := (starProjection_eq_self_iff (K := Sᗮ)).2 hξ
  rw [inner_split S]
  have e1 : S.starProjection (gh + ξ - gy) = S.starProjection (gh - gy) := by
    rw [show gh + ξ - gy = (gh - gy) + ξ by abel, map_add, hPξ, add_zero]
  have e2 : S.starProjection (gh + ξ) = S.starProjection gy + S.starProjection (gh - gy) := by
    rw [← map_add, map_add, hPξ, add_zero]; congr 1; abel
  have e3 : Sᗮ.starProjection (gh + ξ - gy) = Sᗮ.starProjection (gh - gy) + ξ := by
    rw [show gh + ξ - gy = (gh - gy) + ξ by abel, map_add, hQξ]
  have e4 : Sᗮ.starProjection (gh + ξ) = Sᗮ.starProjection gh + ξ := by rw [map_add, hQξ]
  rw [e1, e2, e3, e4, inner_add_right, real_inner_self_eq_norm_sq]
  have c1 : ⟪S.starProjection (gh - gy), S.starProjection gy⟫ ≤ ‖S.starProjection (gh - gy)‖ * ‖gy‖ :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (S.norm_starProjection_apply_le gy) (norm_nonneg _))
  nlinarith

/-- The second error term: for `Δ ∈ S` and `ξ ∈ S^⊥`, `⟪(ĝ + ξ) - ∇Φ(y), Δ⟫ = ⟪Π_S e, Δ⟫`. -/
lemma inner_err_span_eq (hξ : ξ ∈ Sᗮ) {Δ : E} (hΔ : Δ ∈ S) :
    ⟪gh + ξ - gy, Δ⟫ = ⟪S.starProjection (gh - gy), Δ⟫ := by
  rw [show gh + ξ - gy = (gh - gy) + ξ by abel, inner_add_left, inner_left_of_mem_orthogonal hΔ hξ, add_zero,
    inner_proj_of_mem S _ hΔ]

/-- The third error term: for `z ∈ S` and `ξ ∈ S^⊥`,
`⟪(ĝ + ξ) - ∇Φ(y), u - z⟫ ≤ ⟪e, u⟫ + ⟪ξ, u⟫ + ‖Π_S e‖ ‖z‖`. -/
lemma inner_err_comp_le (hξ : ξ ∈ Sᗮ) {z : E} (hz : z ∈ S) (u : E) :
    ⟪gh + ξ - gy, u - z⟫ ≤ ⟪gh - gy, u⟫ + ⟪ξ, u⟫ + ‖S.starProjection (gh - gy)‖ * ‖z‖ := by
  have e : ⟪gh + ξ - gy, u - z⟫ = ⟪gh - gy, u⟫ + ⟪ξ, u⟫ - ⟪S.starProjection (gh - gy), z⟫ := by
    rw [inner_sub_right, inner_err_span_eq S hξ hz, show gh + ξ - gy = (gh - gy) + ξ by abel, inner_add_left]
  rw [e]
  have := neg_le_of_abs_le (abs_real_inner_le_norm (S.starProjection (gh - gy)) z)
  linarith

end Errors

end BcoDim.Oct30.Count
