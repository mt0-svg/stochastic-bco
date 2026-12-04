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
# The count theorem on a path: the run, its spans, and the error terms of one step

The run of the algorithm, the spans, and the three error terms of a step. Everything here is deterministic.

* `Run`: the sequences of a run: `x`, `z` (from `x 0 = z 0 = x₀`), the centres `y`, the stage's estimates `ĝ` (`gh`),
  the last points `ξ` of the peels (`r = -ξ`), the spans `S`; `g = ĝ + ξ` (`= ĝ - r`), `v = Π_{S^⊥} ĝ + ξ` (the part
  of `g` off the span). The equations of the algorithm.
* The span facts: `x_k, z_k ∈ S_{k+1}`, and `y_{k+1} ∈ S_{k+1}`; the dimension bound `dim S_{k+1} ≤ dim S_1 + k`.
* `y_{k+1} - x_k = β_{k+1} (x_k - x_{k-1})` (`x_{-1} = x_0`, written `x (k - 1)`).
* `inner_err_g_le`, `inner_err_span_eq`, `inner_err_comp_le`: the three error terms, for a step whose peel point
  satisfies the sign lemma.
* `inner_step_sub_self_eq`, `inner_step_sub_of_mem_eq`, `inner_step_sub_comp_eq`: the same three terms as identities
  for the step `g = Π_S ĝ - T` with any kept part `T ∈ S^⊥`, no sign assumed; `norm_le_norm_step`: `‖T‖ ≤ ‖g‖`.

Indexing: stage `k + 1` (`k ≥ 0`) goes from `(x_k, z_k)` to `(x_{k+1}, z_{k+1})` through `y_{k+1}`, `ĝ_{k+1}`,
`ξ_{k+1}` and the span `S_{k+1}`. Truncated subtraction `k - 1` is used on purpose for `x_{k-1}`: at `k = 0` it reads
`x_0`, the convention `x_{-1} = x_0` of the energy `E_0 = Φ(x_0) - f⋆`.
-/

namespace BcoDim.Count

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

section Exact

/-! ### The step of the leaderless peel: exact identities

The step is `g = Π_S ĝ - T` with the kept part `T ∈ S^⊥` (the solve's output), the error `δ = g - ∇Φ(y)`,
`e = ĝ - ∇Φ(y)`, `θ* = -Π_{S^⊥} ∇Φ(y)` and the discarded part `d = θ' - T`, `θ' = -Π_{S^⊥} ĝ`, so `g = ĝ + d`.
No sign of the kept part is assumed. -/

variable (S : Submodule ℝ E) {gh gy T : E}

lemma starProjection_step (hT : T ∈ Sᗮ) (x : E) :
    S.starProjection (S.starProjection gh - T - x) = S.starProjection (gh - x) := by
  have h0 : S.starProjection T = 0 := (starProjection_apply_eq_zero_iff (K := S)).2 hT
  have h1 : S.starProjection (S.starProjection gh) = S.starProjection gh :=
    (starProjection_eq_self_iff (K := S)).2 (starProjection_apply_mem _ _)
  rw [map_sub, map_sub, h1, h0, sub_zero, map_sub]

lemma orthProjection_step (hT : T ∈ Sᗮ) (x : E) :
    Sᗮ.starProjection (S.starProjection gh - T - x) = -T - Sᗮ.starProjection x := by
  have h0 : Sᗮ.starProjection (S.starProjection gh) = 0 :=
    starProjection_orthogonal_apply_eq_zero (starProjection_apply_mem _ _)
  have h1 : Sᗮ.starProjection T = T := (starProjection_eq_self_iff (K := Sᗮ)).2 hT
  rw [map_sub, map_sub, h0, h1, zero_sub]

/-- The first identity: `⟪δ, g⟫ = ⟪Π_S e, Π_S ĝ⟫ - ⟪θ* - T, T⟫`. -/
lemma inner_step_sub_self_eq (hT : T ∈ Sᗮ) :
    ⟪S.starProjection gh - T - gy, S.starProjection gh - T⟫ =
      ⟪S.starProjection (gh - gy), S.starProjection gh⟫ - ⟪-Sᗮ.starProjection gy - T, T⟫ := by
  rw [inner_split S]
  have e1 := starProjection_step (gh := gh) S hT gy
  have e2 : S.starProjection (S.starProjection gh - T) = S.starProjection gh := by
    simpa using starProjection_step (gh := gh) S hT 0
  have e3 := orthProjection_step (gh := gh) S hT gy
  have e4 : Sᗮ.starProjection (S.starProjection gh - T) = -T := by
    simpa using orthProjection_step (gh := gh) S hT 0
  rw [e1, e2, e3, e4]
  have : -T - Sᗮ.starProjection gy = -Sᗮ.starProjection gy - T := by abel
  rw [this, inner_neg_right]
  ring

/-- The second identity: for `Δ ∈ S`, `⟪δ, Δ⟫ = ⟪Π_S e, Δ⟫`. -/
lemma inner_step_sub_of_mem_eq (hT : T ∈ Sᗮ) {Δ : E} (hΔ : Δ ∈ S) :
    ⟪S.starProjection gh - T - gy, Δ⟫ = ⟪S.starProjection (gh - gy), Δ⟫ := by
  rw [inner_proj_of_mem S _ hΔ, starProjection_step (gh := gh) S hT gy]

/-- The third identity: for `z ∈ S`, `⟪δ, u - z⟫ = ⟪d, u⟫ + ⟪e, u⟫ - ⟪Π_S e, z⟫` with `d = -Π_{S^⊥} ĝ - T`. -/
lemma inner_step_sub_comp_eq (hT : T ∈ Sᗮ) {z : E} (hz : z ∈ S) (u : E) :
    ⟪S.starProjection gh - T - gy, u - z⟫ =
      ⟪-Sᗮ.starProjection gh - T, u⟫ + ⟪gh - gy, u⟫ - ⟪S.starProjection (gh - gy), z⟫ := by
  rw [inner_sub_right, inner_step_sub_of_mem_eq S hT hz]
  have h := starProjection_add_starProjection_orthogonal (K := S) gh
  have h' : (-Sᗮ.starProjection gh - T) + (gh - gy) - (S.starProjection gh - T - gy) =
      gh - (S.starProjection gh + Sᗮ.starProjection gh) := by abel
  rw [h, sub_self, sub_eq_zero] at h'
  rw [← h', inner_add_left]

/-- The kept part is the part of the step off the span: `‖T‖ ≤ ‖g‖`. -/
lemma norm_le_norm_step (hT : T ∈ Sᗮ) : ‖T‖ ≤ ‖S.starProjection gh - T‖ := by
  have h := Sᗮ.norm_starProjection_apply_le (S.starProjection gh - T)
  have e : Sᗮ.starProjection (S.starProjection gh - T) = -T := by
    have := orthProjection_step (gh := gh) S hT 0
    rwa [sub_zero, map_zero, sub_zero] at this
  rwa [e, norm_neg] at h

end Exact

end BcoDim.Count
