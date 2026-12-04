/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.RunParts

/-!
# A subgradient at a point of gradient is the gradient

`GradUniqueSpec`: if `M` has gradient `g` at `v` and `q` satisfies the subgradient inequality
`M v + ⟪q, w - v⟫ ≤ M w` for all `w`, then `q = g`.

The proof restricts to the line `t ↦ v + t • d` with `d = q - g`. The function
`t ↦ M (v + t • d) - t * ⟪q, d⟫` is minimal at `0` by the subgradient inequality, and its derivative at `0`
is `⟪g, d⟫ - ⟪q, d⟫ = -‖d‖²`. Fermat's rule (`IsLocalMin.hasDerivAt_eq_zero`) gives `‖d‖² = 0`.
-/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Count

open Filter

/-- The derivative at `0` of `t ↦ M (v + t • d)` for a function with gradient `g` at `v`. -/
private lemma gradUnique_hasDerivAt_line {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : E → ℝ) (g v d : E) (hg : HasGradientAt M g v) :
    HasDerivAt (fun t : ℝ => M (v + t • d)) ⟪g, d⟫ 0 := by
  have h1 : HasDerivAt (fun t : ℝ => v + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add v
  have h0 : (fun t : ℝ => v + t • d) 0 = v := by simp
  have hF : HasFDerivAt M (InnerProductSpace.toDual ℝ E g) ((fun t : ℝ => v + t • d) 0) := by
    rw [h0]
    exact hasGradientAt_iff_hasFDerivAt.mp hg
  have h2 := hF.comp_hasDerivAt (0 : ℝ) h1
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h2

/-- A subgradient `q` at `v` of a function with gradient `g` at `v` is `g`. -/
theorem gradUnique_spec : GradUniqueSpec := by
  intro E _ _ _ M g q v hg hsub
  obtain ⟨d, hd⟩ : ∃ d : E, d = q - g := ⟨q - g, rfl⟩
  -- the line function `t ↦ M (v + t • d) - t * ⟪q, d⟫` has derivative `⟪g, d⟫ - ⟪q, d⟫` at `0`
  have hder : HasDerivAt (fun t : ℝ => M (v + t • d) - t * ⟪q, d⟫) (⟪g, d⟫ - ⟪q, d⟫) 0 :=
    (gradUnique_hasDerivAt_line M g v d hg).sub (hasDerivAt_mul_const ⟪q, d⟫)
  -- and it is minimal at `0` by the subgradient inequality at the points `v + t • d`
  have hmin : IsLocalMin (fun t : ℝ => M (v + t • d) - t * ⟪q, d⟫) 0 := by
    refine Filter.Eventually.of_forall (fun t : ℝ => ?_)
    have h := hsub (v + t • d)
    have e : v + t • d - v = t • d := by abel
    rw [e, real_inner_smul_right] at h
    simp only [zero_smul, add_zero, zero_mul, sub_zero]
    linarith
  have hzero : ⟪g, d⟫ - ⟪q, d⟫ = 0 := hmin.hasDerivAt_eq_zero hder
  have h3 : ⟪g - q, d⟫ = 0 := by
    rw [inner_sub_left]
    exact hzero
  have h4 : ⟪d, d⟫ = 0 := by
    have e : g - q = -d := by rw [hd]; abel
    rw [e, inner_neg_left, neg_eq_zero] at h3
    exact h3
  have h5 : d = 0 := inner_self_eq_zero.mp h4
  rw [hd] at h5
  exact (sub_eq_zero.mp h5)

end BcoDim.Count
