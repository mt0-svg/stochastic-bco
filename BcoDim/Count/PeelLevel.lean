/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.RunParts

/-!
# The peeled level: convexity, gradient and lower bound

For `lam ≠ 0` and `0 ≤ κf`, the peeled level `peelLevel M o lam κf z = κf / lam ^ 2 * (M (o + lam • z) - M o)` of a
convex `M` with gradient `gradM` everywhere and `fs ≤ M` everywhere satisfies the three facts of `PeelLevelSpec`:

* it is convex: the change of variable `z ↦ o + lam • z` maps convex combinations to convex combinations, and the
  factor `κf / lam ^ 2` is nonnegative;
* its gradient is `(κf / lam) • gradM (o + lam • z)`: the chain rule through `HasFDerivAt` gives the derivative
  `κf / lam ^ 2 * lam` times `gradM`, which is `κf / lam`;
* it is at least `κf / lam ^ 2 * (fs - M o)`, from `fs ≤ M`.

This file proves `peelLevel_spec : PeelLevelSpec` (Spec/RunParts.lean).
-/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Count

/-- The peeled level of a convex function is convex when `κf ≥ 0`. -/
private theorem peelLevel_convexOn_of_convexOn {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : E → ℝ) (o : E) (lam κf : ℝ) (hκ : 0 ≤ κf) (hc : ConvexOn ℝ Set.univ M) :
    ConvexOn ℝ Set.univ (peelLevel M o lam κf) := by
  refine ⟨convex_univ, ?_⟩
  intro z1 _ z2 _ a b ha hb hab
  have hM := hc.2 (Set.mem_univ (o + lam • z1)) (Set.mem_univ (o + lam • z2)) ha hb hab
  have e : o + lam • (a • z1 + b • z2) = a • (o + lam • z1) + b • (o + lam • z2) := by
    obtain rfl : b = 1 - a := by linarith
    module
  have hk : 0 ≤ κf / lam ^ 2 := div_nonneg hκ (sq_nonneg _)
  have hle : κf / lam ^ 2 * (M (o + lam • (a • z1 + b • z2)) - M o) ≤
      κf / lam ^ 2 * (a * M (o + lam • z1) + b * M (o + lam • z2) - M o) := by
    apply mul_le_mul_of_nonneg_left _ hk
    rw [e]
    simp only [smul_eq_mul] at hM
    linarith
  have hsplit : κf / lam ^ 2 * (a * M (o + lam • z1) + b * M (o + lam • z2) - M o) =
      a * (κf / lam ^ 2 * (M (o + lam • z1) - M o)) + b * (κf / lam ^ 2 * (M (o + lam • z2) - M o)) := by
    linear_combination (κf / lam ^ 2 * M o) * hab
  simp only [peelLevel, smul_eq_mul]
  linarith

/-- The peeled level has gradient `(κf / lam) • gradM (o + lam • z)` at `z` when `lam ≠ 0`. -/
private theorem peelLevel_hasGradientAt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : E → ℝ) (gradM : E → E) (o : E) (lam κf : ℝ) (hlam : lam ≠ 0)
    (hg : ∀ v, HasGradientAt M (gradM v) v) (z : E) :
    HasGradientAt (peelLevel M o lam κf) ((κf / lam) • gradM (o + lam • z)) z := by
  have hφ : HasFDerivAt (fun w : E => o + lam • w) (lam • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_id z).const_smul lam).const_add o
  have hM := (hasGradientAt_iff_hasFDerivAt.mp (hg (o + lam • z))).comp z hφ
  have h1 := (hM.sub_const (M o)).const_mul (κf / lam ^ 2)
  have e : InnerProductSpace.toDual ℝ E ((κf / lam) • gradM (o + lam • z)) =
      (κf / lam ^ 2) • ((InnerProductSpace.toDual ℝ E (gradM (o + lam • z))).comp
        (lam • ContinuousLinearMap.id ℝ E)) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
    field_simp
  have key : HasFDerivAt (peelLevel M o lam κf)
      (InnerProductSpace.toDual ℝ E ((κf / lam) • gradM (o + lam • z))) z := by
    rw [e]
    exact h1
  exact hasGradientAt_iff_hasFDerivAt.mpr key

/-- The peeled level is at least `κf / lam ^ 2 * (fs - M o)` when `fs ≤ M` and `κf ≥ 0`. -/
private theorem peelLevel_lower {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : E → ℝ) (o : E) (lam κf fs : ℝ) (hκ : 0 ≤ κf) (hfs : ∀ v, fs ≤ M v) (z : E) :
    κf / lam ^ 2 * (fs - M o) ≤ peelLevel M o lam κf z := by
  have hk : 0 ≤ κf / lam ^ 2 := div_nonneg hκ (sq_nonneg _)
  unfold peelLevel
  exact mul_le_mul_of_nonneg_left (by linarith [hfs (o + lam • z)]) hk

/-- The peeled level `peelLevel M o lam κf` is convex, has gradient `(κf / lam) • gradM (o + lam • z)` at `z` and is
at least `κf / lam ^ 2 * (fs - M o)`, for `lam ≠ 0`, `0 ≤ κf`, convex `M` with gradient `gradM` and `fs ≤ M`. -/
theorem peelLevel_spec : PeelLevelSpec := by
  intro E _ _ _ M gradM o lam κf fs hlam hκ hc hg hfs
  exact ⟨peelLevel_convexOn_of_convexOn M o lam κf hκ hc,
    fun z => peelLevel_hasGradientAt M gradM o lam κf hlam hg z,
    fun z => peelLevel_lower M o lam κf fs hκ hfs z⟩

end BcoDim.Count
