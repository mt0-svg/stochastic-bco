/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Gauss.Compare

@[expose] public section

/-!
# The unit ball of a subspace: its support function and its Gaussian width

For a subspace `S`, the support function of `S ∩ B₂` is `‖Π_S ·‖` (`supportFn_subspace_ball`); the image of
`N(0, I_E)` under the orthogonal projection onto `S` is `N(0, I_S)` (`map_orthogonalProjectionOnto_std`, by
characteristic functions); so the Gaussian width of `S ∩ B₂` is at most `√(dim S)`
(`integral_supportFn_subspace_ball_le`). Lemma D.5 of the paper reads the span part of a stage's error through
this set (the span of dimension at most `K + 1`), and the Euclidean part through
`S = ⊤`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem norm_le_one_of_mem_subspace_ball (S : Submodule ℝ E) :
    ∀ p ∈ (S : Set E) ∩ Metric.closedBall 0 1, ‖p‖ ≤ 1 := fun p hp => by
  simpa using hp.2

theorem inner_starProjection_self (S : Submodule ℝ E) (ξ : E) :
    ⟪S.starProjection ξ, ξ⟫ = ‖S.starProjection ξ‖ ^ 2 := by
  conv_lhs => rw [← S.starProjection_eq_self_iff.2 (S.starProjection_apply_mem ξ)]
  rw [S.inner_starProjection_left_eq_right, real_inner_self_eq_norm_sq]

/-- The support function of `S ∩ B₂` is `‖Π_S ·‖`. -/
theorem supportFn_subspace_ball (S : Submodule ℝ E) (ξ : E) :
    supportFn ((S : Set E) ∩ Metric.closedBall 0 1) ξ = ‖S.starProjection ξ‖ := by
  have hM := norm_le_one_of_mem_subspace_ball S
  have h0m : (0 : E) ∈ (S : Set E) ∩ Metric.closedBall 0 1 := ⟨S.zero_mem, by simp⟩
  apply le_antisymm
  · have : Nonempty ↥((S : Set E) ∩ Metric.closedBall 0 1) := ⟨⟨0, h0m⟩⟩
    refine ciSup_le fun x => ?_
    have e : ⟪(x : E), ξ⟫ = ⟪(x : E), S.starProjection ξ⟫ := by
      rw [← S.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.2 x.2.1]
    rw [e]
    calc ⟪(x : E), S.starProjection ξ⟫ ≤ ‖(x : E)‖ * ‖S.starProjection ξ‖ := real_inner_le_norm _ _
      _ ≤ 1 * ‖S.starProjection ξ‖ := by gcongr; exact hM _ x.2
      _ = ‖S.starProjection ξ‖ := one_mul _
  · by_cases h0 : S.starProjection ξ = 0
    · rw [h0, norm_zero]
      simpa using le_supportFn hM h0m ξ
    · have hn : 0 < ‖S.starProjection ξ‖ := norm_pos_iff.2 h0
      have hpS : ‖S.starProjection ξ‖⁻¹ • S.starProjection ξ ∈ (S : Set E) ∩ Metric.closedBall 0 1 := by
        refine ⟨S.smul_mem _ (S.starProjection_apply_mem ξ), ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have e : ⟪‖S.starProjection ξ‖⁻¹ • S.starProjection ξ, ξ⟫ = ‖S.starProjection ξ‖ := by
        rw [real_inner_smul_left, inner_starProjection_self, sq, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
      rw [← e]
      exact le_supportFn hM hpS ξ

variable [MeasurableSpace E] [BorelSpace E]

/-- The image of `N(0, I_E)` under the orthogonal projection onto `S` is `N(0, I_S)`. -/
theorem map_orthogonalProjectionOnto_std (S : Submodule ℝ E) :
    (stdGaussian E).map S.orthogonalProjectionOnto = stdGaussian S := by
  have hM : Measurable S.orthogonalProjectionOnto := S.orthogonalProjectionOnto.continuous.measurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_std hM (M' := fun t : S => (t : E))
      (fun x t => Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := S) t x),
    charFun_stdGaussian, charFun_stdGaussian]
  rfl

/-- `E ‖Π_S G‖ ≤ √(dim S)`. -/
theorem integral_norm_starProjection_le (S : Submodule ℝ E) :
    ∫ x, ‖S.starProjection x‖ ∂stdGaussian E ≤ √(Module.finrank ℝ S) := by
  have hM : Measurable S.orthogonalProjectionOnto := S.orthogonalProjectionOnto.continuous.measurable
  have e : ∫ x, ‖S.starProjection x‖ ∂stdGaussian E = ∫ x, ‖x‖ ∂stdGaussian S := by
    rw [← map_orthogonalProjectionOnto_std, integral_map hM.aemeasurable continuous_norm.aestronglyMeasurable]
    rfl
  rw [e]
  exact integral_norm_le_sqrt

/-- The Gaussian width of `S ∩ B₂` is at most `√(dim S)`. -/
theorem integral_supportFn_subspace_ball_le (S : Submodule ℝ E) :
    ∫ x, supportFn ((S : Set E) ∩ Metric.closedBall 0 1) x ∂stdGaussian E ≤ √(Module.finrank ℝ S) := by
  simp_rw [supportFn_subspace_ball]
  exact integral_norm_starProjection_le S

end BcoDim.Stage
