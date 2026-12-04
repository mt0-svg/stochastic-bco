/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Gauss.Transfer
public import BcoDim.Lib.Probability.Gaussian.GaussianWidth
public import Mathlib.Tactic.Linter.HaveILetI

@[expose] public section

/-!
# The support function of a nonempty bounded set is integrable under the standard Gaussian law

`supportFnIntegrable : SupportFnIntegrable` (BcoDim/Lib/Probability/Gaussian/GaussianWidth.lean). For `K` nonempty with
`‖x‖ ≤ M` on `K`, `supportFn K` is `M`-Lipschitz and vanishes at `0` (`supportFn_lip`, `supportFn_zero`), so it is
continuous and at most `M ‖ξ‖` in absolute value, which is integrable under `stdGaussian E` (Gauss/Transfer.lean).
Proved here on any finite-dimensional `E`; the statement of Maiti2026Power (`integrable_supportFn`) is the case
`E = EuclideanSpace ℝ (Fin d)`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem supportFn_bddAbove {K : Set E} {M : ℝ} (hM : ∀ x ∈ K, ‖x‖ ≤ M) (ξ : E) :
    BddAbove (Set.range fun x : K => ⟪(x : E), ξ⟫) := by
  refine ⟨M * ‖ξ‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM x x.2) (norm_nonneg _))

theorem le_supportFn {K : Set E} {M : ℝ} (hM : ∀ x ∈ K, ‖x‖ ≤ M) {x : E} (hx : x ∈ K) (ξ : E) :
    ⟪x, ξ⟫ ≤ supportFn K ξ :=
  le_ciSup (f := fun x : K => ⟪(x : E), ξ⟫) (supportFn_bddAbove hM ξ) ⟨x, hx⟩

theorem supportFn_zero {K : Set E} (hK : K.Nonempty) : supportFn K 0 = 0 := by
  haveI : Nonempty K := hK.to_subtype
  simp only [supportFn, inner_zero_right, ciSup_const]

theorem supportFn_lip {K : Set E} (hK : K.Nonempty) {M : ℝ} (hM : ∀ x ∈ K, ‖x‖ ≤ M) (ξ ξ' : E) :
    |supportFn K ξ - supportFn K ξ'| ≤ M * ‖ξ - ξ'‖ := by
  haveI : Nonempty K := hK.to_subtype
  have key : ∀ ξ ξ' : E, supportFn K ξ ≤ supportFn K ξ' + M * ‖ξ - ξ'‖ := fun ξ ξ' => by
    refine ciSup_le fun x => ?_
    have h1 := le_supportFn hM x.2 ξ'
    have h2 : ⟪(x : E), ξ - ξ'⟫ ≤ M * ‖ξ - ξ'‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM x x.2) (norm_nonneg _))
    rw [inner_sub_right] at h2
    linarith
  rw [abs_le]
  constructor
  · have := key ξ' ξ
    rw [norm_sub_rev] at this
    linarith
  · linarith [key ξ ξ']

/-- The support function of a nonempty bounded set is integrable under `stdGaussian E`. -/
theorem integrable_supportFn [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    (hK : K.Nonempty) (hb : Bornology.IsBounded K) : Integrable (supportFn K) (stdGaussian E) := by
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  obtain ⟨x₀, hx₀⟩ := hK
  have hM0 : 0 ≤ M := (norm_nonneg x₀).trans (hM x₀ hx₀)
  refine integrable_of_norm_le_poly (continuous_of_lip (supportFn_lip ⟨x₀, hx₀⟩ hM)).aestronglyMeasurable M 1
    fun ξ => ?_
  have h := supportFn_lip ⟨x₀, hx₀⟩ hM ξ 0
  rw [supportFn_zero ⟨x₀, hx₀⟩, sub_zero, sub_zero] at h
  rw [Real.norm_eq_abs, pow_one]
  nlinarith [norm_nonneg ξ]

end BcoDim.Stage
