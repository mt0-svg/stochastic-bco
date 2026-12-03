/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Singular value decomposition of an operator of a Euclidean space

`exists_svd`: for `C : E →L[ℝ] E` on a real inner product space of dimension `n`, orthonormal bases
`q`, `p` and `0 ≤ s_i ≤ ‖C‖` with `C q_i = s_i p_i` and `Cᵀ p_i = s_i q_i`: `q` is an eigenvector basis
of `Cᵀ C`, `s_i = ‖C q_i‖`, and `p` extends the orthonormal family `C q_i / s_i` (`s_i ≠ 0`).
-/

open scoped RealInnerProductSpace

namespace BcoDim.Oct30.Width.SVD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem isSymmetric_adjoint_comp_self (C : E →L[ℝ] E) :
    ((ContinuousLinearMap.adjoint C ∘L C : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- **Singular value decomposition.** -/
theorem exists_svd {n : ℕ} (hn : Module.finrank ℝ E = n) (C : E →L[ℝ] E) :
    ∃ (q p : OrthonormalBasis (Fin n) ℝ E) (s : Fin n → ℝ), (∀ i, 0 ≤ s i) ∧ (∀ i, s i ≤ ‖C‖) ∧
      (∀ i, C (q i) = s i • p i) ∧ ∀ i, ContinuousLinearMap.adjoint C (p i) = s i • q i := by
  classical
  have hT := isSymmetric_adjoint_comp_self C
  set q := hT.eigenvectorBasis hn with hq
  have hCC : ∀ i j, ⟪C (q i), C (q j)⟫ = hT.eigenvalues hn i * ⟪q i, q j⟫ := by
    intro i j
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.coe_coe, hT.apply_eigenvectorBasis hn i, real_inner_smul_left]
    rfl
  have hqo := orthonormal_iff_ite.1 q.orthonormal
  set s : Fin n → ℝ := fun i => ‖C (q i)‖ with hs
  have horth : ∀ i j, i ≠ j → ⟪C (q i), C (q j)⟫ = 0 := fun i j hij => by
    rw [hCC, hqo, ite_eq_right hij, mul_zero]
  set v : Fin n → E := fun i => (s i)⁻¹ • C (q i) with hv
  set S : Set (Fin n) := {i | s i ≠ 0} with hS
  have hvo : Orthonormal ℝ (S.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, hv, real_inner_smul_left, real_inner_smul_right, Subtype.mk.injEq]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
      have : s i ≠ 0 := hi
      field_simp
      rfl
    · rw [ite_eq_right hij, horth i j hij, mul_zero, mul_zero]
  obtain ⟨p, hp⟩ := hvo.exists_orthonormalBasis_extension_of_card_eq (by simp [hn])
  have hCq : ∀ i, C (q i) = s i • p i := by
    intro i
    by_cases hi : s i = 0
    · rw [hi, zero_smul]; exact norm_eq_zero.1 hi
    · rw [hp i hi, hv, smul_smul, mul_inv_cancel₀ hi, one_smul]
  have hpo := orthonormal_iff_ite.1 p.orthonormal
  refine ⟨q, p, s, fun i => norm_nonneg _, fun i => ?_, hCq, fun i => ?_⟩
  · calc s i ≤ ‖C‖ * ‖q i‖ := C.le_opNorm _
      _ = ‖C‖ := by rw [q.orthonormal.1 i, mul_one]
  · rw [← q.sum_repr' (ContinuousLinearMap.adjoint C (p i))]
    rw [Finset.sum_eq_single i]
    · rw [ContinuousLinearMap.adjoint_inner_right, hCq, real_inner_smul_left, hpo, ite_eq_left rfl, mul_one]
    · intro k _ hki
      rw [ContinuousLinearMap.adjoint_inner_right, hCq, real_inner_smul_left, hpo, ite_eq_right hki, mul_zero,
        zero_smul]
    · simp

end BcoDim.Oct30.Width.SVD
