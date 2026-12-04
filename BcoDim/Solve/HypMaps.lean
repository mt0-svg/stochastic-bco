/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.OracleGauss
public import BcoDim.Count.OnFam

/-!
# The solve's query map at the count's inputs

For a family `v` of the count (`OnFam v`: pairwise orthogonal, each of norm one or zero), `fproj v` is the
projection on `S = fspan v` (`starProjection_fspan`). The linear part of the solve's query map is
`peelA λ' ε v = λ' (id - fproj v + ε^{-1/2} fproj v)`: continuous in `(v, w)`, self-adjoint for every `v`, and of
squared Hilbert-Schmidt norm `E ‖peelA λ' ε v W‖² = λ'² (dim E - r + r/ε)` under the standard Gaussian, `r` the number
of nonzero vectors of `v` (`nnz v ≤ m`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

open BcoDim.Count

namespace BcoDim.Solve

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- `fproj v` as a continuous linear map. -/
@[expose] noncomputable def fprojL (v : Fin m → E) : E →L[ℝ] E := ∑ j, (innerSL ℝ (v j)).smulRight (v j)

theorem fprojL_apply (v : Fin m → E) (w : E) : fprojL v w = fproj v w := by
  simp [fprojL, fproj, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- The linear part of the solve's query map, `λ' (id - fproj v + ε^{-1/2} fproj v)`. -/
@[expose] noncomputable def peelA (lam ε : ℝ) (v : Fin m → E) : E →L[ℝ] E :=
  lam • (ContinuousLinearMap.id ℝ E - fprojL v + (√ε)⁻¹ • fprojL v)

theorem peelA_apply (lam ε : ℝ) (v : Fin m → E) (w : E) :
    peelA lam ε v w = lam • (w - fproj v w + (√ε)⁻¹ • fproj v w) := by
  simp [peelA, fprojL_apply]

theorem continuous_peelA (lam ε : ℝ) : Continuous fun p : (Fin m → E) × E => peelA lam ε p.1 p.2 := by
  have h : (fun p : (Fin m → E) × E => peelA lam ε p.1 p.2) =
      fun p => lam • (p.2 - fproj p.1 p.2 + (√ε)⁻¹ • fproj p.1 p.2) := by
    funext p
    exact peelA_apply lam ε p.1 p.2
  rw [h]
  exact continuous_const.smul ((continuous_snd.sub continuous_fproj).add (continuous_const.smul continuous_fproj))

/-- `peelA λ' ε (f x) (g x)` is continuous in `x` for continuous `f` and `g`. Stated on the components, so that
the unifier never unfolds `peelA` against a composition. -/
theorem continuous_peelA_comp {α : Type} [TopologicalSpace α] (lam ε : ℝ) {f : α → Fin m → E} {g : α → E}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => peelA lam ε (f x) (g x) := by
  have h := (continuous_peelA (E := E) (m := m) lam ε).comp (hf.prodMk hg)
  exact h

private lemma inner_fproj_comm (v : Fin m → E) (u w : E) : ⟪fproj v u, w⟫ = ⟪u, fproj v w⟫ := by
  unfold fproj
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (v i) u]
  ring

/-- `peelA λ' ε v` is self-adjoint, for every family `v`. -/
theorem inner_peelA_comm (lam ε : ℝ) (v : Fin m → E) (u w : E) :
    ⟪peelA lam ε v u, w⟫ = ⟪u, peelA lam ε v w⟫ := by
  simp only [peelA_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_left,
    inner_add_right, inner_sub_right, inner_fproj_comm]

open Classical in
/-- The number of nonzero vectors of a family. -/
@[expose] noncomputable def nnz (v : Fin m → E) : ℕ := (Finset.univ.filter fun j => v j ≠ 0).card

omit [InnerProductSpace ℝ E] in
theorem nnz_le (v : Fin m → E) : nnz v ≤ m := by
  classical
  unfold nnz
  refine (Finset.card_filter_le _ _).trans ?_
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integrable_inner_sq_std (u : E) : Integrable (fun w : E => ⟪u, w⟫ ^ 2) (stdGaussian E) := by
  refine (integrable_norm_clm_sq (innerSL ℝ u)).congr (Filter.Eventually.of_forall fun w => ?_)
  simp only [innerSL_apply_apply, Real.norm_eq_abs, sq_abs]

private lemma integrable_norm_sq_std : Integrable (fun w : E => ‖w‖ ^ 2) (stdGaussian E) := by
  simpa only [ContinuousLinearMap.id_apply] using integrable_norm_clm_sq (ContinuousLinearMap.id ℝ E)

private lemma integrable_norm_fproj_sq (v : Fin m → E) :
    Integrable (fun w : E => ‖fproj v w‖ ^ 2) (stdGaussian E) := by
  simpa only [fprojL_apply] using integrable_norm_clm_sq (fprojL v)

/-- `E ‖W‖² = dim E` under the standard Gaussian. -/
theorem integral_norm_sq_stdGaussian : ∫ w, ‖w‖ ^ 2 ∂stdGaussian E = Module.finrank ℝ E := by
  have hpt : ∀ w : E, ‖w‖ ^ 2 = ∑ i, ⟪stdOrthonormalBasis ℝ E i, w⟫ ^ 2 := fun w =>
    ((stdOrthonormalBasis ℝ E).sum_sq_inner_right w).symm
  have hfun : (fun w : E => ‖w‖ ^ 2) = fun w => ∑ i, ⟪stdOrthonormalBasis ℝ E i, w⟫ ^ 2 := funext hpt
  rw [hfun, integral_finsetSum _ (fun i _ => integrable_inner_sq_std (stdOrthonormalBasis ℝ E i))]
  simp [integral_inner_sq_stdGaussian, OrthonormalBasis.norm_eq_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_peelA_sq_pt {lam ε : ℝ} (hε : 0 < ε) {v : Fin m → E} (hv : OnFam v) (w : E) :
    ‖peelA lam ε v w‖ ^ 2 = lam ^ 2 * (‖w‖ ^ 2 + (ε⁻¹ - 1) * ‖fproj v w‖ ^ 2) := by
  have hx : w - fproj v w ∈ (fspan v)ᗮ := sub_fproj_mem_orthogonal hv w
  have hP : fproj v w ∈ fspan v := fproj_mem v w
  have hxP : ⟪w - fproj v w, fproj v w⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hP hx
  have hw : ‖w‖ ^ 2 = ‖w - fproj v w‖ ^ 2 + ‖fproj v w‖ ^ 2 := by
    have h := norm_add_sq_real (w - fproj v w) (fproj v w)
    rw [sub_add_cancel, hxP] at h
    linarith
  have hy : ‖(√ε)⁻¹ • fproj v w‖ ^ 2 = ε⁻¹ * ‖fproj v w‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hε.le]
  rw [peelA_apply, norm_smul lam, mul_pow, Real.norm_eq_abs, sq_abs, norm_add_sq_real, real_inner_smul_right,
    hxP, hy, hw]
  ring

private lemma integral_norm_fproj_sq_eq (v : Fin m → E) (hv : OnFam v) :
    ∫ w, ‖fproj v w‖ ^ 2 ∂stdGaussian E = (nnz v : ℝ) := by
  have hpt : ∀ w : E, ‖fproj v w‖ ^ 2 = ∑ j, ⟪v j, w⟫ ^ 2 := by
    intro w
    have hx : w - fproj v w ∈ (fspan v)ᗮ := sub_fproj_mem_orthogonal hv w
    have hP : fproj v w ∈ fspan v := fproj_mem v w
    have hPx : ⟪fproj v w, w - fproj v w⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hP hx
    have hPw : ⟪fproj v w, w⟫ = ⟪fproj v w, fproj v w⟫ := by
      have h : ⟪fproj v w, (w - fproj v w) + fproj v w⟫ =
          ⟪fproj v w, w - fproj v w⟫ + ⟪fproj v w, fproj v w⟫ := inner_add_right _ _ _
      rw [sub_add_cancel, hPx, zero_add] at h
      exact h
    rw [← real_inner_self_eq_norm_sq, ← hPw]
    simp only [fproj, sum_inner, real_inner_smul_left, sq]
  have hfun : (fun w : E => ‖fproj v w‖ ^ 2) = fun w => ∑ j, ⟪v j, w⟫ ^ 2 := funext hpt
  rw [hfun, integral_finsetSum _ (fun j _ => integrable_inner_sq_std (v j))]
  simp only [integral_inner_sq_stdGaussian]
  classical
  unfold nnz
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases hv.2 j with h0 | h1
  · simp [h0]
  · have hne : v j ≠ 0 := by
      intro h
      rw [h, norm_zero] at h1
      norm_num at h1
    simp [h1, hne]

/-- The squared Hilbert-Schmidt norm of `peelA λ' ε v` for `OnFam v`: `λ'² (dim E - r + r/ε)`, `r = nnz v`. -/
theorem integral_norm_peelA_sq (lam : ℝ) {ε : ℝ} (hε : 0 < ε) {v : Fin m → E} (hv : OnFam v) :
    ∫ w, ‖peelA lam ε v w‖ ^ 2 ∂stdGaussian E =
      lam ^ 2 * ((Module.finrank ℝ E : ℝ) - (nnz v : ℝ) + (nnz v : ℝ) / ε) := by
  have hfun : (fun w : E => ‖peelA lam ε v w‖ ^ 2) =
      fun w => lam ^ 2 * (‖w‖ ^ 2 + (ε⁻¹ - 1) * ‖fproj v w‖ ^ 2) :=
    funext fun w => norm_peelA_sq_pt hε hv w
  rw [hfun, integral_const_mul,
    integral_add integrable_norm_sq_std ((integrable_norm_fproj_sq v).const_mul (ε⁻¹ - 1)),
    integral_const_mul, integral_norm_sq_stdGaussian, integral_norm_fproj_sq_eq v hv]
  ring

end BcoDim.Solve
