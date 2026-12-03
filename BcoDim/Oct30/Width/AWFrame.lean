/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Width.AWStein
public import BcoDim.Oct30.Anchor.Learner.Cloud
public import BcoDim.Oct30.Width.WidthCCloud

@[expose] public section

/-!
# The frame matrix as an operator

For a closed convex nonempty `K ⊆ ℝ^d` with `‖y‖ ≤ R` on `K`, the frame matrix `U = cloudM h (frameState d)` of its
support function `h`, read as an operator of `ℝ^d`:
* `trL_comp_eq_sum`: `tr(B U) = Σ_{j,m} ⟨b_j, B b_m⟩ ⟨b_m, U b_j⟩` in any orthonormal basis `b`;
* `trL_comp_eigen`, `trL_comp_nonneg`, `trL_comp_mono`: the trace `tr(B U)` against a symmetric positive semidefinite
  `U`, in the eigenvectors of `U`;
* `inner_frame`: `⟨u, U v⟩ = M_h(u, v)`, so `U` is symmetric (`frame_isSymmetric`) and positive semidefinite
  (`frame_psd`, from `cloudHess_bounds` at `h/(R + 1)`);
* `gaussianWidth_le_trL`: the Gaussian width of `K` is at most `tr U`;
* `trL_start_le`: `tr(AᵀA U) ≤ R_E ‖A‖ d^{1/2}` when `‖A (u - c)‖ ≤ R_E` on `K`;
* `cloudGrad_frame_mem`: the Steiner point `σ̃ = cloudGrad h (frameState d)` lies in `K`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal

namespace BcoDim.Oct30.Width

open BcoDim.Oct30.Anchor
open BcoDim.Oct30.Width.Chaos (sM sV)

variable {n : ℕ}

/-! ## Traces against an operator -/

/-- `tr(B U) = Σ_{j,m} ⟨b_j, B b_m⟩ ⟨b_m, U b_j⟩` in an orthonormal basis `b`. -/
theorem trL_comp_eq_sum (B U : L (n + 1)) (b : OrthonormalBasis (Fin (n + 1)) ℝ (Euc (n + 1))) :
    trL (B ∘L U) = ∑ j, ∑ m, ⟪b j, B (b m)⟫ * ⟪b m, U (b j)⟫ := by
  rw [trL_eq_sum _ b]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← b.sum_repr' (U (b j))]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, real_inner_smul_right]
  ring

section Eigen

variable {U : L (n + 1)} (hU : (U : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)).IsSymmetric)

theorem apply_eigen (i : Fin (n + 1)) :
    U (hU.eigenvectorBasis finrank_euclideanSpace_fin i) =
      hU.eigenvalues finrank_euclideanSpace_fin i • hU.eigenvectorBasis finrank_euclideanSpace_fin i := by
  have h := hU.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  simpa only [ContinuousLinearMap.coe_coe, RCLike.ofReal_real_eq_id, id] using h

theorem eigenvalues_eq_inner (i : Fin (n + 1)) :
    hU.eigenvalues finrank_euclideanSpace_fin i =
      ⟪hU.eigenvectorBasis finrank_euclideanSpace_fin i, U (hU.eigenvectorBasis finrank_euclideanSpace_fin i)⟫ := by
  rw [apply_eigen hU, real_inner_smul_right, real_inner_self_eq_norm_sq,
    (hU.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 i]
  ring

/-- The trace of `B U` in the eigenvectors of a symmetric `U`: `tr(B U) = Σ_i u_i ⟨e_i, B e_i⟩`. -/
theorem trL_comp_eigen (B : L (n + 1)) :
    trL (B ∘L U) = ∑ i, hU.eigenvalues finrank_euclideanSpace_fin i *
      ⟪hU.eigenvectorBasis finrank_euclideanSpace_fin i, B (hU.eigenvectorBasis finrank_euclideanSpace_fin i)⟫ := by
  rw [trL_eq_sum _ (hU.eigenvectorBasis finrank_euclideanSpace_fin)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply, apply_eigen hU, map_smul, real_inner_smul_right]

variable (hUp : ∀ x, 0 ≤ ⟪x, U x⟫)
include hU hUp

theorem eigenvalues_nonneg (i : Fin (n + 1)) : 0 ≤ hU.eigenvalues finrank_euclideanSpace_fin i := by
  rw [eigenvalues_eq_inner hU]
  exact hUp _

/-- `tr(B U) ≥ 0` for `B` and `U` positive semidefinite, `U` symmetric. -/
theorem trL_comp_nonneg {B : L (n + 1)} (hB : ∀ x, 0 ≤ ⟪x, B x⟫) : 0 ≤ trL (B ∘L U) := by
  rw [trL_comp_eigen hU]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (eigenvalues_nonneg hU hUp i) (hB _)

/-- The trace against a symmetric positive semidefinite `U` is monotone: if
`c₁ ‖x‖² ≤ ⟨x, Q₀ x⟩ + c₂ Σ_{r ∈ s} ⟨x, Q_r x⟩` for every `x`, then
`c₁ tr U ≤ tr(Q₀ U) + c₂ Σ_{r ∈ s} tr(Q_r U)`. -/
theorem trL_comp_mono {ι : Type*} (s : Finset ι) (Q₀ : L (n + 1)) (Q : ι → L (n + 1)) {c₁ c₂ : ℝ}
    (hQ : ∀ x, c₁ * ‖x‖ ^ 2 ≤ ⟪x, Q₀ x⟫ + c₂ * ∑ r ∈ s, ⟪x, Q r x⟫) :
    c₁ * trL U ≤ trL (Q₀ ∘L U) + c₂ * ∑ r ∈ s, trL (Q r ∘L U) := by
  have h1 : trL U = ∑ i, hU.eigenvalues finrank_euclideanSpace_fin i *
      ‖hU.eigenvectorBasis finrank_euclideanSpace_fin i‖ ^ 2 := by
    have h0 : trL U = trL (ContinuousLinearMap.id ℝ (Euc (n + 1)) ∘L U) := by rw [ContinuousLinearMap.id_comp]
    rw [h0, trL_comp_eigen hU]
    simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [h1, trL_comp_eigen hU]
  simp only [trL_comp_eigen hU]
  set e := hU.eigenvectorBasis finrank_euclideanSpace_fin
  set u := hU.eigenvalues finrank_euclideanSpace_fin
  have e2 : c₂ * ∑ r ∈ s, ∑ i, u i * ⟪e i, Q r (e i)⟫ = ∑ i, u i * (c₂ * ∑ r ∈ s, ⟪e i, Q r (e i)⟫) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [e2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := mul_le_mul_of_nonneg_left (hQ (e i)) (eigenvalues_nonneg hU hUp i)
  rw [mul_add] at hi
  linarith

end Eigen

/-! ## The frame matrix of a support function -/

section Frame

variable {K : Set (Euc (n + 1))} (hKne : K.Nonempty) {R : ℝ≥0} (hKR : ∀ y ∈ K, ‖y‖ ≤ R)
include hKne hKR

/-- `⟨u, U v⟩ = M_h(u, v)`. -/
theorem inner_frame (u v : Euc (n + 1)) :
    ⟪u, cloudM (supportFn K) (frameState (n + 1)) v⟫ = sM (supportFn K) u v := by
  rw [inner_cloudM_sM (Chaos.lipschitz_supportFn hKne hKR)]
  simp only [frameState_play]

theorem frame_symm (u v : Euc (n + 1)) :
    ⟪u, cloudM (supportFn K) (frameState (n + 1)) v⟫ = ⟪v, cloudM (supportFn K) (frameState (n + 1)) u⟫ := by
  rw [inner_frame hKne hKR, inner_frame hKne hKR, sM_comm]

theorem frame_isSymmetric :
    (cloudM (supportFn K) (frameState (n + 1)) : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)).IsSymmetric := fun u v => by
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, frame_symm hKne hKR]

/-- `U ⪰ 0`: the mean Hessian of the convex `1`-Lipschitz function `h/(R + 1)` at the frame state. -/
theorem frame_psd (x : Euc (n + 1)) : 0 ≤ ⟪x, cloudM (supportFn K) (frameState (n + 1)) x⟫ := by
  set c : ℝ := ((R : ℝ) + 1)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hcR : c * R ≤ 1 := by
    rw [hc, inv_mul_le_iff₀ (by positivity)]
    linarith
  have hhl := Chaos.lipschitz_supportFn hKne hKR
  have hφ : LipschitzWith 1 (fun z => c * supportFn K z) := LipschitzWith.of_dist_le_mul fun u v => by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc0, NNReal.coe_one, one_mul]
    have h := hhl.dist_le_mul u v
    rw [Real.dist_eq] at h
    calc c * |supportFn K u - supportFn K v| ≤ c * (R * dist u v) := mul_le_mul_of_nonneg_left h hc0.le
      _ = (c * R) * dist u v := by ring
      _ ≤ 1 * dist u v := mul_le_mul_of_nonneg_right hcR dist_nonneg
      _ = dist u v := one_mul _
  have hφc : ConvexOn ℝ Set.univ (fun z => c * supportFn K z) := by
    have h := (Chaos.convexOn_supportFn hKne (R := (R : ℝ)) hKR).smul hc0.le
    simpa only [Pi.smul_apply, smul_eq_mul] using h
  have h := (cloudHess_bounds hφc hφ (frameState (n + 1)) (fun _ => rfl) x).1
  have e1 : ⟪x, cloudHess (fun z => c * supportFn K z) (frameState (n + 1)) x⟫ =
      ⟪x, cloudM (fun z => c * supportFn K z) (frameState (n + 1)) x⟫ :=
    (inner_cloudM_eq hφ (frameState (n + 1)) (fun _ => rfl) x).symm
  have e2 : ⟪x, cloudM (fun z => c * supportFn K z) (frameState (n + 1)) x⟫ =
      c * ⟪x, cloudM (supportFn K) (frameState (n + 1)) x⟫ := by
    rw [inner_cloudM hφ, inner_cloudM hhl, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only
    ring
  rw [e1, e2] at h
  exact nonneg_of_mul_nonneg_right (by linarith) hc0

/-- **The Gaussian width of `K` is at most `tr U`.** -/
theorem gaussianWidth_le_trL :
    gaussianWidth K (gam (n + 1)) ≤ trL (cloudM (supportFn K) (frameState (n + 1))) := by
  have h := width_sub_le_sum_sM hKne hKR (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
  rw [BcoDim.Oct30.Stage.supportFn_zero hKne, sub_zero] at h
  rw [← ContinuousLinearMap.id_comp (cloudM (supportFn K) (frameState (n + 1))),
    trL_comp_eq_sum _ _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)]
  simp only [inner_frame hKne hKR]
  exact h

/-- **The start term.** `tr(AᵀA U) ≤ R_E ‖A‖ d^{1/2}` when `‖A (u - c)‖ ≤ R_E` on `K`. -/
theorem trL_start_le (hKc : Convex ℝ K) (hKcl : IsClosed K) (A : L (n + 1)) (c : Euc (n + 1)) {RE : ℝ}
    (hRE : ∀ u ∈ K, ‖A (u - c)‖ ≤ RE) :
    trL ((ContinuousLinearMap.adjoint A ∘L A) ∘L cloudM (supportFn K) (frameState (n + 1))) ≤
      RE * ‖A‖ * √((n + 1 : ℕ) : ℝ) := by
  rw [trL_comp_eq_sum _ _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)]
  simp only [inner_frame hKne hKR]
  exact sum_sM_adjoint_le' hKne hKR _ hKc hKcl A c hRE

/-- **The Steiner point lies in `K`.** -/
theorem cloudGrad_frame_mem (hKc : Convex ℝ K) (hKcl : IsClosed K) :
    cloudGrad (supportFn K) (frameState (n + 1)) ∈ K := by
  set g := cloudGrad (supportFn K) (frameState (n + 1)) with hg
  set b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
  refine mem_of_inner_le_supportFn hKne hKc hKcl fun v => ?_
  have h := sum_sV_le' hKne hKR b v
  have hV : ∀ u, sV (supportFn K) u = ⟪g, u⟫ := fun u => by
    rw [hg, inner_cloudGrad_sV (Chaos.lipschitz_supportFn hKne hKR), frameState_S, ContinuousLinearMap.id_apply]
    simp only [frameState_play]
  simp only [hV] at h
  calc ⟪g, v⟫ = ∑ j, ⟪b j, v⟫ * ⟪g, b j⟫ := by
        rw [← b.sum_inner_mul_inner g v]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ supportFn K v := h

end Frame

end BcoDim.Oct30.Width
