/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.CSPath
public import BcoDim.Anchor.Learner.Cloud
public import LMLExplore.Analysis.InnerProductSpace.EllipticalPotential

@[expose] public section

/-!
# The trace sum of Proposition C.1 of the paper

On the stability of the run and (S1) of Lemma C.2 of the paper, for `T ≤ n`,

`W Σ_{1 ≤ r < T} tr M_r ≤ c d log((1 + ε_S) Σ_max⁻¹/d²)`, `c = 1 + ε_S + W (2/π)^{1/2} 2^{1/2} σ₁`

(`Blk.trace_sum_le`). The comparison precision `R_T` (the quadratic form `qR T`) is the design operator of LMLExplore
with regularizer `d I = S_0ᵀ S_0` and the vectors `(W m_{r,i})^{1/2} S_rᵀ e_{r,i}` (`e_{r,i}`, `m_{r,i}` the eigenvectors
and eigenvalues of `M_r`, `1 ≤ r < T`, flattened as `s = i + r d`). Each vector `x` of round `r` meets
`‖A_rᵀ x‖² ≤ c ⟨x, V⁻¹ x⟩` for the design operator `V` that includes it, since `V ⪯ R_{r+1} ⪯ c S_rᵀ S_r` by (S1) at
`r` and `|y|²_{H̄_r} ≤ (2/π)^{1/2} ‖A_r‖ ‖S_r y‖²` (`norm_adjoint_sq_le_inner_inverse`). The log-determinant lemma
(`LMLExplore.sum_inner_ringInverse_designOp_succ_le_log_det`) and the inequality of the arithmetic and geometric means
(`det_le_trace_div_finrank_pow`, `tr R_T ≤ (1 + ε_S) tr P_T ≤ (1 + ε_S) Σ_max⁻¹`) end the proof. This uses `H̄_r ⪰ 0`
only, not the trace step of the paper on an indefinite matrix.
-/

open MeasureTheory Real Finset
open scoped RealInnerProductSpace NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

open BcoDim.Anchor
open LMLExplore

variable {d : ℕ}

/-! ## Operators -/

/-- The trace of a linear map is `trL`. -/
theorem trace_eq_trL (M : L d) : LinearMap.trace ℝ (Euc d) (M : Euc d →ₗ[ℝ] Euc d) = trL M := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [trL, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe]

/-- The trace in any orthonormal basis. -/
theorem trL_eq_sum' (M : L d) (b : OrthonormalBasis (Fin d) ℝ (Euc d)) : trL M = ∑ i, ⟪b i, M (b i)⟫ := by
  rw [← trace_eq_trL, LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe]

/-- `⟨u, M v⟩ = E[φ(μ + A W)(⟨W, u⟩⟨W, v⟩ - ⟨u, v⟩)]`. -/
theorem inner_cloudM_apply {K : ℝ≥0} {φ : Euc d → ℝ} (hφ : LipschitzWith K φ) (s : LGState d) (u v : Euc d) :
    ⟪u, cloudM φ s v⟫ = ∫ h, φ (s.play h) * (⟪h, u⟫ * ⟪h, v⟫ - ⟪u, v⟫) ∂(gam d) := by
  have hI := integrable_cloudM_integrand hφ s
  rw [cloudM, ContinuousLinearMap.integral_apply hI, ← integral_inner (hI.apply_continuousLinearMap v)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  simp only [_root_.smul_apply, real_inner_smul_right, _root_.sub_apply,
    InnerProductSpace.rankOne_apply, ContinuousLinearMap.id_apply, inner_sub_right]
  rw [real_inner_comm h u]
  ring

theorem cloudM_symm {K : ℝ≥0} {φ : Euc d → ℝ} (hφ : LipschitzWith K φ) (s : LGState d) (u v : Euc d) :
    ⟪u, cloudM φ s v⟫ = ⟪v, cloudM φ s u⟫ := by
  rw [inner_cloudM_apply hφ, inner_cloudM_apply hφ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  simp only [real_inner_comm u v]
  ring

/-- An eigenbasis of a symmetric positive semidefinite operator. -/
theorem exists_eigen (M : L d) (hMs : ∀ u v, ⟪u, M v⟫ = ⟪v, M u⟫) (hMp : ∀ x, 0 ≤ ⟪x, M x⟫) :
    ∃ (e : OrthonormalBasis (Fin d) ℝ (Euc d)) (m : Fin d → ℝ), (∀ i, 0 ≤ m i) ∧ ∀ i, M (e i) = m i • e i := by
  have hS : (M : Euc d →ₗ[ℝ] Euc d).IsSymmetric := fun u v => by
    simp only [ContinuousLinearMap.coe_coe]
    rw [real_inner_comm, hMs]
  have hap : ∀ i, M (hS.eigenvectorBasis finrank_euclideanSpace_fin i) =
      hS.eigenvalues finrank_euclideanSpace_fin i • hS.eigenvectorBasis finrank_euclideanSpace_fin i := by
    intro i
    have h := hS.apply_eigenvectorBasis finrank_euclideanSpace_fin i
    simpa only [ContinuousLinearMap.coe_coe, RCLike.ofReal_real_eq_id, id] using h
  refine ⟨hS.eigenvectorBasis finrank_euclideanSpace_fin, hS.eigenvalues finrank_euclideanSpace_fin,
    fun i => ?_, hap⟩
  have h := hMp (hS.eigenvectorBasis finrank_euclideanSpace_fin i)
  rwa [hap, real_inner_smul_right, real_inner_self_eq_norm_sq,
    (hS.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 i, one_pow, mul_one] at h

section Spectral

variable {M : L d} {e : OrthonormalBasis (Fin d) ℝ (Euc d)} {m : Fin d → ℝ} (he : ∀ i, M (e i) = m i • e i)
include he

/-- `⟨v, M v⟩ = Σ_i m_i ⟨e_i, v⟩²`. -/
theorem inner_eq_sum_eigen (v : Euc d) : ⟪v, M v⟫ = ∑ i, m i * ⟪e i, v⟫ ^ 2 := by
  have hMv : M v = ∑ i, (m i * ⟪e i, v⟫) • e i := by
    conv_lhs => rw [← e.sum_repr' v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, he, smul_smul, mul_comm]
  rw [hMv, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_comm (e i) v]
  ring

/-- `tr M = Σ_i m_i`. -/
theorem trL_eq_sum_eigen : trL M = ∑ i, m i := by
  rw [trL_eq_sum' M e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]

end Spectral

/-- **The inverse of a dominated operator.** For `V` positive and invertible with `⟨y, V y⟩ ≤ c ‖S y‖²` for every `y`
and `S A = I`: `‖Aᵀ x‖² ≤ c ⟨x, V⁻¹ x⟩` (expand `0 ≤ ⟨u - z/c, V(u - z/c)⟩` at `u = V⁻¹ x`, `z = A Aᵀ x`). -/
theorem norm_adjoint_sq_le_inner_inverse {V A S : L d} (hV : V.IsPositive) (hVu : IsUnit V)
    (hSA : ∀ x, S (A x) = x) {c : ℝ} (hc : 0 < c) (hVS : ∀ y, ⟪y, V y⟫ ≤ c * ‖S y‖ ^ 2) (x : Euc d) :
    ‖ContinuousLinearMap.adjoint A x‖ ^ 2 ≤ c * ⟪x, Ring.inverse V x⟫ := by
  set u := Ring.inverse V x with hu
  have hVu' : V u = x := ContinuousLinearMap.apply_ringInverse_apply hVu x
  set z := A (ContinuousLinearMap.adjoint A x) with hz
  set a := ‖ContinuousLinearMap.adjoint A x‖ ^ 2 with ha
  have hxz : ⟪x, z⟫ = a := by
    rw [hz, ← ContinuousLinearMap.adjoint_inner_left, ha, real_inner_self_eq_norm_sq]
  have hSz : S z = ContinuousLinearMap.adjoint A x := hSA _
  have hzVz : ⟪z, V z⟫ ≤ c * a := by
    have := hVS z
    rwa [hSz] at this
  have hsym : ⟪u, V z⟫ = ⟪x, z⟫ := by
    have h := hV.isSymmetric u z
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [← h, hVu']
  have h0 := hV.inner_nonneg_right (u - c⁻¹ • z)
  have hexp : ⟪u - c⁻¹ • z, V (u - c⁻¹ • z)⟫ =
      ⟪u, x⟫ - 2 * c⁻¹ * a + c⁻¹ ^ 2 * ⟪z, V z⟫ := by
    have hzu : ⟪z, V u⟫ = a := by rw [hVu', real_inner_comm, hxz]
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hsym, hxz, hzu, hVu']
    ring
  rw [hexp] at h0
  have hux : ⟪u, x⟫ = ⟪x, u⟫ := real_inner_comm _ _
  have hci : c⁻¹ ^ 2 * ⟪z, V z⟫ ≤ c⁻¹ * a := by
    have h1 := mul_le_mul_of_nonneg_left hzVz (sq_nonneg c⁻¹)
    have e : c⁻¹ ^ 2 * (c * a) = c⁻¹ * a := by field_simp
    linarith
  have h2 : c⁻¹ * a ≤ ⟪x, u⟫ := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h3

/-- `Σ_{s < R d} f s = Σ_{r < R} Σ_{i < d} f (i + r d)`. -/
theorem sum_range_mul_eq (f : ℕ → ℝ) (R : ℕ) :
    ∑ s ∈ range (R * d), f s = ∑ r ∈ range R, ∑ i : Fin d, f ((i : ℕ) + r * d) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun i => f (i + R * d)) d).symm
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm]

/-- `Σ_{r < R} [1 ≤ r] f r = Σ_{1 ≤ r < R} f r`. -/
theorem sum_range_ite_eq_Ico (f : ℕ → ℝ) (R : ℕ) :
    ∑ r ∈ range R, (if 1 ≤ r then f r else 0) = ∑ r ∈ Ico 1 R, f r := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩

/-! ## The trace sum on one path -/

/-- The constant of the trace sum, `c = 1 + ε_S + W (2/π)^{1/2} 2^{1/2} σ₁`. -/
noncomputable def cLD (p : LGPar d) : ℝ := 1 + p.epsS + p.wRead * √(2 / π) * (√2 * p.sig1)

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- `‖A‖ ≤ 2^{1/2} σ₁` on a stable state (`Σ ⪯ 2 σ₁² I`). -/
theorem opNorm_A_le {s : LGState d} (hs : (anchorPar k d n).StabAB s) :
    ‖s.A‖ ≤ √2 * (anchorPar k d n).sig1 := by
  have hs0 := hb.sig1_pos
  have hAt : ‖ContinuousLinearMap.adjoint s.A‖ ≤ √2 * (anchorPar k d n).sig1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h2 : (√2 * (anchorPar k d n).sig1 * ‖v‖) ^ 2 = 2 * (anchorPar k d n).sig1 ^ 2 * ‖v‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (by rw [h2]; exact hs.1 v)
  rwa [LinearIsometryEquiv.norm_map] at hAt

theorem cLD_pos : 0 < cLD (anchorPar k d n) := by
  have := hb.epsS_nonneg
  have := hb.wRead_pos
  have := hb.sig1_pos
  unfold cLD
  positivity

variable {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ) (hφl : LipschitzWith 1 φ) {σ : ℝ} {w : ℕ → Euc d}
  {z : ℕ → ℝ}

include hφc hφl in
/-- `M_r` is symmetric and positive semidefinite, and `|y|²_{H̄_r} = |S_r y|²_{M_r}`. -/
theorem cloudM_run_facts (r : ℕ) :
    (∀ u v, ⟪u, cloudM φ ((anchorPar k d n).run φ σ w z r) v⟫ =
      ⟪v, cloudM φ ((anchorPar k d n).run φ σ w z r) u⟫) ∧
    (∀ x, 0 ≤ ⟪x, cloudM φ ((anchorPar k d n).run φ σ w z r) x⟫) ∧
    ∀ y, ⟪y, cloudHess φ ((anchorPar k d n).run φ σ w z r) y⟫ =
      ⟪((anchorPar k d n).run φ σ w z r).S y,
        cloudM φ ((anchorPar k d n).run φ σ w z r) (((anchorPar k d n).run φ σ w z r).S y)⟫ := by
  refine ⟨cloudM_symm hφl _, fun x => ?_, fun y => ?_⟩
  · rw [inner_cloudM_eq hφl _ (hb.run_SA φ σ w z r)]
    exact (cloudHess_bounds hφc hφl _ (hb.run_SA φ σ w z r) _).1
  · rw [inner_cloudM_eq hφl _ (hb.run_SA φ σ w z r), hb.run_AS φ σ w z r]

include hφc hφl in
/-- **The trace sum.** On the stability of the run and (S1) of Lemma C.2 of the paper, for `T ≤ n`:
`W Σ_{1 ≤ r < T} tr M_r ≤ c d log((1 + ε_S) Σ_max⁻¹/d²)`. -/
theorem trace_sum_le (hst : StabRun (anchorPar k d n) φ σ w z) (hS : Sandwich (anchorPar k d n) φ σ w z)
    {T : ℕ} (hT : T ≤ n) :
    (anchorPar k d n).wRead * ∑ r ∈ Ico 1 T, trL (cloudM φ ((anchorPar k d n).run φ σ w z r)) ≤
      cLD (anchorPar k d n) *
        (d * log ((1 + (anchorPar k d n).epsS) * (anchorPar k d n).SigInvMax / (d : ℝ) ^ 2)) := by
  set p := anchorPar k d n with hp
  set W := p.wRead with hW
  have hd0 : 0 < d := hb.one_le_d
  have hdR : (0 : ℝ) < d := hb.d_pos
  have hW0 : 0 ≤ W := hb.wRead_pos.le
  have hε0 : 0 ≤ p.epsS := hb.epsS_nonneg
  have hc : 0 < cLD p := hb.cLD_pos
  -- the eigen data of each `M_r`
  have hE : ∀ r, ∃ (e : OrthonormalBasis (Fin d) ℝ (Euc d)) (m : Fin d → ℝ), (∀ i, 0 ≤ m i) ∧
      ∀ i, cloudM φ (p.run φ σ w z r) (e i) = m i • e i := fun r =>
    exists_eigen _ (hb.cloudM_run_facts hφc hφl r).1 (hb.cloudM_run_facts hφc hφl r).2.1
  choose e m hm0 hme using hE
  -- the vectors of round `r`
  obtain ⟨v, hv0, hsq, hnorm⟩ : ∃ v : ℕ → Fin d → Euc d, (∀ i, v 0 i = 0) ∧
      (∀ r, 1 ≤ r → ∀ y, ∑ i, ⟪v r i, y⟫ ^ 2 = W * ⟪y, cloudHess φ (p.run φ σ w z r) y⟫) ∧
      (∀ r, 1 ≤ r → ∑ i, ‖ContinuousLinearMap.adjoint (p.run φ σ w z r).A (v r i)‖ ^ 2 =
        W * trL (cloudM φ (p.run φ σ w z r))) := by
    refine ⟨fun r i => if 1 ≤ r then √(W * m r i) • ContinuousLinearMap.adjoint (p.run φ σ w z r).S (e r i)
      else 0, fun i => by simp, fun r hr y => ?_, fun r hr => ?_⟩
    · simp only [hr, ↓reduceIte]
      rw [(hb.cloudM_run_facts hφc hφl r).2.2 y, inner_eq_sum_eigen (hme r), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, mul_pow,
        Real.sq_sqrt (mul_nonneg hW0 (hm0 r i))]
      ring
    · simp only [hr, ↓reduceIte]
      rw [trL_eq_sum_eigen (hme r), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hAS : ContinuousLinearMap.adjoint (p.run φ σ w z r).A
          (ContinuousLinearMap.adjoint (p.run φ σ w z r).S (e r i)) = e r i := by
        refine ext_inner_right ℝ fun y => ?_
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, hb.run_SA]
      rw [map_smul, hAS, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (mul_nonneg hW0 (hm0 r i)), (e r).orthonormal.1 i, one_pow, mul_one]
  -- their flattening
  obtain ⟨X, hXv⟩ : ∃ X : ℕ → Euc d, ∀ r (i : Fin d), X ((i : ℕ) + r * d) = v r i := by
    refine ⟨fun s => v (s / d) ⟨s % d, Nat.mod_lt s hd0⟩, fun r i => ?_⟩
    have hmod : (⟨((i : ℕ) + r * d) % d, Nat.mod_lt _ hd0⟩ : Fin d) = i :=
      Fin.ext (show ((i : ℕ) + r * d) % d = i by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2])
    have hdiv : ((i : ℕ) + r * d) / d = r := by
      rw [Nat.add_mul_div_right _ _ hd0, Nat.div_eq_of_lt i.2, zero_add]
    show v (((i : ℕ) + r * d) / d) ⟨((i : ℕ) + r * d) % d, _⟩ = v r i
    rw [hmod, hdiv]
  -- the design operators
  have hV0p : ((d : ℝ) • (1 : L d)).IsPositive := ContinuousLinearMap.isPositive_smul_one hdR.le
  have hV0u : IsUnit ((d : ℝ) • (1 : L d)) := ContinuousLinearMap.isUnit_smul_one hdR.ne'
  have hVp : ∀ t, (designOp ((d : ℝ) • (1 : L d)) X t).IsPositive := isPositive_designOp_smul_one hdR.le X
  have hVu : ∀ t, IsUnit (designOp ((d : ℝ) • (1 : L d)) X t) := isUnit_designOp_smul_one hdR X
  have hmono : ∀ t t' y, t ≤ t' →
      ⟪y, designOp ((d : ℝ) • (1 : L d)) X t y⟫ ≤ ⟪y, designOp ((d : ℝ) • (1 : L d)) X t' y⟫ := by
    intro t t' y htt
    rw [inner_designOp_smul_one_apply_self, inner_designOp_smul_one_apply_self]
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htt) fun s _ _ => sq_nonneg ⟪X s, y⟫
    linarith
  -- the comparison precision is the design operator at `R d`
  have hqR : ∀ R y, ⟪y, designOp ((d : ℝ) • (1 : L d)) X (R * d) y⟫ = qR p φ σ w z R y := by
    intro R y
    rw [inner_designOp_smul_one_apply_self, sum_range_mul_eq (fun s => ⟪X s, y⟫ ^ 2) R, qR, run_zero,
      hb.init_S_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hdR.le]
    congr 1
    simp only [hXv]
    rw [← sum_range_ite_eq_Ico, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : 1 ≤ r
    · rw [hsq r hr y]; simp only [hr, ↓reduceIte, hW]
    · have h0 : r = 0 := by omega
      subst h0
      simp [hv0]
  -- one round: `R_{r+1} ⪯ c S_rᵀ S_r`
  have hround : ∀ r, 1 ≤ r → r < T → ∀ y,
      qR p φ σ w z (r + 1) y ≤ cLD p * ‖(p.run φ σ w z r).S y‖ ^ 2 := by
    intro r hr1 hrT y
    have hrn : r ≤ n := by omega
    have h1 : qR p φ σ w z (r + 1) y =
        qR p φ σ w z r y + W * ⟪y, cloudHess φ (p.run φ σ w z r) y⟫ := by
      simp only [qR, hW]
      rw [Finset.sum_Ico_succ_top hr1, mul_add, add_assoc]
    have h2 : qR p φ σ w z r y ≤ (1 + p.epsS) * ‖(p.run φ σ w z r).S y‖ ^ 2 := by
      have := (abs_le.1 (hS.2 r hrn y)).1
      linarith
    have hy : ‖y‖ ≤ √2 * p.sig1 * ‖(p.run φ σ w z r).S y‖ := by
      calc ‖y‖ = ‖(p.run φ σ w z r).A ((p.run φ σ w z r).S y)‖ := by rw [hb.run_AS]
        _ ≤ ‖(p.run φ σ w z r).A‖ * ‖(p.run φ σ w z r).S y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ √2 * p.sig1 * ‖(p.run φ σ w z r).S y‖ :=
            mul_le_mul_of_nonneg_right (hb.opNorm_A_le (hst.1 r hrn)) (norm_nonneg _)
    have h3 : ⟪y, cloudHess φ (p.run φ σ w z r) y⟫ ≤
        √2 * p.sig1 * ‖(p.run φ σ w z r).S y‖ * (‖(p.run φ σ w z r).S y‖ * √(2 / π)) :=
      (cloudHess_bounds hφc hφl _ (hb.run_SA φ σ w z r) y).2.trans
        (mul_le_mul_of_nonneg_right hy (by positivity))
    rw [h1]
    calc qR p φ σ w z r y + W * ⟪y, cloudHess φ (p.run φ σ w z r) y⟫
        ≤ (1 + p.epsS) * ‖(p.run φ σ w z r).S y‖ ^ 2 +
            W * (√2 * p.sig1 * ‖(p.run φ σ w z r).S y‖ * (‖(p.run φ σ w z r).S y‖ * √(2 / π))) :=
          add_le_add h2 (mul_le_mul_of_nonneg_left h3 hW0)
      _ = cLD p * ‖(p.run φ σ w z r).S y‖ ^ 2 := by rw [cLD, ← hW]; ring
  -- one vector
  have hvec : ∀ r < T, ∀ i : Fin d, ‖ContinuousLinearMap.adjoint (p.run φ σ w z r).A (v r i)‖ ^ 2 ≤
      cLD p * ⟪X ((i : ℕ) + r * d),
        Ring.inverse (designOp ((d : ℝ) • (1 : L d)) X ((i : ℕ) + r * d + 1)) (X ((i : ℕ) + r * d))⟫ := by
    intro r hrT i
    rw [hXv]
    by_cases hr : 1 ≤ r
    · refine norm_adjoint_sq_le_inner_inverse (hVp _) (hVu _) (hb.run_SA φ σ w z r) hc (fun y => ?_) _
      calc ⟪y, designOp ((d : ℝ) • (1 : L d)) X ((i : ℕ) + r * d + 1) y⟫
          ≤ ⟪y, designOp ((d : ℝ) • (1 : L d)) X ((r + 1) * d) y⟫ :=
            hmono _ _ y (by have := i.2; rw [add_mul, one_mul]; omega)
        _ = qR p φ σ w z (r + 1) y := hqR (r + 1) y
        _ ≤ _ := hround r hr hrT y
    · have h0 : r = 0 := by omega
      subst h0
      simp [hv0]
  -- the sum of the traces
  have hsum : W * ∑ r ∈ Ico 1 T, trL (cloudM φ (p.run φ σ w z r)) =
      ∑ r ∈ range T, ∑ i : Fin d, ‖ContinuousLinearMap.adjoint (p.run φ σ w z r).A (v r i)‖ ^ 2 := by
    rw [Finset.mul_sum, ← sum_range_ite_eq_Ico]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : 1 ≤ r
    · simp only [hr, ↓reduceIte]; rw [hnorm r hr]
    · have h0 : r = 0 := by omega
      subst h0
      simp [hv0]
  -- the determinants
  have hLD := sum_inner_ringInverse_designOp_succ_le_log_det hV0p hV0u X (T * d)
  have hdet0 : LinearMap.det (((d : ℝ) • (1 : L d) : L d) : Euc d →ₗ[ℝ] Euc d) = (d : ℝ) ^ d := by
    rw [ContinuousLinearMap.det_smul_one, finrank_euclideanSpace_fin]
  have hVTpos : 0 < LinearMap.det (designOp ((d : ℝ) • (1 : L d)) X (T * d) : Euc d →ₗ[ℝ] Euc d) :=
    (hVp _).toLinearMap.det_pos ((LinearMap.isUnit_iff_ker_eq_bot _).1
      ((hVu _).map ContinuousLinearMap.toLinearMapRingHom))
  have hAM := (hVp (T * d)).det_le_trace_div_finrank_pow
  rw [finrank_euclideanSpace_fin, trace_eq_trL] at hAM
  have htrV : trL (designOp ((d : ℝ) • (1 : L d)) X (T * d)) ≤ (1 + p.epsS) * p.SigInvMax := by
    unfold trL
    calc ∑ j, ⟪EuclideanSpace.single j (1 : ℝ),
          designOp ((d : ℝ) • (1 : L d)) X (T * d) (EuclideanSpace.single j 1)⟫
        ≤ ∑ j, (1 + p.epsS) * ‖(p.run φ σ w z T).S (EuclideanSpace.single j 1)‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [hqR T]
          have := (abs_le.1 (hS.2 T hT (EuclideanSpace.single j 1))).1
          linarith
      _ = (1 + p.epsS) * precTrace (p.run φ σ w z T).S := by rw [precTrace, Finset.mul_sum]
      _ ≤ (1 + p.epsS) * p.SigInvMax := mul_le_mul_of_nonneg_left (hst.1 T hT).2 (by linarith)
  have htr0 : (d : ℝ) ^ 2 ≤ trL (designOp ((d : ℝ) • (1 : L d)) X (T * d)) := by
    unfold trL
    calc (d : ℝ) ^ 2 = ∑ _j : Fin d, (d : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h := mul_norm_sq_le_inner_designOp_apply (d : ℝ) X (T * d) (EuclideanSpace.single j (1 : ℝ))
          rwa [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 j, one_pow, mul_one] at h
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have hlog : log (LinearMap.det (designOp ((d : ℝ) • (1 : L d)) X (T * d) : Euc d →ₗ[ℝ] Euc d) /
        LinearMap.det (((d : ℝ) • (1 : L d) : L d) : Euc d →ₗ[ℝ] Euc d)) ≤
      d * log ((1 + p.epsS) * p.SigInvMax / (d : ℝ) ^ 2) := by
    rw [hdet0]
    set t := trL (designOp ((d : ℝ) • (1 : L d)) X (T * d)) with ht
    have ht0 : 0 < t / (d : ℝ) ^ 2 := div_pos (hd2.trans_le htr0) hd2
    have h1 : LinearMap.det (designOp ((d : ℝ) • (1 : L d)) X (T * d) : Euc d →ₗ[ℝ] Euc d) / (d : ℝ) ^ d ≤
        (t / (d : ℝ) ^ 2) ^ d := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ (t / d) ^ d := hAM
        _ = (t / (d : ℝ) ^ 2) ^ d * (d : ℝ) ^ d := by
            rw [← mul_pow]
            congr 1
            field_simp
    calc log (LinearMap.det (designOp ((d : ℝ) • (1 : L d)) X (T * d) : Euc d →ₗ[ℝ] Euc d) / (d : ℝ) ^ d)
        ≤ log ((t / (d : ℝ) ^ 2) ^ d) := log_le_log (div_pos hVTpos (by positivity)) h1
      _ = d * log (t / (d : ℝ) ^ 2) := by rw [Real.log_pow]
      _ ≤ d * log ((1 + p.epsS) * p.SigInvMax / (d : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (log_le_log ht0 ?_) hdR.le
          gcongr
  calc W * ∑ r ∈ Ico 1 T, trL (cloudM φ (p.run φ σ w z r))
      = ∑ r ∈ range T, ∑ i : Fin d, ‖ContinuousLinearMap.adjoint (p.run φ σ w z r).A (v r i)‖ ^ 2 := hsum
    _ ≤ ∑ r ∈ range T, ∑ i : Fin d, cLD p * ⟪X ((i : ℕ) + r * d),
          Ring.inverse (designOp ((d : ℝ) • (1 : L d)) X ((i : ℕ) + r * d + 1)) (X ((i : ℕ) + r * d))⟫ :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun i _ => hvec r (Finset.mem_range.1 hr) i
    _ = cLD p * ∑ s ∈ range (T * d),
          ⟪X s, Ring.inverse (designOp ((d : ℝ) • (1 : L d)) X (s + 1)) (X s)⟫ := by
        rw [sum_range_mul_eq _ T, Finset.mul_sum]
        simp only [Finset.mul_sum]
    _ ≤ cLD p * log (LinearMap.det (designOp ((d : ℝ) • (1 : L d)) X (T * d) : Euc d →ₗ[ℝ] Euc d) /
          LinearMap.det (((d : ℝ) • (1 : L d) : L d) : Euc d →ₗ[ℝ] Euc d)) :=
        mul_le_mul_of_nonneg_left hLD hc.le
    _ ≤ cLD p * (d * log ((1 + p.epsS) * p.SigInvMax / (d : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hlog hc.le

end Blk

end BcoDim.Width
