/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Anchor.Learner.Read
public import BcoDim.Oct30.Width.WidthC

@[expose] public section

/-!
# The frame matrix of a support function

For the support function `h` of a closed convex nonempty `K ⊆ ℝ^d` with `‖y‖ ≤ R` on `K`, the frame matrix
`U = E[h(Z)(Z Zᵀ - I)]` (`cloudM h` at `frameState`) and the Steiner vector `σ̃ = E[h(Z) Z]` (`cloudGrad h` at
`frameState`) satisfy, in an orthonormal basis `b`:
* `sum_sM_eq`: Stein's identity `Σ_{j,m} ⟨b_j, B b_m⟩ M_H(b_m, b_j) = E H'(Z)(B Z)` for a `C¹` function `H` with a
  bounded derivative;
* `integral_sub_le_sum_sM`: `E h(Z) - h(0) ≤ Σ_{j,m} ⟨b_j, b_m⟩ M_h(b_m, b_j)` (that is, `≤ tr U`);
* `sum_sM_adjoint_le`: `Σ_{j,m} ⟨b_j, Aᵀ A b_m⟩ M_h(b_m, b_j) ≤ R_E ‖A‖ d^{1/2}` when `‖A (u - c)‖ ≤ R_E` on `K`;
* `sum_sV_le`: `Σ_j ⟨b_j, v⟩ g_h(b_j) ≤ h(v)` for every `v` (so `σ̃ ∈ K`, `mem_of_inner_le_supportFn`).
Each by Stein's identities for the convex smoothings `H_k` of `h` (`BcoDim.Vendor.AdversarialBco.Body.smooth_convex`), whose
gradients lie in `K` (`gradient_mem`), and the limit of the Stein forms.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal

namespace BcoDim.Oct30.Width

open BcoDim.Oct30.Anchor
open BcoDim.Oct30.Width.Chaos
open BcoDim.Oct30.Stage (integrable_of_norm_le_poly)

variable {n : ℕ}

/-! ## Stein's identities for a trace and for a vector -/

section Stein

variable (b : OrthonormalBasis (Fin (n + 1)) ℝ (Euc (n + 1)))

theorem integrable_fderiv_qmap {H : Euc (n + 1) → ℝ} (hH : ContDiff ℝ 1 H) {K : ℝ}
    (hK : ∀ x, ‖fderiv ℝ H x‖ ≤ K) (v : Euc (n + 1)) :
    Integrable (fun z => fderiv ℝ H (qmap b z) v) (gpi (Fin (n + 1))) := by
  refine Integrable.of_bound ?_ (K * ‖v‖) (Filter.Eventually.of_forall fun z => ?_)
  · exact (((hH.continuous_fderiv one_ne_zero).comp (continuous_qmap b)).clm_apply
      continuous_const).aestronglyMeasurable
  · exact ((fderiv ℝ H (qmap b z)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg v))

/-- **Stein's identity for a trace.** `Σ_{j,m} ⟨b_j, B b_m⟩ M_H(b_m, b_j) = E H'(Z)(B Z)`. -/
theorem sum_sM_eq {H : Euc (n + 1) → ℝ} (hH : ContDiff ℝ 1 H) {K : ℝ} (hK : ∀ x, ‖fderiv ℝ H x‖ ≤ K)
    (B : L (n + 1)) :
    ∑ j, ∑ m, ⟪b j, B (b m)⟫ * sM H (b m) (b j) = ∫ x, fderiv ℝ H x (B x) ∂(gam (n + 1)) := by
  have hd : Differentiable ℝ H := hH.differentiable one_ne_zero
  have hR : Reg (fun z => H (qmap b z)) := reg_comp b hH hK
  have hdL : ∀ i, MemLp (fun z => fderiv ℝ H (qmap b z) (b i)) 2 (gpi (Fin (n + 1))) := fun i =>
    MemLp.ae_eq (Filter.Eventually.of_forall fun z => pd_comp b hd i z) (hR.memLp_pd i)
  have hzd : ∀ m j, Integrable (fun z => z m * fderiv ℝ H (qmap b z) (b j)) (gpi (Fin (n + 1))) :=
    fun m j => (memLp_coord m).integrable_mul (hdL j)
  have hcont : Continuous (fun x : Euc (n + 1) => fderiv ℝ H x (B x)) :=
    (hH.continuous_fderiv one_ne_zero).clm_apply B.continuous
  have hpt : ∀ z, fderiv ℝ H (qmap b z) (B (qmap b z)) =
      ∑ j, ∑ m, ⟪b j, B (b m)⟫ * (z m * fderiv ℝ H (qmap b z) (b j)) := by
    intro z
    have e : B (qmap b z) = ∑ m, z m • B (b m) := by
      rw [qmap, map_sum]
      simp only [map_smul]
    rw [apply_repr b (fderiv ℝ H (qmap b z)) (B (qmap b z))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e, inner_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [real_inner_smul_right]
    ring
  calc ∑ j, ∑ m, ⟪b j, B (b m)⟫ * sM H (b m) (b j)
      = ∑ j, ∑ m, ⟪b j, B (b m)⟫ * ∫ z, z m * fderiv ℝ H (qmap b z) (b j) ∂(gpi (Fin (n + 1))) := by
        simp only [← stein2_q b hH hK]
    _ = ∑ j, ∑ m, ∫ z, ⟪b j, B (b m)⟫ * (z m * fderiv ℝ H (qmap b z) (b j)) ∂(gpi (Fin (n + 1))) := by
        simp only [integral_const_mul]
    _ = ∑ j, ∫ z, ∑ m, ⟪b j, B (b m)⟫ * (z m * fderiv ℝ H (qmap b z) (b j)) ∂(gpi (Fin (n + 1))) :=
        Finset.sum_congr rfl fun j _ => (integral_finsetSum _ fun m _ => (hzd m j).const_mul _).symm
    _ = ∫ z, ∑ j, ∑ m, ⟪b j, B (b m)⟫ * (z m * fderiv ℝ H (qmap b z) (b j)) ∂(gpi (Fin (n + 1))) :=
        (integral_finsetSum _ fun j _ => integrable_finsetSum _ fun m _ => (hzd m j).const_mul _).symm
    _ = ∫ z, fderiv ℝ H (qmap b z) (B (qmap b z)) ∂(gpi (Fin (n + 1))) :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => (hpt z).symm)
    _ = ∫ x, fderiv ℝ H x (B x) ∂(gam (n + 1)) := by
        have h := integral_qmap b hcont
        exact h

/-- **Stein's identity for a vector.** `Σ_j ⟨b_j, v⟩ g_H(b_j) = E H'(Z)(v)`, in coordinates. -/
theorem sum_sV_eq {H : Euc (n + 1) → ℝ} (hH : ContDiff ℝ 1 H) {K : ℝ} (hK : ∀ x, ‖fderiv ℝ H x‖ ≤ K)
    (v : Euc (n + 1)) :
    ∑ j, ⟪b j, v⟫ * sV H (b j) = ∫ z, fderiv ℝ H (qmap b z) v ∂(gpi (Fin (n + 1))) := by
  have hdI : ∀ i, Integrable (fun z => fderiv ℝ H (qmap b z) (b i)) (gpi (Fin (n + 1))) := fun i =>
    integrable_fderiv_qmap b hH hK (b i)
  calc ∑ j, ⟪b j, v⟫ * sV H (b j)
      = ∑ j, ⟪b j, v⟫ * ∫ z, fderiv ℝ H (qmap b z) (b j) ∂(gpi (Fin (n + 1))) := by
        simp only [← stein1_q b hH hK]
    _ = ∑ j, ∫ z, ⟪b j, v⟫ * fderiv ℝ H (qmap b z) (b j) ∂(gpi (Fin (n + 1))) := by
        simp only [integral_const_mul]
    _ = ∫ z, ∑ j, ⟪b j, v⟫ * fderiv ℝ H (qmap b z) (b j) ∂(gpi (Fin (n + 1))) :=
        (integral_finsetSum _ fun j _ => (hdI j).const_mul _).symm
    _ = ∫ z, fderiv ℝ H (qmap b z) v ∂(gpi (Fin (n + 1))) :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => (apply_repr b _ v).symm)

end Stein

/-- A point whose inner products are below the support function of a closed convex nonempty set lies in it. -/
theorem mem_of_inner_le_supportFn {K : Set (Euc (n + 1))} (hK : K.Nonempty) (hKc : Convex ℝ K)
    (hKcl : IsClosed K) {g : Euc (n + 1)} (hg : ∀ v, ⟪g, v⟫ ≤ supportFn K v) : g ∈ K := by
  by_contra hgK
  obtain ⟨f, u, hfK, hfy⟩ := geometric_hahn_banach_closed_point hKc hKcl hgK
  have hvf : ∀ x, ⟪(InnerProductSpace.toDual ℝ (Euc (n + 1))).symm f, x⟫ = f x := fun x =>
    InnerProductSpace.toDual_symm_apply
  have : Nonempty K := hK.to_subtype
  have h1 : supportFn K ((InnerProductSpace.toDual ℝ (Euc (n + 1))).symm f) ≤ u :=
    ciSup_le fun x => by rw [real_inner_comm, hvf]; exact (hfK x x.2).le
  have h2 := hg ((InnerProductSpace.toDual ℝ (Euc (n + 1))).symm f)
  rw [real_inner_comm, hvf] at h2
  linarith

/-! ## The limits along the smoothings -/

section Smooth

variable {K : Set (Euc (n + 1))} (hKne : K.Nonempty) {R : ℝ≥0} (hKR : ∀ y ∈ K, ‖y‖ ≤ R)
  {Hk : ℕ → Euc (n + 1) → ℝ} (hHk2 : ∀ k, ContDiff ℝ 2 (Hk k)) (hHkc : ∀ k, ConvexOn ℝ Set.univ (Hk k))
  (hHkl : ∀ k, LipschitzWith R (Hk k)) (hHkε : ∀ k x, |Hk k x - supportFn K x| ≤ 1 / ((k : ℝ) + 1))
  (b : OrthonormalBasis (Fin (n + 1)) ℝ (Euc (n + 1)))

include hKne hKR hHkl hHkε in
theorem tendsto_sum_sM (B : L (n + 1)) :
    Tendsto (fun k => ∑ j, ∑ m, ⟪b j, B (b m)⟫ * sM (Hk k) (b m) (b j)) atTop
      (𝓝 (∑ j, ∑ m, ⟪b j, B (b m)⟫ * sM (supportFn K) (b m) (b j))) :=
  tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun m _ =>
    (tendsto_sM hHkl (lipschitz_supportFn hKne hKR) hHkε (b m) (b j)).const_mul _

include hKne hKR hHkl hHkε in
theorem tendsto_sum_sV (v : Euc (n + 1)) :
    Tendsto (fun k => ∑ j, ⟪b j, v⟫ * sV (Hk k) (b j)) atTop
      (𝓝 (∑ j, ⟪b j, v⟫ * sV (supportFn K) (b j))) :=
  tendsto_finsetSum _ fun j _ =>
    (tendsto_sV hHkl (lipschitz_supportFn hKne hKR) hHkε (b j)).const_mul _

include hHkε in
theorem tendsto_Hk_apply (x : Euc (n + 1)) : Tendsto (fun k => Hk k x) atTop (𝓝 (supportFn K x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [Real.norm_eq_abs]
  exact hHkε k x

theorem integrable_lip {G : Euc (n + 1) → ℝ} {L : ℝ≥0} (hG : LipschitzWith L G) :
    Integrable G (gam (n + 1)) := by
  have hb : ∀ x : Euc (n + 1), |(fun _ : Euc (n + 1) => (1 : ℝ)) x| ≤ 1 * (1 + ‖x‖) ^ 2 := fun x => by
    simp only [abs_one, one_mul]
    nlinarith [norm_nonneg x]
  simpa only [mul_one] using integrable_lip_mul hG continuous_const hb

include hKne hKR hHk2 hHkc hHkl hHkε in
/-- `E h(Z) - h(0) ≤ Σ_{j,m} ⟨b_j, b_m⟩ M_h(b_m, b_j)`: the first-order convexity `H(0) ≥ H(z) - H'(z)(z)` of the
smoothings, under Stein's identity, and the limit. -/
theorem integral_sub_le_sum_sM :
    ∫ x, supportFn K x ∂(gam (n + 1)) - supportFn K 0 ≤
      ∑ j, ∑ m, ⟪b j, (ContinuousLinearMap.id ℝ (Euc (n + 1))) (b m)⟫ * sM (supportFn K) (b m) (b j) := by
  have hk : ∀ k : ℕ, ∫ x, Hk k x ∂(gam (n + 1)) - Hk k 0 ≤
      ∑ j, ∑ m, ⟪b j, (ContinuousLinearMap.id ℝ (Euc (n + 1))) (b m)⟫ * sM (Hk k) (b m) (b j) := by
    intro k
    have hd : Differentiable ℝ (Hk k) := (hHk2 k).differentiable (by norm_num)
    have hK1 : ∀ x, ‖fderiv ℝ (Hk k) x‖ ≤ R := fun x => norm_fderiv_le_of_lipschitz ℝ (hHkl k)
    rw [sum_sM_eq b ((hHk2 k).of_le (by norm_num)) hK1]
    have hint : Integrable (Hk k) (gam (n + 1)) := integrable_lip (hHkl k)
    have hint2 : Integrable (fun x => fderiv ℝ (Hk k) x ((ContinuousLinearMap.id ℝ (Euc (n + 1))) x))
        (gam (n + 1)) := by
      refine integrable_of_norm_le_poly ((((hHk2 k).continuous_fderiv (by norm_num)).clm_apply
        continuous_id).aestronglyMeasurable) R 1 fun x => ?_
      refine ((fderiv ℝ (Hk k) x).le_opNorm _).trans ?_
      simp only [ContinuousLinearMap.id_apply, pow_one]
      nlinarith [hK1 x, norm_nonneg x, R.coe_nonneg, norm_nonneg (fderiv ℝ (Hk k) x)]
    calc ∫ x, Hk k x ∂(gam (n + 1)) - Hk k 0 = ∫ x, (Hk k x - Hk k 0) ∂(gam (n + 1)) := by
          rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x, fderiv ℝ (Hk k) x ((ContinuousLinearMap.id ℝ (Euc (n + 1))) x) ∂(gam (n + 1)) := by
          refine integral_mono (hint.sub (integrable_const _)) hint2 fun x => ?_
          have h := convex_first_order (hHkc k) hd x 0
          rw [zero_sub, map_neg] at h
          simp only [ContinuousLinearMap.id_apply]
          linarith
  have hT := tendsto_sum_sM hKne hKR hHkl hHkε b (ContinuousLinearMap.id ℝ (Euc (n + 1)))
  have hL : Tendsto (fun k => ∫ x, Hk k x ∂(gam (n + 1)) - Hk k 0) atTop
      (𝓝 (∫ x, supportFn K x ∂(gam (n + 1)) - supportFn K 0)) :=
    (tendsto_integral_unif hHkl (lipschitz_supportFn hKne hKR) hHkε).sub (tendsto_Hk_apply hHkε 0)
  exact le_of_tendsto_of_tendsto' hL hT hk

include hKne hKR hHk2 hHkc hHkl hHkε in
/-- `Σ_{j,m} ⟨b_j, Aᵀ A b_m⟩ M_h(b_m, b_j) ≤ R_E ‖A‖ d^{1/2}` when `‖A (u - c)‖ ≤ R_E` on `K`: Stein's identity
gives `E ⟨A ∇H_k(Z), A Z⟩`, the gradients lie in `K`, and `E ⟨A c, A Z⟩ = 0`. -/
theorem sum_sM_adjoint_le (hKc : Convex ℝ K) (hKcl : IsClosed K) (A : L (n + 1)) (c : Euc (n + 1)) {RE : ℝ}
    (hRE : ∀ u ∈ K, ‖A (u - c)‖ ≤ RE) :
    ∑ j, ∑ m, ⟪b j, (ContinuousLinearMap.adjoint A ∘L A) (b m)⟫ * sM (supportFn K) (b m) (b j) ≤
      RE * ‖A‖ * √((n + 1 : ℕ) : ℝ) := by
  obtain ⟨u0, hu0⟩ := hKne
  have hRE0 : 0 ≤ RE := (norm_nonneg _).trans (hRE u0 hu0)
  have hk : ∀ k : ℕ, ∑ j, ∑ m, ⟪b j, (ContinuousLinearMap.adjoint A ∘L A) (b m)⟫ * sM (Hk k) (b m) (b j) ≤
      RE * ‖A‖ * √((n + 1 : ℕ) : ℝ) := by
    intro k
    have hd : Differentiable ℝ (Hk k) := (hHk2 k).differentiable (by norm_num)
    have hK1 : ∀ x, ‖fderiv ℝ (Hk k) x‖ ≤ R := fun x => norm_fderiv_le_of_lipschitz ℝ (hHkl k)
    rw [sum_sM_eq b ((hHk2 k).of_le (by norm_num)) hK1]
    have hgrad : ∀ x, ⟪gradient (Hk k) x, ContinuousLinearMap.adjoint A (A x)⟫ =
        fderiv ℝ (Hk k) x (ContinuousLinearMap.adjoint A (A x)) := fun x =>
      InnerProductSpace.toDual_symm_apply
    have hpt : ∀ x, fderiv ℝ (Hk k) x ((ContinuousLinearMap.adjoint A ∘L A) x) ≤
        RE * ‖A‖ * ‖x‖ + ⟪x, ContinuousLinearMap.adjoint A (A c)⟫ := by
      intro x
      have hg := gradient_mem ⟨u0, hu0⟩ hKR (hHkc k) hd hKc hKcl (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
        (hHkε k) x
      rw [ContinuousLinearMap.comp_apply, ← hgrad, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right]
      have e : ⟪A (gradient (Hk k) x), A x⟫ = ⟪A (gradient (Hk k) x - c), A x⟫ + ⟪A c, A x⟫ := by
        rw [map_sub, inner_sub_left]
        ring
      rw [e, real_inner_comm (A c) (A x)]
      have h1 : ⟪A (gradient (Hk k) x - c), A x⟫ ≤ RE * ‖A‖ * ‖x‖ := by
        refine (real_inner_le_norm _ _).trans ?_
        calc ‖A (gradient (Hk k) x - c)‖ * ‖A x‖ ≤ RE * (‖A‖ * ‖x‖) :=
              mul_le_mul (hRE _ hg) (A.le_opNorm x) (norm_nonneg _) hRE0
          _ = RE * ‖A‖ * ‖x‖ := by ring
      linarith
    have hcont : Continuous (fun x => fderiv ℝ (Hk k) x ((ContinuousLinearMap.adjoint A ∘L A) x)) :=
      ((hHk2 k).continuous_fderiv (by norm_num)).clm_apply (ContinuousLinearMap.continuous _)
    have hint1 : Integrable (fun x => fderiv ℝ (Hk k) x ((ContinuousLinearMap.adjoint A ∘L A) x))
        (gam (n + 1)) := by
      refine integrable_of_norm_le_poly hcont.aestronglyMeasurable (R * ‖ContinuousLinearMap.adjoint A ∘L A‖) 1
        fun x => ?_
      refine ((fderiv ℝ (Hk k) x).le_opNorm _).trans ?_
      have h2 := (ContinuousLinearMap.adjoint A ∘L A).le_opNorm x
      have h3 := hK1 x
      rw [pow_one]
      calc ‖fderiv ℝ (Hk k) x‖ * ‖(ContinuousLinearMap.adjoint A ∘L A) x‖
          ≤ R * (‖ContinuousLinearMap.adjoint A ∘L A‖ * ‖x‖) :=
            mul_le_mul h3 h2 (norm_nonneg _) R.coe_nonneg
        _ ≤ R * ‖ContinuousLinearMap.adjoint A ∘L A‖ * (1 + ‖x‖) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) (by positivity)
    have hint2 : Integrable (fun x : Euc (n + 1) => RE * ‖A‖ * ‖x‖) (gam (n + 1)) :=
      integrable_of_norm_le_poly (continuous_const.mul continuous_norm).aestronglyMeasurable (RE * ‖A‖) 1
        fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_one]
          exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) (by positivity)
    have hint3 : Integrable (fun x : Euc (n + 1) => ⟪x, ContinuousLinearMap.adjoint A (A c)⟫) (gam (n + 1)) :=
      integrable_of_norm_le_poly (continuous_id.inner continuous_const).aestronglyMeasurable
        ‖ContinuousLinearMap.adjoint A (A c)‖ 1 fun x => by
          rw [Real.norm_eq_abs, pow_one]
          refine (abs_real_inner_le_norm _ _).trans ?_
          nlinarith [norm_nonneg x, norm_nonneg (ContinuousLinearMap.adjoint A (A c))]
    calc ∫ x, fderiv ℝ (Hk k) x ((ContinuousLinearMap.adjoint A ∘L A) x) ∂(gam (n + 1))
        ≤ ∫ x, (RE * ‖A‖ * ‖x‖ + ⟪x, ContinuousLinearMap.adjoint A (A c)⟫) ∂(gam (n + 1)) :=
          integral_mono hint1 (hint2.add hint3) hpt
      _ = RE * ‖A‖ * ∫ x, ‖x‖ ∂(gam (n + 1)) := by
          rw [integral_add hint2 hint3, integral_inner_gam, add_zero, integral_const_mul]
      _ ≤ RE * ‖A‖ * √((n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left integral_norm_le_sqrt (by positivity)
  exact le_of_tendsto' (tendsto_sum_sM ⟨u0, hu0⟩ hKR hHkl hHkε b _) hk

include hKne hKR hHk2 hHkc hHkl hHkε in
/-- `Σ_j ⟨b_j, v⟩ g_h(b_j) ≤ h(v)`: the derivatives of the smoothings are below `h`. -/
theorem sum_sV_le (v : Euc (n + 1)) : ∑ j, ⟪b j, v⟫ * sV (supportFn K) (b j) ≤ supportFn K v := by
  have hk : ∀ k : ℕ, ∑ j, ⟪b j, v⟫ * sV (Hk k) (b j) ≤ supportFn K v := by
    intro k
    have hd : Differentiable ℝ (Hk k) := (hHk2 k).differentiable (by norm_num)
    have hK1 : ∀ x, ‖fderiv ℝ (Hk k) x‖ ≤ R := fun x => norm_fderiv_le_of_lipschitz ℝ (hHkl k)
    rw [sum_sV_eq b ((hHk2 k).of_le (by norm_num)) hK1 v]
    calc ∫ z, fderiv ℝ (Hk k) (qmap b z) v ∂(gpi (Fin (n + 1)))
        ≤ ∫ z, supportFn K v ∂(gpi (Fin (n + 1))) :=
          integral_mono (integrable_fderiv_qmap b ((hHk2 k).of_le (by norm_num)) hK1 v) (integrable_const _)
            fun z => fderiv_le_supportFn hKne hKR (hHkc k) hd (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
              (hHkε k) (qmap b z) v
      _ = supportFn K v := by rw [integral_const, probReal_univ, one_smul]
  exact le_of_tendsto' (tendsto_sum_sV hKne hKR hHkl hHkε b v) hk

end Smooth

/-! ## The same, with the smoothings chosen -/

section Support

variable {K : Set (Euc (n + 1))} (hKne : K.Nonempty) {R : ℝ≥0} (hKR : ∀ y ∈ K, ‖y‖ ≤ R)
  (b : OrthonormalBasis (Fin (n + 1)) ℝ (Euc (n + 1)))
include hKne hKR

theorem exists_smoothing : ∃ Hk : ℕ → Euc (n + 1) → ℝ, (∀ k, ContDiff ℝ 2 (Hk k)) ∧
    (∀ k, ConvexOn ℝ Set.univ (Hk k)) ∧ (∀ k, LipschitzWith R (Hk k)) ∧
    ∀ k x, |Hk k x - supportFn K x| ≤ 1 / ((k : ℝ) + 1) := by
  have hhl : LipschitzWith R (supportFn K) := lipschitz_supportFn hKne hKR
  have hhc : ConvexOn ℝ Set.univ (supportFn K) := convexOn_supportFn hKne hKR
  have hε : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose Hk hHk2 hHkc hHkl _hHkM hHkε using
    fun k : ℕ => BcoDim.Vendor.AdversarialBco.Body.smooth_convex (supportFn K) R hhl hhc _ (hε k)
  exact ⟨Hk, hHk2, hHkc, hHkl, hHkε⟩

/-- **The width is at most the trace of `U`** (minus `h(0)`), in Stein form. -/
theorem width_sub_le_sum_sM :
    ∫ x, supportFn K x ∂(gam (n + 1)) - supportFn K 0 ≤
      ∑ j, ∑ m, ⟪b j, (ContinuousLinearMap.id ℝ (Euc (n + 1))) (b m)⟫ * sM (supportFn K) (b m) (b j) := by
  obtain ⟨Hk, hHk2, hHkc, hHkl, hHkε⟩ := exists_smoothing hKne hKR
  exact integral_sub_le_sum_sM hKne hKR hHk2 hHkc hHkl hHkε b

theorem sum_sM_adjoint_le' (hKc : Convex ℝ K) (hKcl : IsClosed K) (A : L (n + 1)) (c : Euc (n + 1)) {RE : ℝ}
    (hRE : ∀ u ∈ K, ‖A (u - c)‖ ≤ RE) :
    ∑ j, ∑ m, ⟪b j, (ContinuousLinearMap.adjoint A ∘L A) (b m)⟫ * sM (supportFn K) (b m) (b j) ≤
      RE * ‖A‖ * √((n + 1 : ℕ) : ℝ) := by
  obtain ⟨Hk, hHk2, hHkc, hHkl, hHkε⟩ := exists_smoothing hKne hKR
  exact sum_sM_adjoint_le hKne hKR hHk2 hHkc hHkl hHkε b hKc hKcl A c hRE

theorem sum_sV_le' (v : Euc (n + 1)) : ∑ j, ⟪b j, v⟫ * sV (supportFn K) (b j) ≤ supportFn K v := by
  obtain ⟨Hk, hHk2, hHkc, hHkl, hHkε⟩ := exists_smoothing hKne hKR
  exact sum_sV_le hKne hKR hHk2 hHkc hHkl hHkε b v

end Support

end BcoDim.Oct30.Width
