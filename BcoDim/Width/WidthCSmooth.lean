/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.SteinFin
public import BcoDim.Width.Hess
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Lemma C.7 of the paper for smooth potentials

For convex `C²` functions `F`, `H` on `E = ℝ^{n+1}` with bounded first and second derivatives, an operator `C`
with singular vectors `q`, `p` (`Cᵀ p_j = s_j q_j`, `0 ≤ s_j ≤ ‖C‖`), a point `a` and a level `ℓ` with
`F(a + Cᵀ ∇H(z)) ≤ ℓ` for every `z`, and every `N ≥ 1` (`widthC_smooth`):

`Σ_{m,j} s_m s_j M_F(q_m, q_j) M_H(p_m, p_j) ≤ 2 N² ‖C‖ (β + 2^{-N} ((‖C‖ L_F)² + L_H²)/2)`,

`β = ℓ - E F + Σ_i (M_F(q_i, q_i) - ⟨q_i, a⟩ g_F(q_i)) - Σ_j s_j g_F(q_j) g_H(p_j)`, where every Gaussian quantity is
in its Stein form: `M_G(u, v) = E[G(X)(⟨X, u⟩⟨X, v⟩ - ⟨u, v⟩)]` (`sM`), `g_G(u) = E[G(X)⟨X, u⟩]` (`sV`).

Proof: the two fields `Y_j(z) = F'(Qz)(Cᵀ p_j)`, `y_j(z) = H'(Pz)(p_j)` in the coordinates `Qz = Σ z_i q_i`,
`Pz = Σ z_i p_i`, the weights `γ_m = s_m/‖C‖`, `corr_markov`; the pointwise bound
`Σ_j Y_j(z) y_j(z') = F'(x)(Cᵀ ∇H(Pz')) ≤ ℓ - F(x) + F'(x)(x - a)` (`x = Qz`, convexity of `F`); the positivity
`Σ_{m,j} s_m s_j F''(q_m, q_j) H''(p_m, p_j) ≥ 0` (`Hess.sum_bilin_nonneg`); Stein's identities to the Stein forms.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace BcoDim.Width.Chaos

variable {n : ℕ}

set_option hygiene false in
local notation "Eₙ" =>EuclideanSpace ℝ (Fin (n + 1))

/-- The Stein form of the mean Hessian: `M_G(u, v) = E[G(X)(⟨X, u⟩⟨X, v⟩ - ⟨u, v⟩)]`, `X` standard Gaussian. -/
noncomputable def sM (G : Eₙ → ℝ) (u v : Eₙ) : ℝ :=
  ∫ x, G x * (⟪x, u⟫ * ⟪x, v⟫ - ⟪u, v⟫) ∂(stdGaussian Eₙ)

/-- The Stein form of the mean gradient: `g_G(u) = E[G(X)⟨X, u⟩]`. -/
noncomputable def sV (G : Eₙ → ℝ) (u : Eₙ) : ℝ := ∫ x, G x * ⟪x, u⟫ ∂(stdGaussian Eₙ)

/-! ## Calculus -/

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order convexity: `F(x) + F'(x)(y - x) ≤ F(y)`. -/
theorem convex_first_order {F : E → ℝ} (hc : ConvexOn ℝ Set.univ F) (hd : Differentiable ℝ F) (x y : E) :
    F x + fderiv ℝ F x (y - x) ≤ F y := by
  set v := y - x with hv
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hφ : HasDerivAt (fun t : ℝ => F (x + t • v)) (fderiv ℝ F (x + (0 : ℝ) • v) v) 0 :=
    (hd _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hline 0)
  rw [zero_smul, add_zero] at hφ
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => F (x + t • v)) := by
    have h := (hc.translate_right x).comp_linearMap (LinearMap.toSpanSingleton ℝ E v)
    simp only [Set.preimage_univ] at h
    exact h
  have h := hconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hφ
  rw [slope_def_field] at h
  simp only [one_smul, zero_smul, add_zero, sub_zero, div_one, hv, add_sub_cancel] at h
  linarith

theorem hasFDerivAt_fderiv_apply {F : E → ℝ} (hF : ContDiff ℝ 2 F) (v x : E) :
    HasFDerivAt (fun y => fderiv ℝ F y v) ((fderiv ℝ (fderiv ℝ F) x).flip v) x := by
  have hd2 : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h := (hd2 x).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  simpa using h

theorem contDiff_fderiv_apply {F : E → ℝ} (hF : ContDiff ℝ 2 F) (v : E) :
    ContDiff ℝ 1 (fun y => fderiv ℝ F y v) :=
  (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem norm_fderiv_fderiv_apply_le {F : E → ℝ} (hF : ContDiff ℝ 2 F) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ M) (v x : E) :
    ‖fderiv ℝ (fun y => fderiv ℝ F y v) x‖ ≤ M * ‖v‖ := by
  rw [(hasFDerivAt_fderiv_apply hF v x).fderiv]
  calc ‖(fderiv ℝ (fderiv ℝ F) x).flip v‖ ≤ ‖(fderiv ℝ (fderiv ℝ F) x).flip‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (fderiv ℝ F) x‖ * ‖v‖ := by rw [ContinuousLinearMap.opNorm_flip]
    _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right (hM x) (norm_nonneg v)

end Calculus

/-! ## Coordinates and Stein's identities in Stein form -/

variable (b : OrthonormalBasis (Fin (n + 1)) ℝ Eₙ)

theorem inner_qmap' (j : Fin (n + 1)) (z : Fin (n + 1) → ℝ) : ⟪qmap b z, b j⟫ = z j := by
  rw [real_inner_comm, inner_qmap]

theorem norm_qmap_sq (z : Fin (n + 1) → ℝ) : ‖qmap b z‖ ^ 2 = ∑ i, z i ^ 2 := by
  calc ‖qmap b z‖ ^ 2 = ⟪qmap b z, qmap b z⟫ := (real_inner_self_eq_norm_sq _).symm
    _ = ∑ i, z i * ⟪b i, qmap b z⟫ := by
        rw [show ⟪qmap b z, qmap b z⟫ = ⟪∑ i, z i • b i, qmap b z⟫ from rfl, sum_inner]
        simp only [real_inner_smul_left]
    _ = ∑ i, z i ^ 2 := Finset.sum_congr rfl fun i _ => by rw [inner_qmap]; ring

theorem apply_qmap (L : Eₙ →L[ℝ] ℝ) (z : Fin (n + 1) → ℝ) : L (qmap b z) = ∑ i, z i * L (b i) := by
  rw [qmap, map_sum]
  simp only [map_smul, smul_eq_mul]

theorem apply_repr (L : Eₙ →L[ℝ] ℝ) (x : Eₙ) : L x = ∑ i, ⟪b i, x⟫ * L (b i) := by
  conv_lhs => rw [← b.sum_repr' x]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

/-- `Σ_j L(b_j)² ≤ ‖L‖²` for a linear form `L` and an orthonormal basis `b`. -/
theorem sum_sq_apply_le (L : Eₙ →L[ℝ] ℝ) : ∑ j, (L (b j)) ^ 2 ≤ ‖L‖ ^ 2 := by
  set c : Fin (n + 1) → ℝ := fun j => L (b j) with hc
  have h1 : L (qmap b c) = ∑ j, c j ^ 2 := by
    rw [qmap, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, hc, sq]
  have h3 : L (qmap b c) ≤ ‖L‖ * ‖qmap b c‖ :=
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact L.le_opNorm _)
  have h4 : ‖qmap b c‖ * ‖qmap b c‖ ≤ ‖L‖ * ‖qmap b c‖ := by
    rw [← sq, norm_qmap_sq, ← h1]; exact h3
  show ∑ j, c j ^ 2 ≤ ‖L‖ ^ 2
  rw [← norm_qmap_sq b c]
  rcases (norm_nonneg (qmap b c)).eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow two_ne_zero]; positivity
  · exact pow_le_pow_left₀ (norm_nonneg _) (le_of_mul_le_mul_right h4 hpos) 2

theorem memLp_coord (i : Fin (n + 1)) : MemLp (fun z : Fin (n + 1) → ℝ => z i) 2 (gpi (Fin (n + 1))) := by
  convert memLp_hpsi (ι := Fin (n + 1)) (Pi.single i 1) using 1
  funext z
  exact (hpsi_single i z).symm

/-- **Stein, first order, in Stein form.** `E G'(Qz)(b_j) = E[G(X)⟨X, b_j⟩]`. -/
theorem stein1_q {G : Eₙ → ℝ} (hG : ContDiff ℝ 1 G) {K : ℝ} (hK : ∀ x, ‖fderiv ℝ G x‖ ≤ K)
    (j : Fin (n + 1)) : ∫ z, fderiv ℝ G (qmap b z) (b j) ∂(gpi (Fin (n + 1))) = sV G (b j) := by
  have hd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hcont : Continuous (fun x : Eₙ => G x * ⟪x, b j⟫) :=
    hG.continuous.mul (continuous_id.inner continuous_const)
  calc ∫ z, fderiv ℝ G (qmap b z) (b j) ∂(gpi (Fin (n + 1)))
      = ∫ z, pd (fun z => G (qmap b z)) j z ∂(gpi (Fin (n + 1))) :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => (pd_comp b hd j z).symm)
    _ = ∫ z, z j * G (qmap b z) ∂(gpi (Fin (n + 1))) := stein1 (reg_comp b hG hK) j
    _ = ∫ z, (fun x : Eₙ => G x * ⟪x, b j⟫) (qmap b z) ∂(gpi (Fin (n + 1))) :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => by
          simp only [inner_qmap' b]; ring)
    _ = sV G (b j) := by have h := integral_qmap b hcont; rw [sV]; exact h

/-- **Stein, second order, in Stein form.** `E[z_m G'(Qz)(b_j)] = M_G(b_m, b_j)`. -/
theorem stein2_q {G : Eₙ → ℝ} (hG : ContDiff ℝ 1 G) {K : ℝ} (hK : ∀ x, ‖fderiv ℝ G x‖ ≤ K)
    (m j : Fin (n + 1)) :
    ∫ z, z m * fderiv ℝ G (qmap b z) (b j) ∂(gpi (Fin (n + 1))) = sM G (b m) (b j) := by
  have hd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hcont : Continuous (fun x : Eₙ => G x * (⟪x, b m⟫ * ⟪x, b j⟫ - ⟪b m, b j⟫)) :=
    hG.continuous.mul (((continuous_id.inner continuous_const).mul
      (continuous_id.inner continuous_const)).sub continuous_const)
  calc ∫ z, z m * fderiv ℝ G (qmap b z) (b j) ∂(gpi (Fin (n + 1)))
      = ∫ z, z m * pd (fun z => G (qmap b z)) j z ∂(gpi (Fin (n + 1))) :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => congrArg (z m * ·) (pd_comp b hd j z).symm)
    _ = ∫ z, (z m * z j - if m = j then 1 else 0) * G (qmap b z) ∂(gpi (Fin (n + 1))) :=
        stein2 (reg_comp b hG hK) m j
    _ = ∫ z, (fun x : Eₙ => G x * (⟪x, b m⟫ * ⟪x, b j⟫ - ⟪b m, b j⟫)) (qmap b z)
          ∂(gpi (Fin (n + 1))) :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => by
          simp only [inner_qmap' b, orthonormal_iff_ite.1 b.orthonormal m j]; ring)
    _ = sM G (b m) (b j) := by have h := integral_qmap b hcont; rw [sM]; exact h

theorem reg_fderiv {F : Eₙ → ℝ} (hF : ContDiff ℝ 2 F) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ M)
    (v : Eₙ) : Reg (fun z => fderiv ℝ F (qmap b z) v) :=
  reg_comp b (contDiff_fderiv_apply hF v) (fun x => norm_fderiv_fderiv_apply_le hF hM v x)

theorem pd_fderiv {F : Eₙ → ℝ} (hF : ContDiff ℝ 2 F) (v : Eₙ) (m : Fin (n + 1)) (z : Fin (n + 1) → ℝ) :
    pd (fun z => fderiv ℝ F (qmap b z) v) m z = fderiv ℝ (fderiv ℝ F) (qmap b z) (b m) v := by
  have hd : Differentiable ℝ (fun y => fderiv ℝ F y v) :=
    (contDiff_fderiv_apply hF v).differentiable one_ne_zero
  calc pd (fun z => fderiv ℝ F (qmap b z) v) m z
      = fderiv ℝ (fun y => fderiv ℝ F y v) (qmap b z) (b m) := pd_comp b hd m z
    _ = fderiv ℝ (fderiv ℝ F) (qmap b z) (b m) v := by
        rw [(hasFDerivAt_fderiv_apply hF v _).fderiv, ContinuousLinearMap.flip_apply]

/-! ## The one-cloud inequality for smooth potentials -/

/-- **Lemma C.7 of the paper for smooth convex potentials**, in Stein forms. -/
theorem widthC_smooth {F H : Eₙ → ℝ} {LF MF LH MH : ℝ}
    (hF : ContDiff ℝ 2 F) (hFc : ConvexOn ℝ Set.univ F) (hF1 : ∀ x, ‖fderiv ℝ F x‖ ≤ LF)
    (hF2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ MF)
    (hH : ContDiff ℝ 2 H) (hHc : ConvexOn ℝ Set.univ H) (hH1 : ∀ x, ‖fderiv ℝ H x‖ ≤ LH)
    (hH2 : ∀ x, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ MH)
    (C : Eₙ →L[ℝ] Eₙ) (a : Eₙ) (ℓ : ℝ)
    (hlev : ∀ z, F (a + ContinuousLinearMap.adjoint C (gradient H z)) ≤ ℓ)
    (q p : OrthonormalBasis (Fin (n + 1)) ℝ Eₙ) (s : Fin (n + 1) → ℝ) (hs0 : ∀ i, 0 ≤ s i)
    (hs1 : ∀ i, s i ≤ ‖C‖) (hCp : ∀ i, ContinuousLinearMap.adjoint C (p i) = s i • q i)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ m, ∑ j, s m * s j * sM F (q m) (q j) * sM H (p m) (p j) ≤
      2 * (N : ℝ) ^ 2 * ‖C‖ * (ℓ - ∫ x, F x ∂(stdGaussian Eₙ) +
        ∑ i, (sM F (q i) (q i) - ⟪q i, a⟫ * sV F (q i)) - ∑ j, s j * sV F (q j) * sV H (p j) +
        (1 / 2) ^ N * (((‖C‖ * LF) ^ 2 + LH ^ 2) / 2)) := by
  classical
  rcases (norm_nonneg C).eq_or_lt with hC0 | hCpos
  · have hs : ∀ i, s i = 0 := fun i => le_antisymm (hC0 ▸ hs1 i) (hs0 i)
    simp [hs, ← hC0]
  have hF1' : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hH1' : ContDiff ℝ 1 H := hH.of_le (by norm_num)
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  set Y : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ :=
    fun j z => fderiv ℝ F (qmap q z) (ContinuousLinearMap.adjoint C (p j)) with hYd
  set y : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun j z => fderiv ℝ H (qmap p z) (p j) with hyd
  set γ : Fin (n + 1) → ℝ := fun i => s i / ‖C‖ with hγd
  have hY : ∀ j, Reg (Y j) := fun j => reg_fderiv q hF hF2 _
  have hy : ∀ j, Reg (y j) := fun j => reg_fderiv p hH hH2 _
  have hγ0 : ∀ i, 0 ≤ γ i := fun i => div_nonneg (hs0 i) hCpos.le
  have hγ1 : ∀ i, γ i ≤ 1 := fun i => (div_le_one hCpos).2 (hs1 i)
  have hYs : ∀ j z, Y j z = s j * fderiv ℝ F (qmap q z) (q j) := fun j z => by
    simp only [hYd, hCp, map_smul, smul_eq_mul]
  -- positivity of the derivative fields
  have hpos : ∀ z z', 0 ≤ ∑ m, γ m * ∑ j, pd (Y j) m z * pd (y j) m z' := by
    intro z z'
    have e : ∑ m, γ m * ∑ j, pd (Y j) m z * pd (y j) m z' = ‖C‖⁻¹ * ∑ m, ∑ j, s m * s j *
        fderiv ℝ (fderiv ℝ F) (qmap q z) (q m) (q j) * fderiv ℝ (fderiv ℝ H) (qmap p z') (p m) (p j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hYd, hyd]
      simp only
      rw [pd_fderiv q hF, pd_fderiv p hH, hCp, map_smul, smul_eq_mul]
      simp only [hγd, div_eq_mul_inv]
      ring
    rw [e]
    exact mul_nonneg (inv_nonneg.2 hCpos.le) (Hess.sum_bilin_nonneg finrank_euclideanSpace_fin _ _
      (fun v => Hess.hess_nonneg hF hFc _ v) (fun v => Hess.hess_nonneg hH hHc _ v)
      (fun u v => Hess.hess_symm hH _ u v) Finset.univ q p s)
  -- the Gaussian coefficients
  have hI1 : ∀ m j, ∫ x, x m * Y j x ∂(gpi (Fin (n + 1))) = s j * sM F (q m) (q j) := by
    intro m j
    rw [← stein2_q q hF1' hF1 m j, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [hYs]; ring)
  have hI2 : ∀ m j, ∫ x, x m * y j x ∂(gpi (Fin (n + 1))) = sM H (p m) (p j) :=
    fun m j => stein2_q p hH1' hH1 m j
  have hE1 : ∀ j, ∫ x, Y j x ∂(gpi (Fin (n + 1))) = s j * sV F (q j) := by
    intro j
    rw [← stein1_q q hF1' hF1 j, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => hYs j x)
  have hE2 : ∀ j, ∫ x, y j x ∂(gpi (Fin (n + 1))) = sV H (p j) := fun j => stein1_q p hH1' hH1 j
  -- the pointwise bound
  have hRq : Reg (fun z => F (qmap q z)) := reg_comp q hF1' hF1
  have hdL : ∀ i, MemLp (fun z => fderiv ℝ F (qmap q z) (q i)) 2 (gpi (Fin (n + 1))) := fun i =>
    MemLp.ae_eq (Filter.Eventually.of_forall fun z => pd_comp q hFd i z) (hRq.memLp_pd i)
  have hpt : ∀ z z', ∑ j, Y j z * y j z' ≤ ℓ - F (qmap q z) +
      ∑ i, (z i * fderiv ℝ F (qmap q z) (q i) - ⟪q i, a⟫ * fderiv ℝ F (qmap q z) (q i)) := by
    intro z z'
    have hgv : ∀ v, ⟪gradient H (qmap p z'), v⟫ = fderiv ℝ H (qmap p z') v := fun v =>
      InnerProductSpace.toDual_symm_apply
    have h1 : ∑ j, Y j z * y j z' =
        fderiv ℝ F (qmap q z) (ContinuousLinearMap.adjoint C (gradient H (qmap p z'))) := by
      conv_rhs => rw [← p.sum_repr' (gradient H (qmap p z'))]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, real_inner_comm, hgv]
      simp only [hYd, hyd]
      ring
    have h2 : ∑ i, (z i * fderiv ℝ F (qmap q z) (q i) - ⟪q i, a⟫ * fderiv ℝ F (qmap q z) (q i)) =
        fderiv ℝ F (qmap q z) (qmap q z - a) := by
      rw [Finset.sum_sub_distrib, map_sub, apply_qmap q, apply_repr q (fderiv ℝ F (qmap q z)) a]
    have hcv := convex_first_order hFc hFd (qmap q z)
      (a + ContinuousLinearMap.adjoint C (gradient H (qmap p z')))
    have hl := hlev (qmap p z')
    have hsplit : fderiv ℝ F (qmap q z) (ContinuousLinearMap.adjoint C (gradient H (qmap p z'))) =
        fderiv ℝ F (qmap q z) (a + ContinuousLinearMap.adjoint C (gradient H (qmap p z')) - qmap q z) +
          fderiv ℝ F (qmap q z) (qmap q z - a) := by
      rw [← map_add]; congr 1; abel
    rw [h1, h2, hsplit]
    linarith
  -- the integral of the bound
  have hGint : Integrable (fun z => F (qmap q z)) (gpi (Fin (n + 1))) := hRq.memLp.integrable one_le_two
  have hA : Integrable (fun z => ℓ - F (qmap q z)) (gpi (Fin (n + 1))) := (integrable_const ℓ).sub hGint
  have hzd : ∀ i, Integrable (fun z => z i * fderiv ℝ F (qmap q z) (q i)) (gpi (Fin (n + 1))) := fun i =>
    (memLp_coord i).integrable_mul (hdL i)
  have hdI : ∀ i, Integrable (fun z => fderiv ℝ F (qmap q z) (q i)) (gpi (Fin (n + 1))) := fun i =>
    (hdL i).integrable one_le_two
  have hsum_int : ∀ i, Integrable (fun z => z i * fderiv ℝ F (qmap q z) (q i) -
      ⟪q i, a⟫ * fderiv ℝ F (qmap q z) (q i)) (gpi (Fin (n + 1))) := fun i =>
    (hzd i).sub ((hdI i).const_mul _)
  have hsumI : Integrable (fun z => ∑ i, (z i * fderiv ℝ F (qmap q z) (q i) -
      ⟪q i, a⟫ * fderiv ℝ F (qmap q z) (q i))) (gpi (Fin (n + 1))) :=
    integrable_finsetSum _ fun i _ => hsum_int i
  have hφint : Integrable (fun z => ℓ - F (qmap q z) + ∑ i, (z i * fderiv ℝ F (qmap q z) (q i) -
      ⟪q i, a⟫ * fderiv ℝ F (qmap q z) (q i))) (gpi (Fin (n + 1))) := hA.add hsumI
  have hφeq : ∫ z, (ℓ - F (qmap q z) + ∑ i, (z i * fderiv ℝ F (qmap q z) (q i) -
      ⟪q i, a⟫ * fderiv ℝ F (qmap q z) (q i))) ∂(gpi (Fin (n + 1))) = ℓ - ∫ x, F x ∂(stdGaussian Eₙ) +
      ∑ i, (sM F (q i) (q i) - ⟪q i, a⟫ * sV F (q i)) := by
    have hFq : ∫ z, F (qmap q z) ∂(gpi (Fin (n + 1))) = ∫ x, F x ∂(stdGaussian Eₙ) :=
      integral_qmap q hF.continuous
    rw [integral_add hA hsumI, integral_sub (integrable_const ℓ) hGint, integral_const, probReal_univ,
      one_smul, integral_finsetSum _ fun i _ => hsum_int i, hFq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sub (hzd i) ((hdI i).const_mul _), integral_const_mul, stein2_q q hF1' hF1 i i,
      stein1_q q hF1' hF1 i]
  -- the tail
  have hYY : ∀ j, Integrable (fun x => Y j x * Y j x) (gpi (Fin (n + 1))) := fun j =>
    (hY j).memLp.integrable_mul (hY j).memLp
  have hyy : ∀ j, Integrable (fun x => y j x * y j x) (gpi (Fin (n + 1))) := fun j =>
    (hy j).memLp.integrable_mul (hy j).memLp
  have hsY : ∑ j, ∫ x, Y j x * Y j x ∂(gpi (Fin (n + 1))) =
      ∫ x, ∑ j, Y j x * Y j x ∂(gpi (Fin (n + 1))) := (integral_finsetSum _ fun j _ => hYY j).symm
  have hsy : ∑ j, ∫ x, y j x * y j x ∂(gpi (Fin (n + 1))) =
      ∫ x, ∑ j, y j x * y j x ∂(gpi (Fin (n + 1))) := (integral_finsetSum _ fun j _ => hyy j).symm
  have hT : ∑ j, (∫ x, Y j x * Y j x ∂(gpi (Fin (n + 1))) + ∫ x, y j x * y j x ∂(gpi (Fin (n + 1)))) / 2 ≤
      ((‖C‖ * LF) ^ 2 + LH ^ 2) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsY, hsy]
    gcongr
    · refine (integral_mono (integrable_finsetSum _ fun j _ => hYY j)
        (integrable_const ((‖C‖ * LF) ^ 2)) fun z => ?_).trans (by simp)
      calc ∑ j, Y j z * Y j z = ∑ j, ((fderiv ℝ F (qmap q z)).comp (ContinuousLinearMap.adjoint C) (p j)) ^ 2 :=
            Finset.sum_congr rfl fun j _ => by simp only [hYd, ContinuousLinearMap.comp_apply]; ring
        _ ≤ ‖(fderiv ℝ F (qmap q z)).comp (ContinuousLinearMap.adjoint C)‖ ^ 2 := sum_sq_apply_le p _
        _ ≤ (‖C‖ * LF) ^ 2 := by
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
            rw [LinearIsometryEquiv.norm_map, mul_comm]
            exact mul_le_mul_of_nonneg_left (hF1 _) (norm_nonneg C)
    · refine (integral_mono (integrable_finsetSum _ fun j _ => hyy j)
        (integrable_const (LH ^ 2)) fun z => ?_).trans (by simp)
      calc ∑ j, y j z * y j z = ∑ j, (fderiv ℝ H (qmap p z) (p j)) ^ 2 :=
            Finset.sum_congr rfl fun j _ => by simp only [hyd]; ring
        _ ≤ ‖fderiv ℝ H (qmap p z)‖ ^ 2 := sum_sq_apply_le p _
        _ ≤ LH ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hH1 _) 2
  -- assembly
  have hM := corr_markov hY hy hγ0 hγ1 hpos hN
  have hcorr := corr_le hφint (1 / 2) (fun i => sq_mul_le_one (by norm_num) (hγ0 i) (hγ1 i))
    (fun j => (hY j).memLp) (fun j => (hy j).memLp) hpt
  rw [hφeq] at hcorr
  simp only [hI1, hI2, hE1, hE2] at hM
  have hL : ∑ m, ∑ j, s m * s j * sM F (q m) (q j) * sM H (p m) (p j) =
      ‖C‖ * ∑ m, γ m * ∑ j, s j * sM F (q m) (q j) * sM H (p m) (p j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hγd]
    field_simp
  have hT' : (1 / 2 : ℝ) ^ N * (∑ j, (∫ x, Y j x * Y j x ∂(gpi (Fin (n + 1))) +
      ∫ x, y j x * y j x ∂(gpi (Fin (n + 1)))) / 2) ≤ (1 / 2) ^ N * (((‖C‖ * LF) ^ 2 + LH ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left hT (by positivity)
  rw [hL, mul_comm (2 * (N : ℝ) ^ 2) ‖C‖, mul_assoc]
  refine mul_le_mul_of_nonneg_left (hM.trans ?_) hCpos.le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

end BcoDim.Width.Chaos
