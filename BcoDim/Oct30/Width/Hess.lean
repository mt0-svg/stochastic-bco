/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The Hessian of a convex function, and a positivity of Schur type

`hess_nonneg`: a convex `C²` function `f` has `f''(x)(v, v) ≥ 0` (the derivative of the convex
`t ↦ f(x + t v)` is nondecreasing). `sum_bilin_nonneg`: for symmetric bilinear forms `a`, `b` with
`a(v, v) ≥ 0` and `b(v, v) ≥ 0`, any vectors `q_m`, `p_m` and weights `c_m`,
`Σ_{m,j} c_m c_j a(q_m, q_j) b(p_m, p_j) ≥ 0` (spectral theorem for the operator of `b`).
-/

open scoped RealInnerProductSpace

namespace BcoDim.Oct30.Width.Hess

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The Hessian of a convex function is positive semidefinite.** -/
theorem hess_nonneg {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hc : ConvexOn ℝ Set.univ f) (x v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hφ : ∀ t, HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f (x + t • v) v) t := fun t =>
    (hd1 _).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hψ : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) v) (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have h := ((hd2 _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hline 0)).clm_apply (hasDerivAt_const (0 : ℝ) v)
    simpa using h
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => f (x + t • v)) := by
    have h := (hc.translate_right x).comp_linearMap (LinearMap.toSpanSingleton ℝ E v)
    simp only [Set.preimage_univ] at h
    exact h
  have hmono : Monotone (deriv fun t : ℝ => f (x + t • v)) := fun a b hab =>
    hconv.monotoneOn_deriv (fun t _ => (hφ t).differentiableAt) (Set.mem_univ a) (Set.mem_univ b) hab
  have heq : deriv (fun t : ℝ => f (x + t • v)) = fun t => fderiv ℝ f (x + t • v) v :=
    funext fun t => (hφ t).deriv
  rw [heq] at hmono
  have h0 := hmono.deriv_nonneg (x := 0)
  rwa [hψ.deriv] at h0

/-- The second derivative of a `C²` function is symmetric. -/
theorem hess_symm {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u :=
  (hf.contDiffAt.isSymmSndFDerivAt (by simp)) u v

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem bilin_sum {ι : Type*} (s : Finset ι) (a : E →L[ℝ] E →L[ℝ] ℝ) (q : ι → E) (x y : ι → ℝ) :
    a (∑ m ∈ s, x m • q m) (∑ j ∈ s, y j • q j) = ∑ m ∈ s, ∑ j ∈ s, x m * y j * a (q m) (q j) := by
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Positivity of Schur type.** -/
theorem sum_bilin_nonneg {n : ℕ} (hn : Module.finrank ℝ E = n) (a b : E →L[ℝ] E →L[ℝ] ℝ)
    (ha : ∀ v, 0 ≤ a v v) (hb : ∀ v, 0 ≤ b v v) (hbs : ∀ u v, b u v = b v u)
    {ι : Type*} (s : Finset ι) (q p : ι → E) (c : ι → ℝ) :
    0 ≤ ∑ m ∈ s, ∑ j ∈ s, c m * c j * a (q m) (q j) * b (p m) (p j) := by
  set T : E →L[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L b
    with hT
  have hTb : ∀ u v, ⟪T u, v⟫ = b u v := fun u v => by
    simp [hT, InnerProductSpace.toDual_symm_apply]
  have hTs : (T : E →ₗ[ℝ] E).IsSymmetric := fun u v => by
    simp only [ContinuousLinearMap.coe_coe]
    rw [hTb, real_inner_comm, hTb, hbs]
  set u := hTs.eigenvectorBasis hn
  set μ := hTs.eigenvalues hn
  have hTu : ∀ k, T (u k) = μ k • u k := fun k => by
    have := hTs.apply_eigenvectorBasis hn k
    simpa only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.coe_coe] using this
  have hμ : ∀ k, 0 ≤ μ k := fun k => by
    have h1 : ⟪T (u k), u k⟫ = μ k := by
      rw [hTu, real_inner_smul_left, real_inner_self_eq_norm_sq, u.orthonormal.1 k, one_pow, mul_one]
    rw [← h1, hTb]; exact hb _
  have hbexp : ∀ m j, b (p m) (p j) = ∑ k, μ k * (⟪p m, u k⟫ * ⟪p j, u k⟫) := fun m j => by
    rw [← hTb, ← u.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ⟪T (p m), u k⟫ = μ k * ⟪p m, u k⟫ := by
      have h := hTs (p m) (u k)
      simp only [ContinuousLinearMap.coe_coe] at h
      rw [h, hTu, real_inner_smul_right]
    rw [this, real_inner_comm (p j)]
    ring
  set w : Fin n → E := fun k => ∑ m ∈ s, (c m * ⟪p m, u k⟫) • q m with hw
  have key : ∑ m ∈ s, ∑ j ∈ s, c m * c j * a (q m) (q j) * b (p m) (p j) = ∑ k, μ k * a (w k) (w k) := by
    calc ∑ m ∈ s, ∑ j ∈ s, c m * c j * a (q m) (q j) * b (p m) (p j)
        = ∑ m ∈ s, ∑ j ∈ s, ∑ k, μ k * (c m * ⟪p m, u k⟫ * (c j * ⟪p j, u k⟫) * a (q m) (q j)) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hbexp, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ m ∈ s, ∑ k, ∑ j ∈ s, μ k * (c m * ⟪p m, u k⟫ * (c j * ⟪p j, u k⟫) * a (q m) (q j)) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ k, ∑ m ∈ s, ∑ j ∈ s, μ k * (c m * ⟪p m, u k⟫ * (c j * ⟪p j, u k⟫) * a (q m) (q j)) :=
          Finset.sum_comm
      _ = ∑ k, μ k * a (w k) (w k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [hw, bilin_sum, Finset.mul_sum]
  rw [key]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hμ k) (ha _)

end BcoDim.Oct30.Width.Hess
