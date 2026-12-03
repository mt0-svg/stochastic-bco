/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
Ported from adversarial-bco, https://github.com/mt0-svg/adversarial-bco, commit 12ea203c8d15d60c1bd81ac7d4e89d227705ea24, file AdversarialBco/Poly/Df2DetTools.lean.
-/
module

public import BcoDim.Vendor.AdversarialBco.Poly.Df2Layer2
public import BcoDim.Vendor.AdversarialBco.Poly.Df2
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Std.Internal.Order.Automation

@[expose] public section

/-!
# DET, generic lemmas

Matrix and convexity lemmas read by the proof of DET (`Df2DetMain.lean`), stated on their own data: the quadratic
form `df2Sq`, the Loewner order through `PosSemidef`, the quadratic potential and its update, the approximate
projection with its Pythagorean defect, the identity of the statistic of the test, the Hessian of a convex `C²`
function, the concavity of `log det`, the lemma of a ball under quadratics with one quadratic, the play inside the body.
-/

open Matrix
open scoped Matrix

namespace BcoDim.Vendor.AdversarialBco.Poly.Layer2

variable {d : ℕ}

/-! ## The quadratic form -/

theorem sq_one (v : Fin d → ℝ) : df2Sq (1 : Matrix (Fin d) (Fin d) ℝ) v = v ⬝ᵥ v := by
  simp [df2Sq]

theorem sq_nonneg_of_psd {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef) (v : Fin d → ℝ) : 0 ≤ df2Sq P v := by
  have := hP.dotProduct_mulVec_nonneg v
  simpa [df2Sq] using this

/-! ## Leaves -/

theorem hess_psd (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) (hc : ConvexOn ℝ Set.univ f)
    (z : EuclideanSpace ℝ (Fin d)) : (df2HessM f z).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsymm : (df2HessM f z).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    dsimp [df2HessM]
    have h_contdiff_at : ContDiffAt ℝ 2 f z := hf.contDiffAt
    have hsymm' : IsSymmSndFDerivAt ℝ f z := by
      have hmin : minSmoothness ℝ 2 ≤ 2 := by
        simp
      exact h_contdiff_at.isSymmSndFDerivAt hmin
    exact hsymm' _ _
  have hnonneg : ∀ v : Fin d → ℝ, 0 ≤ star v ⬝ᵥ ((df2HessM f z) *ᵥ v) := by
    intro v
    have hstar : star v = v := by
      simp
    rw [hstar]
    let x : EuclideanSpace ℝ (Fin d) := ∑ i, v i • (EuclideanSpace.single i 1)
    have h_eq : v ⬝ᵥ ((df2HessM f z) *ᵥ v) = ((fderiv ℝ (fderiv ℝ f) z) x) x := by
      calc
        v ⬝ᵥ ((df2HessM f z) *ᵥ v) = ∑ i, v i * (((df2HessM f z) *ᵥ v) i) := rfl
        _ = ∑ i, v i * (∑ j, (df2HessM f z) i j * v j) := rfl
        _ = ∑ i, ∑ j, v i * ((df2HessM f z) i j * v j) := by
          simp [Finset.mul_sum]
        _ = ∑ i, ∑ j, v i * (df2HessM f z) i j * v j := by
          ring
        _ = ∑ i, ∑ j, v i * ((fderiv ℝ (fderiv ℝ f) z) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) * v j := by
          simp [df2HessM]
        _ = ((fderiv ℝ (fderiv ℝ f) z) (∑ i, v i • EuclideanSpace.single i 1)) (∑ j, v j • EuclideanSpace.single j 1) := by
          simp only [map_sum, _root_.sum_apply, ContinuousLinearMap.map_smul, _root_.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          simp [mul_comm, mul_left_comm]
        _ = ((fderiv ℝ (fderiv ℝ f) z) x) x := rfl
    rw [h_eq]
    set g := fun (t : ℝ) => f (z + t • x) with hg_def
    have h_contdiff_g : ContDiff ℝ 2 g := by
      have h_affine : ContDiff ℝ 2 (fun (t : ℝ) => z + t • x) := by
        have h_linear : ContDiff ℝ 2 (fun (t : ℝ) => t • x) :=
          (contDiff_id.smul_const x)
        exact (contDiff_const.add h_linear)
      exact hf.comp h_affine
    have h_conv_g : ConvexOn ℝ Set.univ g := by
      let φ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
        AffineMap.mk (fun t => z + t • x)
          { toFun := fun t => t • x
            map_add' := by intro a b; simp [add_smul]
            map_smul' := by intro r a; simp [smul_smul] }
          (by intro t u; simp [add_smul, add_comm, add_assoc])
      have h_comp := hc.comp_affineMap φ
      have h_preimage : φ ⁻¹' Set.univ = Set.univ := by simp
      rw [h_preimage] at h_comp
      have h_eq_fun : (f ∘ φ) = g := by
        ext t
        simp [g, φ]
      rw [h_eq_fun] at h_comp
      exact h_comp
    have h_diff_g : Differentiable ℝ g :=
      h_contdiff_g.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    have h_diff_deriv_g : Differentiable ℝ (deriv g) :=
      ContDiff.differentiable_deriv_two h_contdiff_g
    have h_mono : Monotone (deriv g) := by
      have h_mono_on : MonotoneOn (deriv g) Set.univ :=
        h_conv_g.monotoneOn_deriv (fun x hx => h_diff_g.differentiableAt)
      intro a b hle
      exact h_mono_on (Set.mem_univ a) (Set.mem_univ b) hle
    have h_deriv2_nonneg : ∀ t : ℝ, 0 ≤ deriv (deriv g) t := by
      intro t
      exact h_mono.deriv_nonneg
    have h_deriv2_g : deriv (deriv g) 0 = ((fderiv ℝ (fderiv ℝ f) z) x) x := by
      have h_affine_contdiff : ContDiff ℝ 2 (fun (t : ℝ) => z + t • x) := by
        have h_linear : ContDiff ℝ 2 (fun (t : ℝ) => t • x) := (contDiff_id.smul_const x)
        exact (contDiff_const.add h_linear)
      calc
        deriv (deriv g) 0 = iteratedDeriv 2 g 0 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        _ = iteratedDeriv 2 (f ∘ fun (t : ℝ) => z + t • x) 0 := by
          rfl
        _ = ((iteratedFDeriv ℝ 2 f ((fun (t : ℝ) => z + t • x) 0)) fun _ => deriv (fun (t : ℝ) => z + t • x) 0) +
            (fderiv ℝ f ((fun (t : ℝ) => z + t • x) 0)) (iteratedDeriv 2 (fun (t : ℝ) => z + t • x) 0) := by
          rw [iteratedDeriv_vcomp_two (hf.contDiffAt) (h_affine_contdiff.contDiffAt)]
        _ = ((iteratedFDeriv ℝ 2 f z) fun _ => x) + (fderiv ℝ f z) 0 := by
          have h_deriv_affine : deriv (fun (t : ℝ) => z + t • x) 0 = x := by
            let φ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
              { toFun := fun t => z + t • x
                linear := { toFun := fun t => t • x, map_add' := by intro a b; simp [add_smul], map_smul' := by intro r a; simp [smul_smul] }
                map_vadd' := by intro t u; simp [add_smul, add_comm, add_assoc] }
            have h_hasDeriv : HasDerivAt φ (φ.linear 1) 0 := AffineMap.hasDerivAt φ
            have h_linear_one : φ.linear 1 = x := by
              simp [φ]
            rw [h_linear_one] at h_hasDeriv
            exact h_hasDeriv.deriv
          have h_iteratedDeriv_affine : iteratedDeriv 2 (fun (t : ℝ) => z + t • x) 0 = 0 := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
            have h_deriv_eq : deriv (fun (t : ℝ) => z + t • x) = fun _ => x := by
              funext t
              have h_hasDeriv_t : HasDerivAt (fun (s : ℝ) => z + s • x) x t := by
                let φ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
                  { toFun := fun s => z + s • x
                    linear := { toFun := fun s => s • x, map_add' := by intro a b; simp [add_smul], map_smul' := by intro r a; simp [smul_smul] }
                    map_vadd' := by intro s u; simp [add_smul, add_comm, add_assoc] }
                have h := AffineMap.hasDerivAt φ (x := t)
                simpa [φ] using h
              exact h_hasDeriv_t.deriv
            rw [h_deriv_eq]
            simp
          simp [h_deriv_affine, h_iteratedDeriv_affine]
        _ = ((iteratedFDeriv ℝ 2 f z) fun _ => x) := by simp
        _ = ((fderiv ℝ (fderiv ℝ f) z) x) x := by
          rw [iteratedFDeriv_two_apply]
    rw [← h_deriv2_g]
    exact h_deriv2_nonneg 0
  exact And.intro hsymm hnonneg



/-! ## Leaves -/


lemma l2_toLp_eq_sum_single {d : ℕ} (v : Fin d → ℝ) :
    WithLp.toLp 2 v = ∑ i : Fin d, v i • (EuclideanSpace.single i 1) := by
  ext j
  simp [EuclideanSpace.single, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ]


theorem gradM_hessM {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) :
    df2GradM f z ⬝ᵥ v = fderiv ℝ f z (WithLp.toLp 2 v) ∧
      df2Sq (df2HessM f z) v = fderiv ℝ (fderiv ℝ f) z (WithLp.toLp 2 v) (WithLp.toLp 2 v) := by
  have hgrad : df2GradM f z ⬝ᵥ v = fderiv ℝ f z (WithLp.toLp 2 v) := by
    calc
      df2GradM f z ⬝ᵥ v = (∑ i : Fin d, (df2GradM f z) i * v i) := by
        simp [dotProduct]
      _ = (∑ i : Fin d, (fderiv ℝ f z (EuclideanSpace.single i 1)) * v i) := by
        simp [df2GradM]
      _ = (∑ i : Fin d, v i * (fderiv ℝ f z (EuclideanSpace.single i 1))) := by
        simp [mul_comm]
      _ = (∑ i : Fin d, (fderiv ℝ f z) (v i • EuclideanSpace.single i 1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [map_smul, smul_eq_mul]
      _ = (fderiv ℝ f z) (∑ i : Fin d, v i • EuclideanSpace.single i 1) := by
        simp [map_sum]
      _ = fderiv ℝ f z (WithLp.toLp 2 v) := by
        rw [l2_toLp_eq_sum_single v]
  have hhess : df2Sq (df2HessM f z) v = fderiv ℝ (fderiv ℝ f) z (WithLp.toLp 2 v) (WithLp.toLp 2 v) := by
    unfold df2Sq
    rw [dotProduct]
    simp [Matrix.mulVec_apply, df2HessM, dotProduct]
    calc
      (∑ i : Fin d, v i * (∑ j : Fin d, ((fderiv ℝ (fderiv ℝ f) z) (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) * v j))
          = (∑ i : Fin d, ∑ j : Fin d, v i * (((fderiv ℝ (fderiv ℝ f) z) (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) * v j)) := by
        simp [Finset.mul_sum]
      _ = (∑ i : Fin d, ∑ j : Fin d, v i * v j * ((fderiv ℝ (fderiv ℝ f) z) (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)) := by
        simp [mul_assoc, mul_comm]
      _ = (∑ i : Fin d, v i * (∑ j : Fin d, v j * ((fderiv ℝ (fderiv ℝ f) z) (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1))) := by
        simp [Finset.mul_sum, mul_assoc]
      _ = (∑ i : Fin d, v i * ((fderiv ℝ (fderiv ℝ f) z) (EuclideanSpace.single i 1) (∑ j : Fin d, v j • EuclideanSpace.single j 1))) := by
        simp [map_sum, smul_eq_mul]
      _ = (∑ i : Fin d, v i * ((fderiv ℝ (fderiv ℝ f) z) (EuclideanSpace.single i 1) (WithLp.toLp 2 v))) := by
        rw [l2_toLp_eq_sum_single v]
      _ = (∑ i : Fin d, (v i • ((fderiv ℝ (fderiv ℝ f) z) (EuclideanSpace.single i 1))) (WithLp.toLp 2 v)) := by
        simp [smul_eq_mul]
      _ = ((∑ i : Fin d, v i • ((fderiv ℝ (fderiv ℝ f) z) (EuclideanSpace.single i 1))) (WithLp.toLp 2 v)) := by
        rw [_root_.sum_apply]
      _ = ((fderiv ℝ (fderiv ℝ f) z) (∑ i : Fin d, v i • EuclideanSpace.single i 1)) (WithLp.toLp 2 v) := by
        simp [map_sum]
      _ = (fderiv ℝ (fderiv ℝ f) z) (WithLp.toLp 2 v) (WithLp.toLp 2 v) := by
        rw [l2_toLp_eq_sum_single v]
  exact And.intro hgrad hhess

open Set in
theorem taylor_upper {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ 2 f) (μ v : EuclideanSpace ℝ (Fin d)) (M : ℝ)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, fderiv ℝ (fderiv ℝ f) (μ + t • v) v v ≤ M) :
    f (μ + v) ≤ f μ + fderiv ℝ f μ v + M / 2 := by
  set g := fun (t : ℝ) => f (μ + t • v) with hg_def
  set φ := fun (t : ℝ) => μ + t • v with hφ_def
  have hφ_contdiff : ContDiff ℝ 2 φ := by
    have h_const : ContDiff ℝ (2 : ℕ) (fun (_ : ℝ) => μ) := contDiff_const (n := 2)
    have h_id_smul : ContDiff ℝ (2 : ℕ) (fun (t : ℝ) => t • v) :=
      (contDiff_id (n := 2)).smul (contDiff_const (n := 2) (c := v))
    exact h_const.add h_id_smul
  have hg_contdiff : ContDiff ℝ 2 g :=
    hf.comp hφ_contdiff
  have hx_ne : (0 : ℝ) ≠ 1 := by norm_num
  have hg_contdiff_on : ContDiffOn ℝ (1 + 1) g (Set.uIcc (0 : ℝ) 1) :=
    (hg_contdiff.contDiffOn (s := Set.uIcc (0 : ℝ) 1)).of_le (by norm_num)
  rcases taylor_mean_remainder_lagrange_iteratedDeriv hx_ne hg_contdiff_on with ⟨ξ, hξ, h_eq⟩
  -- h_eq: g 1 - taylorWithinEval g 1 (Set.uIcc 0 1) 0 1 = iteratedDeriv 2 g ξ * (1 - 0) ^ 2 / ↑(2).factorial
  have h_taylor_eval : taylorWithinEval g 1 (Set.uIcc (0 : ℝ) 1) 0 1 = g 0 + iteratedDerivWithin 1 g (Set.uIcc (0 : ℝ) 1) 0 := by
    rw [taylor_within_apply]
    simp [Finset.sum_range_succ, iteratedDerivWithin_zero, iteratedDerivWithin_one]
  have h_first_deriv : iteratedDerivWithin 1 g (Set.uIcc (0 : ℝ) 1) 0 = fderiv ℝ f μ v := by
    rw [iteratedDerivWithin_one]
    have h_hasDeriv : HasDerivAt g (fderiv ℝ f μ v) 0 := by
      have h_hasFDeriv : HasFDerivAt f (fderiv ℝ f μ) μ :=
        (hf.differentiable (by norm_num) μ).hasFDerivAt
      have h_φ_deriv : HasDerivAt φ v 0 := by
        have h_const : HasDerivAt (fun (_ : ℝ) => μ) 0 0 := hasDerivAt_const 0 μ
        have h_smul : HasDerivAt (fun (t : ℝ) => t • v) v 0 := by
          have : HasDerivAt (fun (t : ℝ) => t) 1 0 := hasDerivAt_id 0
          simpa using this.smul_const v
        have h_add : HasDerivAt (fun (t : ℝ) => μ + t • v) (0 + v) 0 :=
          HasDerivAt.add h_const h_smul
        simpa [φ, hφ_def, add_zero] using h_add
      have h_eq_pt : μ = φ 0 := by simp [φ, hφ_def]
      have h_comp := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (l := f) (l' := fderiv ℝ f μ)
        (f := φ) (f' := v) (h_eq_pt ▸ h_hasFDeriv) h_φ_deriv
      -- h_comp : HasDerivAt (f ∘ φ) ((fderiv ℝ f μ) v) 0
      -- We need HasDerivAt g (fderiv ℝ f μ v) 0
      -- g = f ∘ φ, and (fderiv ℝ f μ) v = fderiv ℝ f μ v
      have : g = f ∘ φ := by
        ext t; simp [g, hg_def, φ, hφ_def]
      rw [this]
      simpa using h_comp
    have h_hasDerivWithin : HasDerivWithinAt g (fderiv ℝ f μ v) (Set.uIcc (0 : ℝ) 1) 0 :=
      h_hasDeriv.hasDerivWithinAt
    have h_unique_0 : UniqueDiffWithinAt ℝ (Set.uIcc (0 : ℝ) 1) 0 :=
      (uniqueDiffOn_uIcc (by norm_num : (0 : ℝ) ≠ 1)) 0 (by
        simp)
    exact h_hasDerivWithin.derivWithin h_unique_0
  have h_second_deriv : iteratedDeriv 2 g ξ = fderiv ℝ (fderiv ℝ f) (μ + ξ • v) v v := by
    -- iteratedDeriv 2 g ξ = iteratedDeriv 2 (f ∘ φ) ξ
    have h_g_eq : g = f ∘ φ := by
      ext t; simp [g, hg_def, φ, hφ_def]
    rw [h_g_eq]
    have h_formula := iteratedDeriv_vcomp_two (g := f) (f := φ) (x := ξ)
    have hf_contdiff_at : ContDiffAt ℝ 2 f (φ ξ) :=
      hf.contDiffAt (𝕜 := ℝ) (x := φ ξ)
    have hφ_contdiff_at : ContDiffAt ℝ 2 φ ξ :=
      hφ_contdiff.contDiffAt (x := ξ)
    rw [h_formula hf_contdiff_at hφ_contdiff_at]
    have h_deriv_φ_all : ∀ t : ℝ, deriv φ t = v := by
      intro t
      have h_hasDeriv : HasDerivAt φ v t := by
        have h_const : HasDerivAt (fun (_ : ℝ) => μ) 0 t := hasDerivAt_const t μ
        have h_smul : HasDerivAt (fun (s : ℝ) => s • v) v t := by
          have : HasDerivAt (fun (s : ℝ) => s) 1 t := hasDerivAt_id t
          simpa using this.smul_const v
        have h_add : HasDerivAt (fun (s : ℝ) => μ + s • v) (0 + v) t :=
          HasDerivAt.add h_const h_smul
        simpa [φ, hφ_def, add_zero] using h_add
      exact h_hasDeriv.deriv
    have h_iter_deriv2_φ : iteratedDeriv 2 φ ξ = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have h_deriv_const : deriv φ = fun _ => v :=
        funext h_deriv_φ_all
      rw [h_deriv_const]
      simp
    have h_iterFDeriv_term : ((iteratedFDeriv ℝ 2 f (φ ξ)) fun _ => deriv φ ξ) =
        fderiv ℝ (fderiv ℝ f) (μ + ξ • v) v v := by
      rw [h_deriv_φ_all ξ]
      have h_two_apply := iteratedFDeriv_two_apply (𝕜 := ℝ) f (φ ξ) (fun (_ : Fin 2) => v)
      simpa [φ, hφ_def] using h_two_apply
    have h_fderiv_term : (fderiv ℝ f (φ ξ)) (iteratedDeriv 2 φ ξ) = 0 := by
      rw [h_iter_deriv2_φ]
      simp
    rw [h_iterFDeriv_term, h_fderiv_term]
    simp
  have h_bound : fderiv ℝ (fderiv ℝ f) (μ + ξ • v) v v ≤ M := by
    have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) 1 := by
      rcases hξ with ⟨hξ_left, hξ_right⟩
      have h_min : min (0 : ℝ) 1 = 0 := by simp
      have h_max : max (0 : ℝ) 1 = 1 := by simp
      have h_left : (0 : ℝ) < ξ := by simpa [h_min] using hξ_left
      have h_right : ξ < 1 := by simpa [h_max] using hξ_right
      exact ⟨by linarith, by linarith⟩
    exact hM ξ hξ_mem
  rw [h_taylor_eval, h_first_deriv, h_second_deriv] at h_eq
  have h_simp : g 1 - (g 0 + fderiv ℝ f μ v) = (fderiv ℝ (fderiv ℝ f) (μ + ξ • v) v v) / 2 := by
    simpa [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] using h_eq
  have h_nonpos : g 1 - (g 0 + fderiv ℝ f μ v) ≤ M / 2 := by
    linarith
  have hg1 : g 1 = f (μ + v) := by
    simp [g, hg_def]
  have hg0 : g 0 = f μ := by
    simp [g, hg_def]
  rw [hg1, hg0] at h_nonpos
  linarith


end BcoDim.Vendor.AdversarialBco.Poly.Layer2
