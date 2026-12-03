/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Width.Corr

@[expose] public section

/-!
# Stein's identities in coordinates, and the coordinates of an orthonormal basis

From the raising identity of `ChaosIBP.lean`, for `G` with `Reg G`:
`E ∂_m G = E[Z_m G]` (`stein1`) and `E[Z_m ∂_j G] = E[(Z_m Z_j - δ_{mj}) G]` (`stein2`).

For an orthonormal basis `b` of `ℝ^{n+1}`, `qmap b z = Σ_i z_i b_i` carries `γ^{n+1}` to the standard
Gaussian (`measurePreserving_qmap`), and `G ∘ qmap b` has `Reg` for `G` of class `C¹` with a bounded
derivative (`reg_comp`), with `∂_m (G ∘ qmap b)(z) = G'(qmap b z)(b_m)` (`pd_comp`).
-/

open MeasureTheory ProbabilityTheory Real Polynomial
open scoped RealInnerProductSpace

namespace BcoDim.Oct30.Width.Chaos

variable {n : ℕ}

/-! ## Stein's identities in coordinates -/

theorem hn_zero (x : ℝ) : hn 0 x = 1 := by simp [hn]

theorem hn_one (x : ℝ) : hn 1 x = x := by simp [hn]

theorem hn_two (x : ℝ) : hn 2 x = (x ^ 2 - 1) / √2 := by
  have h2 : hermite 2 = X * X - 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, hermite_succ, hermite_one, derivative_X]
  simp only [hn, h2, map_sub, map_mul, aeval_X, map_one, Nat.factorial_two, Nat.cast_ofNat]
  ring

theorem hpsi_two (m : Fin (n + 1)) (z : Fin (n + 1) → ℝ) :
    hpsi (Pi.single m 1 + Pi.single m 1) z = (z m ^ 2 - 1) / √2 := by
  unfold hpsi
  rw [Finset.prod_eq_single m (fun i _ hi => by simp [Pi.single_eq_of_ne hi, hn_zero]) (by simp)]
  simp only [Pi.add_apply, Pi.single_eq_same]
  exact hn_two _

theorem hpsi_pair {m j : Fin (n + 1)} (hmj : m ≠ j) (z : Fin (n + 1) → ℝ) :
    hpsi (Pi.single m 1 + Pi.single j 1) z = z m * z j := by
  unfold hpsi
  rw [Finset.prod_eq_mul m j hmj (fun c _ hc => by
      simp [Pi.single_eq_of_ne hc.1, Pi.single_eq_of_ne hc.2, hn_zero]) (by simp) (by simp)]
  simp [Pi.single_eq_of_ne hmj, Pi.single_eq_of_ne (Ne.symm hmj), hn_one]

/-- **Stein, first order.** `E ∂_m G = E[Z_m G]`. -/
theorem stein1 {G : (Fin (n + 1) → ℝ) → ℝ} (hG : Reg G) (m : Fin (n + 1)) :
    ∫ z, pd G m z ∂(gpi (Fin (n + 1))) = ∫ z, z m * G z ∂(gpi (Fin (n + 1))) := by
  have h := hG.hcoef_pd m 0
  rw [hcoef_zero, zero_add, hcoef_single, Pi.zero_apply, Nat.cast_zero, zero_add, Real.sqrt_one,
    one_mul] at h
  exact h

/-- **Stein, second order.** `E[Z_m ∂_j G] = E[(Z_m Z_j - δ_{mj}) G]`. -/
theorem stein2 {G : (Fin (n + 1) → ℝ) → ℝ} (hG : Reg G) (m j : Fin (n + 1)) :
    ∫ z, z m * pd G j z ∂(gpi (Fin (n + 1))) =
      ∫ z, (z m * z j - if m = j then 1 else 0) * G z ∂(gpi (Fin (n + 1))) := by
  have h := hG.hcoef_pd j (Pi.single m 1)
  rw [hcoef_single] at h
  rw [h, hcoef]
  by_cases hmj : m = j
  · subst hmj
    have hs : ((Pi.single m 1 : Fin (n + 1) → ℕ) m : ℝ) + 1 = 2 := by
      rw [Pi.single_eq_same]; norm_num
    rw [hs, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hpsi_two, ↓reduceIte]
    have h2 : √(2 : ℝ) ≠ 0 := by positivity
    have e : √(2 : ℝ) * ((z m ^ 2 - 1) / √2 * G z) = (z m ^ 2 - 1) * G z := by field_simp
    rw [e]
    ring
  · have hs : ((Pi.single m 1 : Fin (n + 1) → ℕ) j : ℝ) + 1 = 1 := by
      rw [Pi.single_eq_of_ne (Ne.symm hmj)]; norm_num
    rw [hs, Real.sqrt_one, one_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hpsi_pair hmj, hmj, ↓reduceIte, sub_zero]

/-! ## The coordinates of an orthonormal basis -/

/-- `z ↦ Σ_i z_i b_i`. -/
noncomputable def qmap (b : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (z : Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ∑ i, z i • b i

/-- `qmap b` as a continuous linear map. -/
noncomputable def qmapL (b : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :
    (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (b i)

variable (b : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))))

theorem qmapL_apply (z : Fin (n + 1) → ℝ) : qmapL b z = qmap b z := by
  simp [qmapL, qmap]

theorem qmap_eq : qmap b = ⇑(qmapL b) := funext fun z => (qmapL_apply b z).symm

theorem qmapL_single (m : Fin (n + 1)) : qmapL b (Pi.single m 1) = b m := by
  rw [qmapL_apply, qmap, Finset.sum_eq_single m (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
  simp

theorem inner_qmap (j : Fin (n + 1)) (z : Fin (n + 1) → ℝ) : ⟪b j, qmap b z⟫ = z j := by
  rw [qmap, inner_sum, Finset.sum_eq_single j]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j]; simp
  · intro i _ hij
    rw [real_inner_smul_right, b.orthonormal.2 (Ne.symm hij), mul_zero]
  · simp

theorem norm_qmap_le (z : Fin (n + 1) → ℝ) : ‖qmap b z‖ ≤ ∑ i, |z i| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]

theorem continuous_qmap : Continuous (qmap b) := by
  rw [qmap_eq]; exact (qmapL b).continuous

theorem measurePreserving_qmap :
    MeasurePreserving (qmap b) (gpi (Fin (n + 1))) (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) :=
  ⟨(continuous_qmap b).measurable, (stdGaussian_eq_map_pi_orthonormalBasis b).symm⟩

/-- Transfer of an integral through the coordinates. -/
theorem integral_qmap {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : Continuous g) :
    ∫ z, g (qmap b z) ∂(gpi (Fin (n + 1))) = ∫ x, g x ∂(stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) := by
  rw [← (measurePreserving_qmap b).map_eq,
    integral_map (continuous_qmap b).aemeasurable hg.aestronglyMeasurable]

theorem pd_comp {G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hG : Differentiable ℝ G) (m : Fin (n + 1))
    (z : Fin (n + 1) → ℝ) : pd (fun z => G (qmap b z)) m z = fderiv ℝ G (qmap b z) (b m) := by
  have hq : HasFDerivAt (qmap b) (qmapL b) z := by rw [qmap_eq]; exact (qmapL b).hasFDerivAt
  have h : HasFDerivAt (fun z => G (qmap b z)) ((fderiv ℝ G (qmap b z)).comp (qmapL b)) z :=
    (hG (qmap b z)).hasFDerivAt.comp z hq
  rw [pd, h.fderiv, ContinuousLinearMap.comp_apply, qmapL_single]

/-- **`Reg` through the coordinates.** -/
theorem reg_comp {G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hG : ContDiff ℝ 1 G) {K : ℝ}
    (hK : ∀ x, ‖fderiv ℝ G x‖ ≤ K) : Reg (fun z => G (qmap b z)) := by
  have hd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hfc : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  refine ⟨hd.comp (by rw [qmap_eq]; exact (qmapL b).differentiable), fun m => ?_, ?_, ?_⟩
  · have e : pd (fun z => G (qmap b z)) m = fun z => fderiv ℝ G (qmap b z) (b m) :=
      funext fun z => pd_comp b hd m z
    rw [e]
    exact (hfc.comp (continuous_qmap b)).clm_apply continuous_const
  · refine ⟨|G 0|, K, fun z => ?_⟩
    have h1 : ‖G (qmap b z) - G 0‖ ≤ K * ‖qmap b z - 0‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd x) (fun x _ => hK x)
        (Set.mem_univ _) (Set.mem_univ _)
    rw [sub_zero, Real.norm_eq_abs] at h1
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
    have h2 := mul_le_mul_of_nonneg_left (norm_qmap_le b z) hK0
    have h3 : |G (qmap b z)| ≤ |G 0| + |G (qmap b z) - G 0| := by
      have := abs_add_le (G 0) (G (qmap b z) - G 0)
      rwa [add_sub_cancel] at this
    linarith
  · refine ⟨K, fun m z => ?_⟩
    rw [pd_comp b hd m z]
    calc |fderiv ℝ G (qmap b z) (b m)| = ‖fderiv ℝ G (qmap b z) (b m)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ G (qmap b z)‖ * ‖b m‖ := (fderiv ℝ G (qmap b z)).le_opNorm _
      _ ≤ K := by rw [b.orthonormal.1 m, mul_one]; exact hK _

end BcoDim.Oct30.Width.Chaos
