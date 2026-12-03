/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.Frame2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

/-!
# Lemma 4.8 of the paper: a measurable choice of the square root

The second anchor plays `m₁ + T_E(retr w)`, with `T_E = R⁻¹` read from the first frame, computed at random by the
first anchor; the parametric simulation asks this map measurable in the frame. An existence proof picks `R` by choice;
here `R = T^{1/2}` is the square root of the continuous functional calculus of the matrix of
`T = I/18 + S₁ᵀS₁/(2 r_z²)` (`f2Mat`), whose measurability is Mathlib's `CFC.measurable_sqrt`.

* `f2Sqrt S₁ r_z` (`R`) and `f2SqrtInv S₁ r_z` (`R⁻¹`, the matrix inverse), `f2Sqrt_norm_sq`
  (`|R z|² = |z|²/18 + |S₁ z|²/(2 r_z²)`, the hypothesis `hR` of Frame2.lean), `f2SqrtInv_comp`, `f2Sqrt_comp`;
* `f2Equiv S₁ r_z`: the linear equivalence, with `(f2Equiv S₁ r_z).symm = f2SqrtInv S₁ r_z`;
* `measurable_f2SqrtMat`, `measurable_f2SqrtInvMat` (the matrices of `R` and `R⁻¹`, measurable in `S₁`), and
  `measurable_f2SqrtInv_apply` (`R⁻¹ z`, jointly measurable in `(S₁, z)`).
-/

open MeasureTheory Real Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace BcoDim.Oct30.Count

open Anchor

variable {d : ℕ}

lemma f2Op_symm (S1 : L d) (rz : ℝ) (x y : Euc d) : ⟪f2Op S1 rz x, y⟫ = ⟪x, f2Op S1 rz y⟫ := by
  rw [f2Op_inner, ← real_inner_comm x (f2Op S1 rz y), f2Op_inner, real_inner_comm x y,
    real_inner_comm (S1 x) (S1 y)]

/-- The matrix of `T = I/18 + S₁ᵀS₁/(2 r_z²)`. -/
noncomputable def f2Mat (S1 : L d) (rz : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (f2Op S1 rz)

lemma toEuclideanCLM_f2Mat (S1 : L d) (rz : ℝ) : toEuclideanCLM (𝕜 := ℝ) (f2Mat S1 rz) = f2Op S1 rz :=
  StarAlgEquiv.apply_symm_apply _ _

lemma f2Mat_nonneg (S1 : L d) (rz : ℝ) : 0 ≤ f2Mat S1 rz := by
  rw [Matrix.nonneg_iff_posSemidef, ← Matrix.isPositive_toEuclideanLin_iff, LinearMap.isPositive_iff,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_f2Mat]
  refine ⟨fun x y => f2Op_symm S1 rz x y, fun x => ?_⟩
  simp only [ContinuousLinearMap.coe_coe]
  rw [f2Op_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  positivity

/-- `R = T^{1/2}`. -/
noncomputable def f2Sqrt (S1 : L d) (rz : ℝ) : L d := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (f2Mat S1 rz))

/-- `R⁻¹`. -/
noncomputable def f2SqrtInv (S1 : L d) (rz : ℝ) : L d := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (f2Mat S1 rz))⁻¹

/-- `|R z|² = |z|²/18 + |S₁ z|²/(2 r_z²)`. -/
theorem f2Sqrt_norm_sq (S1 : L d) (rz : ℝ) (z : Euc d) :
    ‖f2Sqrt S1 rz z‖ ^ 2 = ‖z‖ ^ 2 / 18 + ‖S1 z‖ ^ 2 / (2 * rz ^ 2) := by
  have hsa : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (f2Mat S1 rz))) :=
    (CFC.sqrt_nonneg (f2Mat S1 rz)).isSelfAdjoint.map _
  have hmul : toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (f2Mat S1 rz)) ∘L toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (f2Mat S1 rz)) =
      f2Op S1 rz := by
    rw [← ContinuousLinearMap.mul_def, ← map_mul, CFC.sqrt_mul_sqrt_self _ (f2Mat_nonneg S1 rz),
      toEuclideanCLM_f2Mat]
  rw [← real_inner_self_eq_norm_sq, f2Sqrt, ← ContinuousLinearMap.adjoint_inner_left, hsa.adjoint_eq,
    ← ContinuousLinearMap.comp_apply, hmul, f2Op_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

lemma isUnit_det_f2Sqrt (S1 : L d) (rz : ℝ) : IsUnit (CFC.sqrt (f2Mat S1 rz)).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : f2Sqrt S1 rz (toLp 2 v) = toLp 2 0 := by
    rw [f2Sqrt, toEuclideanCLM_toLp, hNv]
  have hn := f2Sqrt_norm_sq S1 rz (toLp 2 v)
  rw [h1, WithLp.toLp_zero, norm_zero] at hn
  have h0 : 0 ≤ ‖S1 (toLp 2 v)‖ ^ 2 / (2 * rz ^ 2) := by positivity
  have hz : ‖(toLp 2 v : Euc d)‖ ^ 2 = 0 := by
    have : 0 ≤ ‖(toLp 2 v : Euc d)‖ ^ 2 := by positivity
    linarith
  have h2 : toLp 2 v = toLp 2 0 := by
    rw [WithLp.toLp_zero]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hz)
  exact hv (WithLp.toLp_injective 2 h2)

lemma f2SqrtInv_comp (S1 : L d) (rz : ℝ) : f2SqrtInv S1 rz ∘L f2Sqrt S1 rz = ContinuousLinearMap.id ℝ (Euc d) := by
  rw [f2SqrtInv, f2Sqrt, ← ContinuousLinearMap.mul_def, ← map_mul, Matrix.nonsing_inv_mul _ (isUnit_det_f2Sqrt S1 rz),
    map_one]
  rfl

lemma f2Sqrt_comp (S1 : L d) (rz : ℝ) : f2Sqrt S1 rz ∘L f2SqrtInv S1 rz = ContinuousLinearMap.id ℝ (Euc d) := by
  rw [f2SqrtInv, f2Sqrt, ← ContinuousLinearMap.mul_def, ← map_mul, Matrix.mul_nonsing_inv _ (isUnit_det_f2Sqrt S1 rz),
    map_one]
  rfl

/-- `R` as a linear equivalence, with inverse `f2SqrtInv`. -/
noncomputable def f2Equiv (S1 : L d) (rz : ℝ) : Euc d ≃L[ℝ] Euc d :=
  ContinuousLinearEquiv.ofContinuousLinearMap (f2Sqrt S1 rz) (f2SqrtInv S1 rz) (f2Sqrt_comp S1 rz)
    (f2SqrtInv_comp S1 rz)

@[simp] lemma f2Equiv_apply (S1 : L d) (rz : ℝ) (z : Euc d) : f2Equiv S1 rz z = f2Sqrt S1 rz z := rfl

@[simp] lemma f2Equiv_symm_apply (S1 : L d) (rz : ℝ) (z : Euc d) : (f2Equiv S1 rz).symm z = f2SqrtInv S1 rz z :=
  rfl

/-- The hypothesis `hR` of Frame2.lean for `f2Equiv`. -/
theorem f2Equiv_norm_sq (S1 : L d) (rz : ℝ) (z : Euc d) :
    ‖f2Equiv S1 rz z‖ ^ 2 = ‖z‖ ^ 2 / 18 + ‖S1 z‖ ^ 2 / (2 * rz ^ 2) :=
  f2Sqrt_norm_sq S1 rz z

/-! ### Measurability in the first frame -/

lemma continuous_f2Op (rz : ℝ) : Continuous fun S1 : L d => f2Op S1 rz := by
  have hadj : Continuous fun S1 : L d => ContinuousLinearMap.adjoint S1 :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Euc d) (F := Euc d)).continuous
  have hc : Continuous fun S1 : L d => ContinuousLinearMap.adjoint S1 ∘L S1 := hadj.clm_comp continuous_id
  have hs : Continuous fun S1 : L d => (1 / (2 * rz ^ 2)) • (ContinuousLinearMap.adjoint S1 ∘L S1) :=
    (continuous_const_smul (1 / (2 * rz ^ 2) : ℝ)).comp hc
  show Continuous fun S1 : L d => (1 / 18 : ℝ) • ContinuousLinearMap.id ℝ (Euc d) +
    (1 / (2 * rz ^ 2)) • (ContinuousLinearMap.adjoint S1 ∘L S1)
  exact continuous_const.add hs

lemma continuous_f2Mat (rz : ℝ) : Continuous fun S1 : L d => f2Mat S1 rz := by
  have h : Continuous (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm :=
    LinearMap.continuous_of_finiteDimensional (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearMap
  exact h.comp (continuous_f2Op rz)

lemma measurable_matrix_inv : Measurable fun M : Matrix (Fin d) (Fin d) ℝ => M⁻¹ := by
  have e : (fun M : Matrix (Fin d) (Fin d) ℝ => M⁻¹) = fun M => (M.det)⁻¹ • M.adjugate := by
    funext M
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (measurable_inv.comp (continuous_id.matrix_det).measurable).smul (continuous_id.matrix_adjugate).measurable

lemma measurable_f2SqrtMat (rz : ℝ) : Measurable fun S1 : L d => CFC.sqrt (f2Mat S1 rz) :=
  CFC.measurable_sqrt.comp (continuous_f2Mat rz).measurable

lemma measurable_f2SqrtInvMat (rz : ℝ) : Measurable fun S1 : L d => (CFC.sqrt (f2Mat S1 rz))⁻¹ :=
  measurable_matrix_inv.comp (measurable_f2SqrtMat rz)

/-- `T_E z = R⁻¹ z`, jointly measurable in `(S₁, z)`. -/
lemma continuous_toE_apply :
    Continuous fun q : Matrix (Fin d) (Fin d) ℝ × Euc d => toEuclideanCLM (n := Fin d) (𝕜 := ℝ) q.1 q.2 := by
  have h : Continuous (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) :=
    LinearMap.continuous_of_finiteDimensional (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  exact (h.comp continuous_fst).clm_apply continuous_snd

lemma measurable_f2SqrtInv_apply (rz : ℝ) : Measurable fun p : L d × Euc d => f2SqrtInv p.1 rz p.2 := by
  have h : Measurable fun p : L d × Euc d => ((CFC.sqrt (f2Mat p.1 rz))⁻¹, p.2) :=
    ((measurable_f2SqrtInvMat rz).comp measurable_fst).prodMk measurable_snd
  have h2 := (continuous_toE_apply (d := d)).measurable.comp h
  exact h2

lemma continuous_toE : Continuous (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) :=
  LinearMap.continuous_of_finiteDimensional (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap

/-- `S₁ ↦ R`, measurable. -/
lemma measurable_f2Sqrt (rz : ℝ) : Measurable fun S1 : L d => f2Sqrt S1 rz := by
  have h := (continuous_toE (d := d)).measurable.comp (measurable_f2SqrtMat rz)
  exact h

/-- `S₁ ↦ R⁻¹ = T_E`, measurable. -/
lemma measurable_f2SqrtInv (rz : ℝ) : Measurable fun S1 : L d => f2SqrtInv S1 rz := by
  have h := (continuous_toE (d := d)).measurable.comp (measurable_f2SqrtInvMat rz)
  exact h

/-- The point played by the second anchor for its play `w`: `m₁ + T_E(retr w)`, jointly measurable in the first
frame and in `w`. The compositions are elaborated before they meet the goal: unifying `?g ∘ ?f` with the goal sends
the unifier into the real numbers. -/
lemma measurable_f2Play (rz : ℝ) :
    Measurable fun p : LinkFrame d × Euc d => p.1.1 + f2SqrtInv p.1.2.2 rz (retr p.2) := by
  have h1 : Measurable fun p : LinkFrame d × Euc d => (p.1.2.2, retr p.2) :=
    ((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk
      ((continuous_retr (D := d)).measurable.comp measurable_snd)
  have h2 := (measurable_f2SqrtInv_apply rz).comp h1
  have h3 : Measurable fun p : LinkFrame d × Euc d => p.1.1 := measurable_fst.comp measurable_fst
  have h4 := h3.add h2
  exact h4

end BcoDim.Oct30.Count
