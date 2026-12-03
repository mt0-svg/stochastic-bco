/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.Frame2Sqrt

@[expose] public section

/-!
# A measurable square root of a positive definite operator on `ℝ^d`

The metric `M` of Lemma 7.2 of the paper and `M'` of Lemma 7.6 of the paper are read from the parameter of the
leader, so the point `M^{-1/2} q` played for a query `q` must be measurable jointly in the parameter and `q`.
As in Frame2Sqrt.lean, the root is the square root of the continuous functional calculus of the matrix of the
operator, and its inverse the matrix inverse.

For `T` symmetric with `⟪T y, y⟫ ≥ c |y|²`, `c > 0`:
* `opSqrt_norm_sq`: `|T^{1/2} z|² = ⟪T z, z⟫`;
* `opSqrt_opSqrtInv`, `opSqrtInv_opSqrt`: `T^{1/2}` and `T^{-1/2}` are inverse to each other;
* `measurable_opSqrtInv_apply`: for `T` measurable in a parameter `p`, `(p, q) ↦ T(p)^{-1/2} q` is measurable;
* `rankOne g` (`y ↦ ⟪g, y⟫ g`) and `continuous_rankOne`, for the hinge terms of the metrics.
-/

open MeasureTheory Real Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace BcoDim.Oct30.Count

open Anchor

variable {d : ℕ}

/-- The matrix of an operator on `ℝ^d`. -/
noncomputable def opMat (T : L d) : Matrix (Fin d) (Fin d) ℝ := (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm T

lemma toEuclideanCLM_opMat (T : L d) : toEuclideanCLM (𝕜 := ℝ) (opMat T) = T :=
  StarAlgEquiv.apply_symm_apply _ _

lemma opMat_nonneg {T : L d} (hsym : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (hnn : ∀ y, 0 ≤ ⟪T y, y⟫) : 0 ≤ opMat T := by
  rw [Matrix.nonneg_iff_posSemidef, ← Matrix.isPositive_toEuclideanLin_iff, LinearMap.isPositive_iff,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_opMat]
  refine ⟨fun x y => hsym x y, fun x => ?_⟩
  simp only [ContinuousLinearMap.coe_coe]
  exact hnn x

/-- `T^{1/2}`. -/
noncomputable def opSqrt (T : L d) : L d := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (opMat T))

/-- `T^{-1/2}`. -/
noncomputable def opSqrtInv (T : L d) : L d := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (opMat T))⁻¹

/-- `|T^{1/2} z|² = ⟪T z, z⟫`. -/
theorem opSqrt_norm_sq {T : L d} (hsym : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (hnn : ∀ y, 0 ≤ ⟪T y, y⟫) (z : Euc d) :
    ‖opSqrt T z‖ ^ 2 = ⟪T z, z⟫ := by
  have hsa : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (opMat T))) :=
    (CFC.sqrt_nonneg (opMat T)).isSelfAdjoint.map _
  have hmul : toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (opMat T)) ∘L toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (opMat T)) = T := by
    rw [← ContinuousLinearMap.mul_def, ← map_mul, CFC.sqrt_mul_sqrt_self _ (opMat_nonneg hsym hnn),
      toEuclideanCLM_opMat]
  rw [← real_inner_self_eq_norm_sq, opSqrt, ← ContinuousLinearMap.adjoint_inner_left, hsa.adjoint_eq,
    ← ContinuousLinearMap.comp_apply, hmul]

section Pos

variable {T : L d} (hsym : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) {c : ℝ} (hc : 0 < c) (hpos : ∀ y, c * ‖y‖ ^ 2 ≤ ⟪T y, y⟫)

include hc hpos in
lemma opNonneg (y : Euc d) : 0 ≤ ⟪T y, y⟫ := le_trans (by positivity) (hpos y)

include hsym hc hpos in
lemma isUnit_det_opSqrt : IsUnit (CFC.sqrt (opMat T)).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : opSqrt T (toLp 2 v) = toLp 2 0 := by
    rw [opSqrt, toEuclideanCLM_toLp, hNv]
  have hn := opSqrt_norm_sq hsym (opNonneg hc hpos) (toLp 2 v)
  rw [h1, WithLp.toLp_zero, norm_zero] at hn
  have h2 := hpos (toLp 2 v)
  have hz : ‖(toLp 2 v : Euc d)‖ ^ 2 = 0 := by
    have h3 : c * ‖(toLp 2 v : Euc d)‖ ^ 2 ≤ 0 := by
      have : (0 : ℝ) ^ 2 = 0 := by norm_num
      linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right h3 hc) (sq_nonneg _)
  have h4 : toLp 2 v = toLp 2 0 := by
    rw [WithLp.toLp_zero]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hz)
  exact hv (WithLp.toLp_injective 2 h4)

include hsym hc hpos in
lemma opSqrt_opSqrtInv (q : Euc d) : opSqrt T (opSqrtInv T q) = q := by
  have h : opSqrt T ∘L opSqrtInv T = ContinuousLinearMap.id ℝ (Euc d) := by
    rw [opSqrtInv, opSqrt, ← ContinuousLinearMap.mul_def, ← map_mul,
      Matrix.mul_nonsing_inv _ (isUnit_det_opSqrt hsym hc hpos), map_one]
    rfl
  exact congrArg (fun F : L d => F q) h

include hsym hc hpos in
lemma opSqrtInv_opSqrt (y : Euc d) : opSqrtInv T (opSqrt T y) = y := by
  have h : opSqrtInv T ∘L opSqrt T = ContinuousLinearMap.id ℝ (Euc d) := by
    rw [opSqrtInv, opSqrt, ← ContinuousLinearMap.mul_def, ← map_mul,
      Matrix.nonsing_inv_mul _ (isUnit_det_opSqrt hsym hc hpos), map_one]
    rfl
  exact congrArg (fun F : L d => F y) h

include hsym hc hpos in
/-- `‖q‖² = ⟪T y, y⟫` at `y = T^{-1/2} q`. -/
lemma norm_sq_eq_opSqrtInv (q : Euc d) : ‖q‖ ^ 2 = ⟪T (opSqrtInv T q), opSqrtInv T q⟫ := by
  rw [← opSqrt_norm_sq hsym (opNonneg hc hpos), opSqrt_opSqrtInv hsym hc hpos]

end Pos

/-! ### Measurability in a parameter -/

lemma measurable_opMat {P : Type} [MeasurableSpace P] {T : P → L d} (hT : Measurable T) :
    Measurable fun p => opMat (T p) := by
  have h : Continuous (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm :=
    LinearMap.continuous_of_finiteDimensional (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearMap
  exact h.measurable.comp hT

/-- `(p, q) ↦ T(p)^{-1/2} q`, jointly measurable. -/
lemma measurable_opSqrtInv_apply {P : Type} [MeasurableSpace P] {T : P → L d} (hT : Measurable T) :
    Measurable fun p : P × Euc d => opSqrtInv (T p.1) p.2 := by
  have h1 : Measurable fun p : P => (CFC.sqrt (opMat (T p)))⁻¹ :=
    measurable_matrix_inv.comp (CFC.measurable_sqrt.comp (measurable_opMat hT))
  have h : Measurable fun p : P × Euc d => ((CFC.sqrt (opMat (T p.1)))⁻¹, p.2) :=
    (h1.comp measurable_fst).prodMk measurable_snd
  have h2 := (continuous_toE_apply (d := d)).measurable.comp h
  exact h2

/-! ### The rank-one operators of the hinges -/

/-- `y ↦ ⟪g, y⟫ g`. -/
noncomputable def rankOne (g : Euc d) : L d := (innerSL ℝ g).smulRight g

@[simp] lemma rankOne_apply (g y : Euc d) : rankOne g y = ⟪g, y⟫ • g := by
  simp [rankOne]

lemma inner_rankOne (g y z : Euc d) : ⟪rankOne g y, z⟫ = ⟪g, y⟫ * ⟪g, z⟫ := by
  rw [rankOne_apply, real_inner_smul_left]

lemma continuous_rankOne : Continuous fun g : Euc d => rankOne g := by
  have h : Continuous fun g : Euc d => (StrongDual.smulRightL ℝ (Euc d) (Euc d) (innerSL ℝ g)) :=
    (StrongDual.smulRightL ℝ (Euc d) (Euc d)).continuous.comp (innerSL ℝ).continuous
  exact h.clm_apply continuous_id

end BcoDim.Oct30.Count
