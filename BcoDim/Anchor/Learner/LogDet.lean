/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.Algebra
public import LMLExplore.Analysis.InnerProductSpace.RankOne
public import LMLExplore.Analysis.InnerProductSpace.Positive
public import BcoDim.Width.SandPath

@[expose] public section

/-!
# The trace of the precision steps (Theorem 4.2 of the paper)

Round `r` multiplies the precision by `I + X_r`, `X_r = c_r (W_r W_rᵀ - I)` in whitened coordinates, through the
factor `S_{r+1} = (I + X_r)^{1/2} S_r` (`sqrtFactor`). So `det S` is multiplicative along the run:

* `det(a I + b w wᵀ) = a^d (1 + (b/a) ‖w‖²)` (`det_smul_id_add_rankOne`, the matrix determinant lemma of LMLExplore,
  LeanMachineLearning/LMLExplore commit e2b4c53, `RankOne.lean`), so `(det sqrtFactor)² = (1 - c)^d (1 - c + c‖w‖²)/(1 - c)`
  (`det_sqrtFactor_sq`);
* `(det S_0)² = d^d` (`S_0 = d^{1/2} I`), and `(det S)² = det(Sᵀ S) ≤ (tr(Sᵀ S)/d)^d` (the inequality of the arithmetic
  and geometric means for a positive operator; `det_sq_le_precTrace`);
* so `Σ_{r<T} (log(1 + c_r(‖W_r‖² - 1)) + (d - 1) log(1 - c_r)) ≤ d log(tr P_T/d) - d log d` (`Blk.sum_logDet_le`),
  and with the trace inequality (`lemmaTRStep`), `Σ_{r<T} c_r (‖W_r‖² - d) ≤ d log(tr P_T/d) - d log d +
  Σ_{r<T} c_r² ((‖W_r‖² - 1)² + d - 1)` (`Blk.sum_trace_le`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ}

/-! ## Determinants of the factors -/

/-- `det(a I + b w wᵀ) = a^d (1 + (b/a) ‖w‖²)`. -/
theorem det_smul_id_add_rankOne {a : ℝ} (ha : a ≠ 0) (b : ℝ) (w : Euc d) :
    LinearMap.det ((a • ContinuousLinearMap.id ℝ (Euc d) + b • InnerProductSpace.rankOne ℝ w w : L d) :
      Euc d →ₗ[ℝ] Euc d) = a ^ d * (1 + b / a * ‖w‖ ^ 2) := by
  have e : (a • ContinuousLinearMap.id ℝ (Euc d) + b • InnerProductSpace.rankOne ℝ w w : L d) =
      (a • ContinuousLinearMap.id ℝ (Euc d)) * (1 + InnerProductSpace.rankOne ℝ ((b / a) • w) w) := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h1 : (b • InnerProductSpace.rankOne ℝ w w) x = (b * ⟪w, x⟫) • w := by
      rw [smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
    have h2 : ((a • ContinuousLinearMap.id ℝ (Euc d)) * (1 + InnerProductSpace.rankOne ℝ ((b / a) • w) w)) x =
        a • x + (a * ⟪w, x⟫ * (b / a)) • w := by
      rw [mul_apply_eq_comp, smul_apply, ContinuousLinearMap.id_apply,
        add_apply, one_apply_eq_self, InnerProductSpace.rankOne_apply, smul_add,
        smul_smul, smul_smul]
    rw [add_apply, h1, h2, smul_apply, ContinuousLinearMap.id_apply]
    congr 2
    field_simp
  have hid : ((a • ContinuousLinearMap.id ℝ (Euc d) : L d) : Euc d →ₗ[ℝ] Euc d) = a • LinearMap.id := rfl
  rw [e, ContinuousLinearMap.toLinearMap_mul, map_mul, hid, LinearMap.det_smul, LinearMap.det_id,
    LMLExplore.det_one_add_rankOne, finrank_euclideanSpace_fin, real_inner_smul_right,
    real_inner_self_eq_norm_sq, mul_one]

/-- `det (I + X)^{1/2} = (1 - c)^{d/2} ((1 - c + c‖w‖²)/(1 - c))^{1/2}`. -/
theorem det_sqrtFactor {c : ℝ} (hc : c < 1) (w : Euc d) :
    LinearMap.det ((sqrtFactor c w : L d) : Euc d →ₗ[ℝ] Euc d) =
      √(1 - c) ^ d * (√(1 - c + c * ‖w‖ ^ 2) / √(1 - c)) := by
  have ha : √(1 - c) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  rw [sqrtFactor, det_smul_id_add_rankOne ha]
  congr 1
  by_cases hr : ‖w‖ ^ 2 = 0
  · rw [hr, mul_zero, add_zero, mul_zero, add_zero, div_self ha]
  · have hw : ‖w‖ ≠ 0 := fun h => hr (by rw [h]; ring)
    rw [rankCoef, ite_eq_right hr]
    field_simp
    ring

/-- `(det (I + X)^{1/2})² = (1 - c)^d (1 - c + c‖w‖²)/(1 - c)`. -/
theorem det_sqrtFactor_sq {c : ℝ} {w : Euc d} (h : StepOK c w) :
    LinearMap.det ((sqrtFactor c w : L d) : Euc d →ₗ[ℝ] Euc d) ^ 2 =
      (1 - c) ^ d * ((1 - c + c * ‖w‖ ^ 2) / (1 - c)) := by
  rw [det_sqrtFactor (by linarith [h.1]) w, mul_pow, div_pow, ← pow_mul, mul_comm d 2, pow_mul,
    Real.sq_sqrt h.1.le, Real.sq_sqrt h.2.le]

/-- The determinant of the adjoint, over `ℝ`. -/
theorem det_adjoint_real (f : Euc d →ₗ[ℝ] Euc d) : LinearMap.det (LinearMap.adjoint f) = LinearMap.det f := by
  let b := stdOrthonormalBasis ℝ (Euc d)
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b,
    Matrix.det_conjTranspose, star_trivial]

/-- `tr(Sᵀ S) = tr P` in the standard basis. -/
theorem trace_adjoint_comp_self (S : L d) :
    LinearMap.trace ℝ (Euc d) (((ContinuousLinearMap.adjoint S).comp S : L d) : Euc d →ₗ[ℝ] Euc d) =
      precTrace S := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [precTrace, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- **The arithmetic and geometric means**: `(det S)² = det(Sᵀ S) ≤ (tr P / d)^d`. -/
theorem det_sq_le_precTrace (S : L d) :
    LinearMap.det (S : Euc d →ₗ[ℝ] Euc d) ^ 2 ≤ (precTrace S / d) ^ d := by
  have h := (ContinuousLinearMap.isPositive_adjoint_comp_self S).det_le_trace_div_finrank_pow
  have hdet : LinearMap.det (((ContinuousLinearMap.adjoint S).comp S : L d) : Euc d →ₗ[ℝ] Euc d) =
      LinearMap.det (S : Euc d →ₗ[ℝ] Euc d) ^ 2 := by
    rw [show (((ContinuousLinearMap.adjoint S).comp S : L d) : Euc d →ₗ[ℝ] Euc d) =
        ((ContinuousLinearMap.adjoint S : L d) : Euc d →ₗ[ℝ] Euc d).comp (S : Euc d →ₗ[ℝ] Euc d) from rfl,
      LinearMap.det_comp, ← ContinuousLinearMap.adjoint_toLinearMap,
      det_adjoint_real, sq]
  rw [hdet, trace_adjoint_comp_self, finrank_euclideanSpace_fin] at h
  exact h

/-! ## Along the run -/

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- The coefficient of round `r` of the run, `c_r = κ λ D_r`. -/
noncomputable abbrev cRun (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (r : ℕ) : ℝ :=
  (anchorPar k d n).precCoef (rdD (anchorPar k d n) φ σ r ((anchorPar k d n).run φ σ w z r) (w r) (z r))

omit hb in
theorem run_succ_S (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (r : ℕ) :
    ((anchorPar k d n).run φ σ w z (r + 1)).S =
      (sqrtFactor (cRun φ σ w z r (k := k) (n := n)) (w r)).comp ((anchorPar k d n).run φ σ w z r).S := rfl

theorem stepOK_run (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (r : ℕ) :
    StepOK (cRun φ σ w z r (k := k) (n := n)) (w r) :=
  hb.stepOK r _ _ _

theorem det_run_succ_sq (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (r : ℕ) :
    LinearMap.det ((((anchorPar k d n).run φ σ w z (r + 1)).S : L d) : Euc d →ₗ[ℝ] Euc d) ^ 2 =
      (1 - cRun φ σ w z r (k := k) (n := n)) ^ d *
        ((1 - cRun φ σ w z r (k := k) (n := n) + cRun φ σ w z r (k := k) (n := n) * ‖w r‖ ^ 2) /
          (1 - cRun φ σ w z r (k := k) (n := n))) *
      LinearMap.det ((((anchorPar k d n).run φ σ w z r).S : L d) : Euc d →ₗ[ℝ] Euc d) ^ 2 := by
  rw [run_succ_S, show ((((sqrtFactor (cRun φ σ w z r (k := k) (n := n)) (w r)).comp
      ((anchorPar k d n).run φ σ w z r).S) : L d) : Euc d →ₗ[ℝ] Euc d) =
      ((sqrtFactor (cRun φ σ w z r (k := k) (n := n)) (w r) : L d) : Euc d →ₗ[ℝ] Euc d).comp
        ((((anchorPar k d n).run φ σ w z r).S : L d) : Euc d →ₗ[ℝ] Euc d) from rfl, LinearMap.det_comp, mul_pow,
    det_sqrtFactor_sq (stepOK_run hb φ σ w z r)]

theorem det_init_sq :
    LinearMap.det (((anchorPar k d n).init.S : L d) : Euc d →ₗ[ℝ] Euc d) ^ 2 = (d : ℝ) ^ d := by
  have e : (((anchorPar k d n).init.S : L d) : Euc d →ₗ[ℝ] Euc d) = (√(d : ℝ)) • LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.coe_coe, hb.init_S_apply]
    rfl
  rw [e, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one, ← pow_mul, mul_comm d 2,
    pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- `log (det S_T)² = d log d + Σ_{r<T} (d log(1 - c_r) + log((1 - c_r + c_r‖W_r‖²)/(1 - c_r)))`. -/
theorem log_det_run_sq (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (T : ℕ) :
    0 < LinearMap.det ((((anchorPar k d n).run φ σ w z T).S : L d) : Euc d →ₗ[ℝ] Euc d) ^ 2 ∧
    log (LinearMap.det ((((anchorPar k d n).run φ σ w z T).S : L d) : Euc d →ₗ[ℝ] Euc d) ^ 2) =
      d * log d + ∑ r ∈ range T, (d * log (1 - cRun φ σ w z r (k := k) (n := n)) +
        log ((1 - cRun φ σ w z r (k := k) (n := n) + cRun φ σ w z r (k := k) (n := n) * ‖w r‖ ^ 2) /
          (1 - cRun φ σ w z r (k := k) (n := n)))) := by
  have hd := hb.d_pos
  induction T with
  | zero =>
    rw [range_zero, sum_empty, add_zero]
    show 0 < LinearMap.det (((anchorPar k d n).init.S : L d) : Euc d →ₗ[ℝ] Euc d) ^ 2 ∧
      log (LinearMap.det (((anchorPar k d n).init.S : L d) : Euc d →ₗ[ℝ] Euc d) ^ 2) = d * log d
    rw [det_init_sq hb, log_pow]
    exact ⟨pow_pos hd _, rfl⟩
  | succ T ih =>
    obtain ⟨h0, h1⟩ := ih
    have hs := stepOK_run hb φ σ w z T
    have ha : 0 < (1 - cRun φ σ w z T (k := k) (n := n)) ^ d := pow_pos hs.1 _
    have hq : 0 < (1 - cRun φ σ w z T (k := k) (n := n) + cRun φ σ w z T (k := k) (n := n) * ‖w T‖ ^ 2) /
        (1 - cRun φ σ w z T (k := k) (n := n)) := div_pos hs.2 hs.1
    rw [det_run_succ_sq hb]
    refine ⟨mul_pos (mul_pos ha hq) h0, ?_⟩
    rw [log_mul (mul_pos ha hq).ne' h0.ne', log_mul ha.ne' hq.ne', h1, log_pow, sum_range_succ]
    ring

/-- **The log determinant along the run**:
`Σ_{r<T} (log(1 + c_r(‖W_r‖² - 1)) + (d - 1) log(1 - c_r)) ≤ d log(tr P_T/d) - d log d`. -/
theorem sum_logDet_le (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (T : ℕ) :
    ∑ r ∈ range T, (log (1 + cRun φ σ w z r (k := k) (n := n) * (‖w r‖ ^ 2 - 1)) +
        ((d : ℝ) - 1) * log (1 - cRun φ σ w z r (k := k) (n := n))) ≤
      d * log (precTrace ((anchorPar k d n).run φ σ w z T).S / d) - d * log d := by
  obtain ⟨h0, h1⟩ := log_det_run_sq hb φ σ w z T
  have h2 := det_sq_le_precTrace ((anchorPar k d n).run φ σ w z T).S
  have h3 := log_le_log h0 h2
  rw [h1, log_pow] at h3
  have e : ∀ r ∈ range T, log (1 + cRun φ σ w z r (k := k) (n := n) * (‖w r‖ ^ 2 - 1)) +
      ((d : ℝ) - 1) * log (1 - cRun φ σ w z r (k := k) (n := n)) =
      d * log (1 - cRun φ σ w z r (k := k) (n := n)) +
        log ((1 - cRun φ σ w z r (k := k) (n := n) + cRun φ σ w z r (k := k) (n := n) * ‖w r‖ ^ 2) /
          (1 - cRun φ σ w z r (k := k) (n := n))) := by
    intro r _
    have hs := stepOK_run hb φ σ w z r
    rw [log_div hs.2.ne' hs.1.ne']
    ring_nf
  rw [sum_congr rfl e]
  linarith

/-- **The trace bound**: `Σ_{r<T} c_r (‖W_r‖² - d) ≤ d log(tr P_T/d) - d log d +
Σ_{r<T} c_r² ((‖W_r‖² - 1)² + d - 1)`. -/
theorem sum_trace_le (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (T : ℕ) :
    ∑ r ∈ range T, cRun φ σ w z r (k := k) (n := n) * (‖w r‖ ^ 2 - d) ≤
      d * log (precTrace ((anchorPar k d n).run φ σ w z T).S / d) - d * log d +
        ∑ r ∈ range T, cRun φ σ w z r (k := k) (n := n) ^ 2 * ((‖w r‖ ^ 2 - 1) ^ 2 + ((d : ℝ) - 1)) := by
  have hTR : ∀ r ∈ range T, cRun φ σ w z r (k := k) (n := n) * (‖w r‖ ^ 2 - d) ≤
      (log (1 + cRun φ σ w z r (k := k) (n := n) * (‖w r‖ ^ 2 - 1)) +
        ((d : ℝ) - 1) * log (1 - cRun φ σ w z r (k := k) (n := n))) +
      cRun φ σ w z r (k := k) (n := n) ^ 2 * ((‖w r‖ ^ 2 - 1) ^ 2 + ((d : ℝ) - 1)) := by
    intro r _
    have hc := hb.abs_precCoef_mul_le r ((anchorPar k d n).run φ σ w z r).yprev (w r)
      (φ (((anchorPar k d n).run φ σ w z r).play (w r)) + σ * z r)
    have hy := hb.ybar_le_quarter
    have hcq : |cRun φ σ w z r (k := k) (n := n)| * (1 + ‖w r‖ ^ 2) ≤ 1 / 4 := hc.trans hy
    have hw0 : 0 ≤ ‖w r‖ ^ 2 := sq_nonneg _
    have hc0 : 0 ≤ |cRun φ σ w z r (k := k) (n := n)| := abs_nonneg _
    have h1 : |cRun φ σ w z r (k := k) (n := n)| ≤ 1 / 2 := by nlinarith
    have h2 : |cRun φ σ w z r (k := k) (n := n) * (‖w r‖ ^ 2 - 1)| ≤ 1 / 2 := by
      rw [abs_mul]
      have : |‖w r‖ ^ 2 - 1| ≤ 1 + ‖w r‖ ^ 2 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith [mul_le_mul_of_nonneg_left this hc0]
    have := lemmaTRStep d (cRun φ σ w z r (k := k) (n := n)) (‖w r‖ ^ 2) hb.one_le_d h1 h2
    linarith
  have hsum := sum_le_sum hTR
  rw [sum_add_distrib] at hsum
  have hlog := sum_logDet_le hb φ σ w z T
  linarith

end Blk

end BcoDim.Anchor
