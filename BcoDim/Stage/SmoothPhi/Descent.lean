/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.SmoothPhi.Basic
public import BcoDim.Count.Smooth
public import BcoDim.Stage.Gauss.Shift

@[expose] public section

/-!
# Lemma 4.2 of the paper: the descent bound

The free energy `Φ = -ν log Z` of Count/Defs.lean is `1/γ`-smooth with gradient `-m/γ`, proved without
differentiating under the integral:

* `partitionFn_add`: the shift identity `Z(c + δ) = ∫ e^{⟪δ,x⟫/(νγ) - ‖δ‖²/(2νγ)} w_c(x) N(dx)` (Cameron-Martin for
  `N = N(0, νγ I)`, Stage/Gauss/Shift.lean);
* `freeEnergy_add_le`: `Φ(c + δ) ≤ Φ(c) - ⟪m(c), δ⟫/γ + ‖δ‖²/(2γ)`, by Jensen's inequality for `exp` against the
  weight `w_c` (`integral_mul_exp_ge'`);
* `firstOrder_of_convexOn_of_descent`: a convex function with the descent bound at `g` satisfies both first-order
  inequalities of `FirstOrder` (Count/Smooth.lean); the convex one is the limit `t → 0` of
  `(1 + t) Φ(x) ≤ Φ(x - t(y - x)) + t Φ(y)` combined with the descent bound at `x`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A convex function with the descent bound at `g` satisfies both first-order inequalities. -/
theorem firstOrder_of_convexOn_of_descent {Φ : E → ℝ} {g : E → E} {L : ℝ} (hc : ConvexOn ℝ Set.univ Φ)
    (hd : ∀ x y, Φ y ≤ Φ x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2) : FirstOrder Φ g L where
  descent := hd
  convex x y := by
    have key : ∀ t : ℝ, 0 < t → Φ x + ⟪g x, y - x⟫ ≤ Φ y + t * (L / 2 * ‖y - x‖ ^ 2) := by
      intro t ht
      have h1t : 0 < 1 + t := by linarith
      have hcomb : (1 / (1 + t)) • (x - t • (y - x)) + (t / (1 + t)) • y = x := by
        match_scalars <;> field_simp <;> ring
      have hcv := hc.2 (Set.mem_univ (x - t • (y - x))) (Set.mem_univ y)
        (by positivity : (0 : ℝ) ≤ 1 / (1 + t)) (by positivity : (0 : ℝ) ≤ t / (1 + t)) (by field_simp)
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
      have e1 : 1 / (1 + t) * Φ (x - t • (y - x)) + t / (1 + t) * Φ y =
          (Φ (x - t • (y - x)) + t * Φ y) / (1 + t) := by ring
      rw [e1, le_div_iff₀ h1t] at hcv
      have hdz := hd x (x - t • (y - x))
      have hzx : x - t • (y - x) - x = -(t • (y - x)) := by abel
      rw [hzx, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hdz
      have e2 : L / 2 * (t * ‖y - x‖) ^ 2 = t * (t * (L / 2 * ‖y - x‖ ^ 2)) := by ring
      rw [e2] at hdz
      have h3 : t * (Φ x + ⟪g x, y - x⟫) ≤ t * (Φ y + t * (L / 2 * ‖y - x‖ ^ 2)) := by linarith
      exact le_of_mul_le_mul_left h3 ht
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set K := L / 2 * ‖y - x‖ ^ 2
    have hK1 : 0 < |K| + 1 := by positivity
    have ht : 0 < ε / (|K| + 1) := div_pos hε hK1
    have h := key _ ht
    have hle : ε / (|K| + 1) * K ≤ ε := by
      calc ε / (|K| + 1) * K ≤ ε / (|K| + 1) * (|K| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self K]) ht.le
        _ = ε := div_mul_cancel₀ _ hK1.ne'
    linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace GibbsHyp

variable {fh : E → ℝ} {L ψs ν γ : ℝ} (H : GibbsHyp fh L ψs ν γ)
include H

/-- The shift identity: `Z(c + δ) = ∫ e^{⟪δ,x⟫/(νγ) - ‖δ‖²/(2νγ)} w_c(x) N(dx)`. -/
theorem partitionFn_add (c δ : E) :
    partitionFn fh ν γ (c + δ) =
      ∫ x, Real.exp (⟪δ, x⟫ / (ν * γ) - ‖δ‖ ^ 2 / (2 * (ν * γ))) * Real.exp (-fh (c + x) / ν)
        ∂gaussianScaled (Real.sqrt (ν * γ)) := by
  have h := integral_add_gaussianScaled H.sigma_pos.ne' δ (fun x => Real.exp (-fh (c + x) / ν))
  rw [H.sigma_sq] at h
  simp only [smul_eq_mul] at h
  unfold partitionFn
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [show c + δ + x = c + (x + δ) by abel]

/-- The descent bound of Lemma 4.2 of the paper, by Jensen's inequality: `Φ(c + δ) ≤ Φ(c) - ⟪m(c), δ⟫/γ + ‖δ‖²/(2γ)`. -/
theorem freeEnergy_add_le (c δ : E) :
    freeEnergy fh ν γ (c + δ) ≤
      freeEnergy fh ν γ c - ⟪gibbsMean fh ν γ c, δ⟫ / γ + ‖δ‖ ^ 2 / (2 * γ) := by
  have hν := H.hν
  have hγ := H.hγ
  have hνγ : 0 < ν * γ := mul_pos hν hγ
  have hZ : 0 < partitionFn fh ν γ c := H.partitionFn_pos c
  have hJ := integral_mul_exp_ge' (μ := gaussianScaled (E := E) (Real.sqrt (ν * γ)))
    (w := fun x => Real.exp (-fh (c + x) / ν)) (Y := fun x => ⟪(ν * γ)⁻¹ • δ, x⟫)
    (fun x => (Real.exp_pos _).le) (H.integrable_weight c) (H.integrable_weight_mul_inner c _)
    (H.integrable_weight_mul_exp_inner c _) hZ
  have hZdef : ∫ x, Real.exp (-fh (c + x) / ν) ∂gaussianScaled (E := E) (Real.sqrt (ν * γ)) =
      partitionFn fh ν γ c := rfl
  rw [hZdef, H.integral_weight_mul_inner c, mul_div_cancel_left₀ _ hZ.ne'] at hJ
  set I := ∫ x, Real.exp (-fh (c + x) / ν) * Real.exp ⟪(ν * γ)⁻¹ • δ, x⟫
    ∂gaussianScaled (E := E) (Real.sqrt (ν * γ))
  have hI : 0 < I := lt_of_lt_of_le (mul_pos hZ (Real.exp_pos _)) hJ
  have hlog : Real.log (partitionFn fh ν γ c) + ⟪(ν * γ)⁻¹ • δ, gibbsMean fh ν γ c⟫ ≤ Real.log I := by
    have := Real.log_le_log (mul_pos hZ (Real.exp_pos _)) hJ
    rwa [Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have hZδ : partitionFn fh ν γ (c + δ) = Real.exp (-(‖δ‖ ^ 2 / (2 * (ν * γ)))) * I := by
    rw [H.partitionFn_add c δ, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [real_inner_smul_left]
    rw [sub_eq_add_neg, Real.exp_add, div_eq_mul_inv ⟪δ, x⟫ (ν * γ), mul_comm ⟪δ, x⟫]
    ring
  have hlogZδ : Real.log (partitionFn fh ν γ (c + δ)) = -(‖δ‖ ^ 2 / (2 * (ν * γ))) + Real.log I := by
    rw [hZδ, Real.log_mul (Real.exp_pos _).ne' hI.ne', Real.log_exp]
  have hum : ⟪(ν * γ)⁻¹ • δ, gibbsMean fh ν γ c⟫ = ⟪gibbsMean fh ν γ c, δ⟫ / (ν * γ) := by
    rw [real_inner_smul_left, real_inner_comm (gibbsMean fh ν γ c) δ]
    ring
  rw [hum] at hlog
  have h := mul_le_mul_of_nonneg_left hlog hν.le
  have e1 : ν * (‖δ‖ ^ 2 / (2 * (ν * γ))) = ‖δ‖ ^ 2 / (2 * γ) := by field_simp
  have e2 : ν * (⟪gibbsMean fh ν γ c, δ⟫ / (ν * γ)) = ⟪gibbsMean fh ν γ c, δ⟫ / γ := by field_simp
  rw [mul_add, e2] at h
  unfold freeEnergy
  rw [hlogZδ]
  have e3 : -ν * (-(‖δ‖ ^ 2 / (2 * (ν * γ))) + Real.log I) =
      ν * (‖δ‖ ^ 2 / (2 * (ν * γ))) - ν * Real.log I := by ring
  rw [e3, e1]
  linarith

/-- The quadratic upper bound of Lemma 4.2 of the paper, the descent half of `FirstOrder` at the gradient `-m/γ` and the constant `1/γ`. -/
theorem freeEnergy_descent (x y : E) :
    freeEnergy fh ν γ y ≤ freeEnergy fh ν γ x + ⟪-(1 / γ) • gibbsMean fh ν γ x, y - x⟫ +
      1 / γ / 2 * ‖y - x‖ ^ 2 := by
  have h := H.freeEnergy_add_le x (y - x)
  rw [show x + (y - x) = y by abel] at h
  rw [real_inner_smul_left]
  have e : 1 / γ / 2 * ‖y - x‖ ^ 2 = ‖y - x‖ ^ 2 / (2 * γ) := by ring
  rw [e]
  have e' : -(1 / γ) * ⟪gibbsMean fh ν γ x, y - x⟫ = -(⟪gibbsMean fh ν γ x, y - x⟫ / γ) := by ring
  rw [e']
  linarith

end GibbsHyp

end BcoDim.Stage
