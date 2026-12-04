/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Std.Internal.Order.Automation

@[expose] public section

/-!
# The factors of one step of the learner

The step of `Defs.lean` carries a factor `A` of the covariance and its inverse `S` (`P = Sᵀ S`) and updates them by
the explicit square roots `sqrtFactor c w = (I + c (w wᵀ - I))^{1/2}` and `sqrtInvFactor c w` of a rank-one
perturbation of the identity. This file proves what the square roots are (`sqrtFactor_sqrtFactor_apply`) when
`1 - c > 0` and `1 - c + c ‖w‖² > 0`, and the identities of
one step in whitened coordinates: `S' A' = I`, `‖S' x‖² = ‖S x‖² + c (⟪w, S x⟫² - ‖S x‖²)` and the whitened
displacement `S'(μ' - v) = sqrtFactor c w (S (μ - v) - η D w)`.
-/

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

open BcoDim.Lib.Bandit

namespace BcoDim.Anchor

variable {d : ℕ}

/-! ## Maps of the form `a I + b w wᵀ` -/

/-- `a I + b w wᵀ` applied to `x`. -/
theorem comb_apply (a b : ℝ) (w x : Euc d) :
    (a • ContinuousLinearMap.id ℝ (Euc d) + b • rankOne ℝ w w) x = a • x + (b * ⟪w, x⟫) • w := by
  simp [rankOne_apply, smul_smul]

/-- The product of two maps `a I + b w wᵀ`, pointwise. -/
theorem comb_comb_apply (a b a' b' : ℝ) (w x : Euc d) :
    (a • ContinuousLinearMap.id ℝ (Euc d) + b • rankOne ℝ w w)
        ((a' • ContinuousLinearMap.id ℝ (Euc d) + b' • rankOne ℝ w w) x) =
      (a * a') • x + ((a * b' + a' * b + b * b' * ‖w‖ ^ 2) * ⟪w, x⟫) • w := by
  rw [comb_apply, comb_apply, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [smul_add, smul_smul]
  rw [add_assoc, ← add_smul]
  congr 2
  ring

/-- `a I + b w wᵀ` is self-adjoint. -/
theorem adjoint_comb (a b : ℝ) (w : Euc d) :
    adjoint (a • ContinuousLinearMap.id ℝ (Euc d) + b • rankOne ℝ w w) =
      a • ContinuousLinearMap.id ℝ (Euc d) + b • rankOne ℝ w w := by
  rw [map_add, map_smulₛₗ, map_smulₛₗ, adjoint_rankOne, adjoint_id]
  simp

theorem rankCoef_spec {a q r : ℝ} (hr : r ≠ 0) : a + rankCoef a q r * r = q := by
  simp only [rankCoef, hr, ↓reduceIte]
  field_simp
  ring

/-! ## The square roots -/

/-- The condition under which the square roots of a step are what they say: both eigenvalues of
`I + c (w wᵀ - I)`, `1 - c` and `1 - c + c ‖w‖²`, are positive. -/
def StepOK (c : ℝ) (w : Euc d) : Prop := 0 < 1 - c ∧ 0 < 1 - c + c * ‖w‖ ^ 2

/-- A sufficient condition: `|c| (1 + ‖w‖²) < 1`. -/
theorem stepOK_of_abs_mul_lt {c : ℝ} {w : Euc d} (h : |c| * (1 + ‖w‖ ^ 2) < 1) : StepOK c w := by
  have hw : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  have h3 : c ≤ |c| := le_abs_self c
  have h4 : -|c| ≤ c := neg_abs_le c
  have h5 : 0 ≤ |c| := abs_nonneg c
  constructor
  · nlinarith
  · have h2 : -(|c| * ‖w‖ ^ 2) ≤ c * ‖w‖ ^ 2 := by nlinarith
    nlinarith

theorem sqrtFactor_eq (c : ℝ) (w : Euc d) :
    sqrtFactor c w = √(1 - c) • ContinuousLinearMap.id ℝ (Euc d) +
      rankCoef (√(1 - c)) (√(1 - c + c * ‖w‖ ^ 2)) (‖w‖ ^ 2) • rankOne ℝ w w := rfl

theorem sqrtInvFactor_eq (c : ℝ) (w : Euc d) :
    sqrtInvFactor c w = (1 / √(1 - c)) • ContinuousLinearMap.id ℝ (Euc d) +
      rankCoef (1 / √(1 - c)) (1 / √(1 - c + c * ‖w‖ ^ 2)) (‖w‖ ^ 2) • rankOne ℝ w w := rfl

/-- The coefficient of `w wᵀ` in `(a I + b w wᵀ)(a' I + b' w wᵀ)` when `r = ‖w‖² ≠ 0`, `a + b r = q` and
`a' + b' r = q'`: it is `(q q' - a a')/r`, so the product has eigenvalue `q q'` on `w` and `a a'` on `w^⊥`. -/
theorem comb_coef_eq {a b a' b' q q' r : ℝ} (hr : r ≠ 0) (hb : a + b * r = q) (hb' : a' + b' * r = q') :
    a * b' + a' * b + b * b' * r = (q * q' - a * a') / r := by
  have hb2 : b = (q - a) / r := by field_simp; linarith
  have hb2' : b' = (q' - a') / r := by field_simp; linarith
  subst hb2 hb2'
  field_simp
  ring

theorem sqrtFactor_sqrtFactor_apply {c : ℝ} {w : Euc d} (h : StepOK c w) (x : Euc d) :
    sqrtFactor c w (sqrtFactor c w x) = x + c • (⟪w, x⟫ • w - x) := by
  rw [sqrtFactor_eq, comb_comb_apply]
  have ha : √(1 - c) * √(1 - c) = 1 - c := Real.mul_self_sqrt h.1.le
  by_cases hr : ‖w‖ ^ 2 = 0
  · have hw : w = 0 := by simpa using hr
    subst hw
    rw [ha]; simp only [smul_zero, add_zero]; module
  · have hq : √(1 - c + c * ‖w‖ ^ 2) * √(1 - c + c * ‖w‖ ^ 2) = 1 - c + c * ‖w‖ ^ 2 :=
      Real.mul_self_sqrt h.2.le
    rw [comb_coef_eq hr (rankCoef_spec hr) (rankCoef_spec hr), ha, hq]
    have : (1 - c + c * ‖w‖ ^ 2 - (1 - c)) / ‖w‖ ^ 2 = c := by rw [show 1 - c + c * ‖w‖ ^ 2 - (1 - c) = c * ‖w‖ ^ 2 by ring]; exact mul_div_cancel_right₀ c hr
    rw [this, smul_sub, sub_smul, one_smul, smul_smul]
    abel

theorem sqrtFactor_sqrtInvFactor_apply {c : ℝ} {w : Euc d} (h : StepOK c w) (x : Euc d) :
    sqrtFactor c w (sqrtInvFactor c w x) = x := by
  rw [sqrtInvFactor_eq, sqrtFactor_eq, comb_comb_apply]
  have ha0 : 0 < √(1 - c) := Real.sqrt_pos.mpr h.1
  have hq0 : 0 < √(1 - c + c * ‖w‖ ^ 2) := Real.sqrt_pos.mpr h.2
  have ha : √(1 - c) * (1 / √(1 - c)) = 1 := by field_simp
  by_cases hr : ‖w‖ ^ 2 = 0
  · have hw : w = 0 := by simpa using hr
    subst hw
    simp only [smul_zero, add_zero]; rw [ha, one_smul]
  · rw [comb_coef_eq hr (rankCoef_spec hr) (rankCoef_spec hr), ha]
    have : (√(1 - c + c * ‖w‖ ^ 2) * (1 / √(1 - c + c * ‖w‖ ^ 2)) - 1) / ‖w‖ ^ 2 = 0 := by
      field_simp; ring
    rw [this]
    simp

theorem adjoint_sqrtFactor (c : ℝ) (w : Euc d) : adjoint (sqrtFactor c w) = sqrtFactor c w := by
  rw [sqrtFactor_eq, adjoint_comb]

/-- The squared norm through the square root: `‖(I + X)^{1/2} y‖² = ‖y‖² + c (⟪w, y⟫² - ‖y‖²)`. -/
theorem norm_sqrtFactor_apply_sq {c : ℝ} {w : Euc d} (h : StepOK c w) (y : Euc d) :
    ‖sqrtFactor c w y‖ ^ 2 = ‖y‖ ^ 2 + c * (⟪w, y⟫ ^ 2 - ‖y‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_right, adjoint_sqrtFactor,
    sqrtFactor_sqrtFactor_apply h, inner_add_right, inner_smul_right, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm w y]
  ring

/-! ## One step -/

namespace LGPar

variable (p : LGPar d)

theorem step_mu (t : ℕ) (s : LGState d) (w : Euc d) (y : ℝ) :
    (p.step t s w y).mu = s.mu - (p.eta * p.dtrunc t s.yprev w y) • s.A w := rfl

theorem step_A (t : ℕ) (s : LGState d) (w : Euc d) (y : ℝ) :
    (p.step t s w y).A = s.A.comp (sqrtInvFactor (p.precCoef (p.dtrunc t s.yprev w y)) w) := rfl

theorem step_S (t : ℕ) (s : LGState d) (w : Euc d) (y : ℝ) :
    (p.step t s w y).S = (sqrtFactor (p.precCoef (p.dtrunc t s.yprev w y)) w).comp s.S := rfl

theorem step_yprev (t : ℕ) (s : LGState d) (w : Euc d) (y : ℝ) : (p.step t s w y).yprev = y := rfl

/-- `S A = I` is kept by a step whose square roots are what they say. -/
theorem step_SA {t : ℕ} {s : LGState d} {w : Euc d} {y : ℝ} (hSA : ∀ x, s.S (s.A x) = x)
    (h : StepOK (p.precCoef (p.dtrunc t s.yprev w y)) w) (x : Euc d) :
    (p.step t s w y).S ((p.step t s w y).A x) = x := by
  rw [step_S, step_A]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hSA, sqrtFactor_sqrtInvFactor_apply h]

/-- The precision after a step, as a quadratic form: `‖S' x‖² = ‖S x‖² + c (⟪w, S x⟫² - ‖S x‖²)`. -/
theorem norm_step_S_sq {t : ℕ} {s : LGState d} {w : Euc d} {y : ℝ}
    (h : StepOK (p.precCoef (p.dtrunc t s.yprev w y)) w) (x : Euc d) :
    ‖(p.step t s w y).S x‖ ^ 2 = ‖s.S x‖ ^ 2 +
      p.precCoef (p.dtrunc t s.yprev w y) * (⟪w, s.S x⟫ ^ 2 - ‖s.S x‖ ^ 2) := by
  rw [step_S, ContinuousLinearMap.comp_apply, norm_sqrtFactor_apply_sq h]

/-- The whitened displacement after a step: with `S A = I`,
`S' (μ' - v) = (I + X)^{1/2} (S (μ - v) - η D w)`. -/
theorem step_S_mu_sub {t : ℕ} {s : LGState d} {w : Euc d} {y : ℝ} (hSA : ∀ x, s.S (s.A x) = x) (v : Euc d) :
    (p.step t s w y).S ((p.step t s w y).mu - v) =
      sqrtFactor (p.precCoef (p.dtrunc t s.yprev w y)) w
        (s.S (s.mu - v) - (p.eta * p.dtrunc t s.yprev w y) • w) := by
  rw [step_S, step_mu, ContinuousLinearMap.comp_apply]
  congr 1
  rw [sub_right_comm, map_sub, map_smul, hSA]

/-- **The expansion of the potential** in whitened coordinates: with
`u = S (μ - v)`, `y = u - η D w` and `c` the coefficient of the step,
`Φ'(v) = ½ ‖y‖² + (c/2)(⟪w, y⟫² - ‖y‖²)`. -/
theorem pot_step {t : ℕ} {s : LGState d} {w : Euc d} {y : ℝ} (hSA : ∀ x, s.S (s.A x) = x)
    (h : StepOK (p.precCoef (p.dtrunc t s.yprev w y)) w) (v : Euc d) :
    pot (p.step t s w y) v =
      (‖s.S (s.mu - v) - (p.eta * p.dtrunc t s.yprev w y) • w‖ ^ 2 +
        p.precCoef (p.dtrunc t s.yprev w y) *
          (⟪w, s.S (s.mu - v) - (p.eta * p.dtrunc t s.yprev w y) • w⟫ ^ 2 -
            ‖s.S (s.mu - v) - (p.eta * p.dtrunc t s.yprev w y) • w‖ ^ 2)) / 2 := by
  rw [pot, p.step_S_mu_sub hSA, norm_sqrtFactor_apply_sq h]

end LGPar

/-- The initial factors are inverse to each other. -/
theorem LGPar.init_SA (p : LGPar d) (hs : p.sig1 ≠ 0) (x : Euc d) : p.init.S (p.init.A x) = x := by
  simp [LGPar.init, smul_smul, mul_inv_cancel₀ hs]

end BcoDim.Anchor
