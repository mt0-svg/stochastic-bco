/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Read
public import BcoDim.Solve.OracleGrad
public import BcoDim.Count.SmoothedFacts

/-!
# The kernel of the solve: continuous, convex, with gradient `psGM`

Under (S2) the frame oracle `φ` is convex and Lipschitz (with constant `(5/2)‖L‖`), so its Gaussian smoothing
`F_{1/2}` is continuous, and the antithetic oracle's mean `∇F_{1/2} = steinGrad φ (1/2)` is a gradient of the convex
`F_{1/2}` (`BcoDim.Solve.oracleAnti_grad` at `q₀ = 0`, `A = T = R • id`, `2sc = 1/h`). Hence the kernel
`M(w) = (F_{1/2}(R w) - f_ref)/h` is continuous and `M(w) + ⟪(R/h) ∇F_{1/2}(R w), w' - w⟫ ≤ M(w')`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [BorelSpace E] in
/-- The frame oracle is Lipschitz with constant `(5/2)‖L‖`. -/
theorem psKernel_lip {P : PSParams} {φ : E → ℝ} {b : E → ENNReal} {fs : ℝ} {i : PSIn E F}
    (hH : PSHyp P φ b fs i) (x y : E) : |φ x - φ y| ≤ 5 / 2 * ‖i.2.1‖ * ‖x - y‖ := by
  have h1 := hH.lip x y
  have h2 := i.2.1.le_opNorm (x - y)
  nlinarith

/-- The kernel is continuous. -/
theorem psM_continuous {P : PSParams} {φ : E → ℝ} {b : E → ENNReal} {fs : ℝ} {i : PSIn E F}
    (hH : PSHyp P φ b fs i) : Continuous (psM P φ i.2.2.1) := by
  have hL : 0 ≤ 5 / 2 * ‖i.2.1‖ := by positivity
  have hF : Continuous (Count.smoothed φ (1 / 2)) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨5 / 2 * ‖i.2.1‖, hL⟩) fun x y => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    exact Count.smoothed_lip hL (psKernel_lip hH) (1 / 2) x y
  unfold psM
  fun_prop

/-- The first-order convexity inequality of the kernel with the gradient `psGM`. -/
theorem psM_grad {P : PSParams} {φ : E → ℝ} {b : E → ENNReal} {fs : ℝ} {i : PSIn E F}
    (hP : P.Valid) (hH : PSHyp P φ b fs i) (w w' : E) :
    psM P φ i.2.2.1 w + ⟪psGM P φ w, w' - w⟫ ≤ psM P φ i.2.2.1 w' := by
  have hh := hP.h_pos
  have hL : 0 ≤ 5 / 2 * ‖i.2.1‖ := by positivity
  have hA : ∀ u v : E, ⟪(P.R • ContinuousLinearMap.id ℝ E) u, v⟫ = ⟪u, (P.R • ContinuousLinearMap.id ℝ E) v⟫ := by
    intro u v
    simp [real_inner_smul_left, real_inner_smul_right]
  have h := Solve.oracleAnti_grad E E φ 0 (P.R • ContinuousLinearMap.id ℝ E) (P.R • ContinuousLinearMap.id ℝ E)
    (1 / 2) (1 / P.h) (5 / 2 * ‖i.2.1‖) (by norm_num) (by positivity) hL (psKernel_lip hH) hH.convex hA w w'
  simp only [smul_apply, ContinuousLinearMap.id_apply, zero_add] at h
  have e1 : 2 * (1 / 2 : ℝ) * (1 / P.h) = 1 / P.h := by ring
  rw [e1] at h
  unfold psM psGM
  rw [inner_smul_left] at h
  simp only [conj_trivial] at h
  rw [real_inner_smul_left]
  rw [real_inner_smul_left] at h
  have e2 : (Count.smoothed φ (1 / 2) (P.R • w) - i.2.2.1) / P.h +
      P.R / P.h * ⟪Stage.steinGrad φ (1 / 2) (P.R • w), w' - w⟫ =
      1 / P.h * Count.smoothed φ (1 / 2) (P.R • w) +
        1 / P.h * (P.R * ⟪Stage.steinGrad φ (1 / 2) (P.R • w), w' - w⟫) - i.2.2.1 / P.h := by
    ring
  have e3 : (Count.smoothed φ (1 / 2) (P.R • w') - i.2.2.1) / P.h =
      1 / P.h * Count.smoothed φ (1 / 2) (P.R • w') - i.2.2.1 / P.h := by ring
  rw [e2, e3]
  linarith

end BcoDim.Persp
