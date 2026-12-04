/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Link1.Spec
public import BcoDim.Lib.Bandit.Near.Step
public import BcoDim.Count.Defs
public import BcoDim.Stage.Gauss.Transfer

@[expose] public section

/-!
# The loss in the frame of the first link

The first link hands on a frame `fr = (m, A, S)` (centre, factor, inverse factor) on which the checks of its stopping
rule hold (`LinkFrameOK`): the covariance `A Aᵀ` is at most `(2/n) I` and `S A = A S = I`. In this frame the run plays
`z ∈ Euc n` at the physical point `m + A z`, against the loss `φ(z) = e(m + A z)` (`frameLoss`), `e = ext f` the
radial extension of `f`. Then:
* `φ` is convex (`frameLoss_convex`) and `(5/2)(2/n)^{1/2}`-Lipschitz (`frameLoss_lip`), since `e` is
  `5/2`-Lipschitz and `‖A y‖ ≤ (2/n)^{1/2} ‖y‖` (`linkFrameOK_norm_A_le`);
* `φ ≥ f(x°)` for the minimiser `x°` of `f` on the ball (`frameLoss_ge`);
* smoothing along the segment to the cloud: `f̂((1 - s) S(p - m)) ≤ (1 - s) e(p) + s E e(m + A W)` for
  `0 ≤ s ≤ 1`, `f̂ = smoothed φ s` (`smoothed_frameLoss_le`), by the convexity of `e`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace BcoDim.Main

open BcoDim.Lib.Bandit BcoDim.Count

variable {n : ℕ}

/-- The loss in the frame `fr = (m, A, S)`: `φ(z) = e(m + A z)`, `e` the radial extension of `f`. -/
noncomputable def frameLoss (f : Euc n → ℝ) (fr : LinkFrame n) (z : Euc n) : ℝ := ext f (fr.1 + fr.2.1 z)

/-- On the checks of the stopping rule, `‖A y‖ ≤ (2/n)^{1/2} ‖y‖`. -/
theorem linkFrameOK_norm_A_le {k : Anchor.LGConst} {h : ℝ} {fr : LinkFrame n} (hok : LinkFrameOK k h fr)
    (y : Euc n) : ‖fr.2.1 y‖ ≤ √(2 / n) * ‖y‖ := by
  have hadj : ‖ContinuousLinearMap.adjoint fr.2.1‖ ≤ √(2 / n) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have h1 := hok.1.1 x
    have h2 : (√(2 / (n : ℝ)) * ‖x‖) ^ 2 = 2 / n * ‖x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h2 ▸ h1)
  have hA : ‖fr.2.1‖ ≤ √(2 / n) := by
    rwa [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint fr.2.1]
  exact (fr.2.1.le_opNorm y).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg y))

variable {f : Euc n → ℝ} {fr : LinkFrame n}

/-- The loss in the frame is convex. -/
theorem frameLoss_convex (hf : f ∈ LossB n) : ConvexOn ℝ Set.univ (frameLoss f fr) := by
  have h1 := ((LossB.ext_convex hf).translate_right fr.1).comp_linearMap (fr.2.1 : Euc n →ₗ[ℝ] Euc n)
  exact ⟨convex_univ, fun x _ y _ a b ha hb hab => h1.2 trivial trivial ha hb hab⟩

/-- The loss in the frame is `(5/2)(2/n)^{1/2}`-Lipschitz on the checks of the stopping rule. -/
theorem frameLoss_lip (hf : f ∈ LossB n) {k : Anchor.LGConst} {h : ℝ} (hok : LinkFrameOK k h fr) (x y : Euc n) :
    |frameLoss f fr x - frameLoss f fr y| ≤ 5 / 2 * √(2 / (n : ℝ)) * ‖x - y‖ := by
  unfold frameLoss
  have hl := (LossB.ext_lipschitz hf).dist_le_mul (fr.1 + fr.2.1 x) (fr.1 + fr.2.1 y)
  rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub] at hl
  refine hl.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (linkFrameOK_norm_A_le hok (x - y)) (by norm_num)

/-- The loss in the frame is at least `f(x°)` at the minimiser `x°` of `f` on the ball. -/
theorem frameLoss_ge (hf : f ∈ LossB n) {xo : Euc n} (hxo : f xo = minB f) (z : Euc n) :
    f xo ≤ frameLoss f fr z :=
  hxo ▸ LossB.minB_le_ext hf _

/-- Smoothing along the segment to the cloud: for `0 ≤ s ≤ 1`,
`f̂((1 - s) S(p - m)) ≤ (1 - s) e(p) + s E e(m + A W)`, `f̂ = smoothed φ s`. -/
theorem smoothed_frameLoss_le (hf : f ∈ LossB n) {k : Anchor.LGConst} {h : ℝ} (hok : LinkFrameOK k h fr) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (p : Euc n) :
    smoothed (frameLoss f fr) s ((1 - s) • fr.2.2 (p - fr.1)) ≤
      (1 - s) * ext f p + s * ∫ w, ext f (fr.1 + fr.2.1 w) ∂(stdGaussian (Euc n)) := by
  set m := fr.1
  set A := fr.2.1
  set S := fr.2.2
  have hAS : ∀ y, A (S y) = y := fun y => by
    have := congrArg (fun F : Euc n →L[ℝ] Euc n => F y) hok.2.2
    simpa using this
  have hpt : ∀ w, frameLoss f fr ((1 - s) • S (p - m) + s • w) ≤ (1 - s) * ext f p + s * ext f (m + A w) := by
    intro w
    have e1 : m + A ((1 - s) • S (p - m) + s • w) = (1 - s) • p + s • (m + A w) := by
      rw [map_add, map_smul, map_smul, hAS]
      module
    show ext f (m + A ((1 - s) • S (p - m) + s • w)) ≤ _
    rw [e1]
    have hc := (LossB.ext_convex hf).2 (Set.mem_univ p) (Set.mem_univ (m + A w)) (by linarith : 0 ≤ 1 - s) hs0
      (by ring : 1 - s + s = 1)
    simpa only [smul_eq_mul] using hc
  have hlip := frameLoss_lip hf hok
  have hint1 : Integrable (fun w => frameLoss f fr ((1 - s) • S (p - m) + s • w)) (stdGaussian (Euc n)) :=
    Stage.integrable_comp_affine (by positivity) hlip _ s
  have hint2 : Integrable (fun w => ext f (m + A w)) (stdGaussian (Euc n)) := by
    simpa [frameLoss] using Stage.integrable_comp_affine (by positivity) hlip 0 1
  unfold smoothed
  calc ∫ w, frameLoss f fr ((1 - s) • S (p - m) + s • w) ∂(stdGaussian (Euc n))
      ≤ ∫ w, ((1 - s) * ext f p + s * ext f (m + A w)) ∂(stdGaussian (Euc n)) :=
        integral_mono hint1 ((integrable_const _).add (hint2.const_mul s)) hpt
    _ = (1 - s) * ext f p + s * ∫ w, ext f (m + A w) ∂(stdGaussian (Euc n)) := by
        rw [integral_add (integrable_const _) (hint2.const_mul s), integral_const, integral_const_mul]
        simp

end BcoDim.Main
