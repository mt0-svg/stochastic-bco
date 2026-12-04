/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Statements
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar
public import Std.Internal.Order.Automation

@[expose] public section

/-!
# The algebra of one step of the learner: the trace inequality

The trace inequality: `tr X ≤ log det(I + X) + ‖X‖²_F` for a symmetric `X` with
`‖X‖ ≤ 1/2`, eigenvalue by eigenvalue from `x ≤ log(1 + x) + x²` on `[-1/2, 1/2]`. The precision step of the learner
has `X = c (w wᵀ - I)`, with eigenvalue `c(‖w‖² - 1)` once and `-c` with multiplicity `d - 1`, so the matrix form is the
scalar inequality summed over the two eigenvalues (`lemmaTRStep`). (The bound `tr X ≤ 2 log det(I + X)`, used by
Lattimore and György (arXiv 2302.05371) for this indefinite `X`, fails for a negative eigenvalue.)
-/

open Real

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

/-- `g(x) = x - log(1 + x) - x²` has derivative `-x (1 + 2x)/(1 + x)` where `1 + x ≠ 0`. -/
theorem hasDerivAt_trGap {x : ℝ} (hx : 1 + x ≠ 0) :
    HasDerivAt (fun y ↦ y - log (1 + y) - y ^ 2) (1 - 1 / (1 + x) - 2 * x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  have h2 : HasDerivAt (fun y : ℝ ↦ log (1 + y)) (1 / (1 + x)) x := by
    simpa [one_div] using h1.log hx
  have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  exact ((hasDerivAt_id x).sub h2).sub h3

/-- **The trace inequality**, scalar form: `x ≤ log(1 + x) + x²` for `|x| ≤ 1/2`. -/
theorem lemmaTR : LemmaTR := by
  intro x hx
  rw [abs_le] at hx
  set g : ℝ → ℝ := fun y ↦ y - log (1 + y) - y ^ 2
  have hpos : ∀ y ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), 1 + y ≠ 0 := by
    intro y hy
    have := hy.1
    linarith [show (0 : ℝ) < 1 + y by linarith]
  have hcont : ContinuousOn g (Set.Icc (-(1 / 2)) (1 / 2)) := fun y hy ↦
    (hasDerivAt_trGap (hpos y hy)).continuousAt.continuousWithinAt
  have hderiv : ∀ y ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2), deriv g y = -y * (1 + 2 * y) / (1 + y) := by
    intro y hy
    have h1y : 1 + y ≠ 0 := by have := hy.1; linarith [show (0 : ℝ) < 1 + y by linarith]
    rw [(hasDerivAt_trGap h1y).deriv]
    field_simp
    ring
  have hg0 : g 0 = 0 := by simp [g]
  suffices g x ≤ 0 by simp only [g] at this; linarith
  rcases le_or_gt x 0 with hx0 | hx0
  · -- On `[-1/2, 0]`, `g` is nondecreasing.
    have hmono : MonotoneOn g (Set.Icc (-(1 / 2)) 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · exact hcont.mono (Set.Icc_subset_Icc le_rfl (by norm_num))
      · intro y hy
        rw [interior_Icc] at hy
        have h1y : 1 + y ≠ 0 := by have := hy.1; linarith [show (0 : ℝ) < 1 + y by linarith]
        exact (hasDerivAt_trGap h1y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [hderiv y ⟨hy.1, by linarith [hy.2]⟩]
        have h1 : 0 < 1 + y := by linarith [hy.1]
        apply div_nonneg _ h1.le
        nlinarith [hy.1, hy.2]
    have := hmono ⟨hx.1, hx0⟩ ⟨by norm_num, le_rfl⟩ hx0
    rwa [hg0] at this
  · -- On `[0, 1/2]`, `g` is nonincreasing.
    have hanti : AntitoneOn g (Set.Icc 0 (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact hcont.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
      · intro y hy
        rw [interior_Icc] at hy
        have h1y : 1 + y ≠ 0 := by have := hy.1; linarith [show (0 : ℝ) < 1 + y by linarith]
        exact (hasDerivAt_trGap h1y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [hderiv y ⟨by linarith [hy.1], hy.2⟩]
        have h1 : 0 < 1 + y := by linarith [hy.1]
        apply div_nonpos_of_nonpos_of_nonneg _ h1.le
        nlinarith [hy.1, hy.2]
    have := hanti ⟨le_rfl, by norm_num⟩ ⟨hx0.le, hx.2⟩ hx0.le
    rwa [hg0] at this

/-- **The trace inequality for the precision step**: the scalar inequality at the eigenvalue `c(r - 1)` once and at `-c` with
multiplicity `d - 1`. -/
theorem lemmaTRStep : LemmaTRStep := by
  intro d c r hd hc hcr
  have h1 := lemmaTR (c * (r - 1)) hcr
  have h2 := lemmaTR (-c) (by rwa [abs_neg])
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h2' := mul_le_mul_of_nonneg_left h2 hd1
  have e : c * (r - d) = c * (r - 1) + ((d : ℝ) - 1) * -c := by ring
  rw [e]
  have e2 : (1 + -c) = 1 - c := by ring
  rw [e2, neg_sq] at h2'
  nlinarith

end BcoDim.Anchor
