/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Interface: one step of the count of the perspective run, the deterministic part

The potential `Ψ = A (J(ξ) - J(ū)) + |s - ū|²/2` of the accelerated count with constant increments, for a convex
`1`-smooth `J` with gradient `∇J`, and one step: the centre `y = (A ξ + k s)/(A + k)`, the force `g = -∇J(y)`, any
vector `v̂`, `ξ₊ = y + v̂/2` and any `s₊` no farther from `ū` than `s + k v̂` (the projection on a ball holding `ū`).

* `StepPotSpec` (item (i) of the step lemma): `Ψ₊ - Ψ ≤ k ⟪g - v̂, ū - s⟫ - (A₊/2) ⟪g, v̂⟫ + (A₊/8 + k²/2) |v̂|²`,
  `A₊ = A + k`.
* `StepPotCrudeSpec` (item (iii)): if moreover `k² ≤ A₊/4`, then `Ψ₊ - Ψ ≤ k |g - v̂| |ū - s| + (A₊/4) |v̂ - g|²`.

Smoothness and convexity enter as the two first-order inequalities, so `J` need not be differentiable in the
statement.

Junk values: none; `A > 0` and `k > 0` are hypotheses and `y` is given by `(A + k) y = A ξ + k s`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.PRun

/-- Item (i) of the step lemma: the one-step bound of the potential. -/
def StepPotSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : E → ℝ) (gJ : E → E),
    (∀ x x', J x' ≤ J x + ⟪gJ x, x' - x⟫ + 1 / 2 * ‖x' - x‖ ^ 2) →
    (∀ x x', J x + ⟪gJ x, x' - x⟫ ≤ J x') →
    ∀ (A k : ℝ) (ub s ξ y vh sp : E), 0 < A → 0 < k → (A + k) • y = A • ξ + k • s →
      ‖sp - ub‖ ≤ ‖s + k • vh - ub‖ →
      (A + k) * (J (y + (1 / 2 : ℝ) • vh) - J ub) + 1 / 2 * ‖sp - ub‖ ^ 2 -
          (A * (J ξ - J ub) + 1 / 2 * ‖s - ub‖ ^ 2) ≤
        k * ⟪-gJ y - vh, ub - s⟫ - (A + k) / 2 * ⟪-gJ y, vh⟫ + ((A + k) / 8 + k ^ 2 / 2) * ‖vh‖ ^ 2

/-- Item (iii) of the step lemma: the crude bound, for `k² ≤ (A + k)/4`. -/
def StepPotCrudeSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : E → ℝ) (gJ : E → E),
    (∀ x x', J x' ≤ J x + ⟪gJ x, x' - x⟫ + 1 / 2 * ‖x' - x‖ ^ 2) →
    (∀ x x', J x + ⟪gJ x, x' - x⟫ ≤ J x') →
    ∀ (A k : ℝ) (ub s ξ y vh sp : E), 0 < A → 0 < k → k ^ 2 ≤ (A + k) / 4 → (A + k) • y = A • ξ + k • s →
      ‖sp - ub‖ ≤ ‖s + k • vh - ub‖ →
      (A + k) * (J (y + (1 / 2 : ℝ) • vh) - J ub) + 1 / 2 * ‖sp - ub‖ ^ 2 -
          (A * (J ξ - J ub) + 1 / 2 * ‖s - ub‖ ^ 2) ≤
        k * ‖-gJ y - vh‖ * ‖ub - s‖ + (A + k) / 4 * ‖vh - -gJ y‖ ^ 2

end BcoDim.PRun
