/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# A function with a subgradient at every point: statements

If `ψ y + ⟪G y, z - y⟫ ≤ ψ z` for all `y, z`, then `ψ` is convex (at `z = θ x + (1 - θ) y` the two inequalities at
`x` and at `y`, weighted by `θ` and `1 - θ`, add to Jensen's), and on a finite-dimensional space a convex function
finite everywhere is continuous (`ConvexOn.continuousOn_interior` with the interior of the whole space).

Junk values: none.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- A function with a subgradient at every point is convex. -/
def ConvexOnOfSubgradientSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ψ : E → ℝ) (G : E → E),
    (∀ y z, ψ y + ⟪G y, z - y⟫ ≤ ψ z) → ConvexOn ℝ Set.univ ψ

/-- On a finite-dimensional space, a function with a subgradient at every point is continuous. -/
def ContinuousOfSubgradientSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (ψ : E → ℝ) (G : E → E),
    (∀ y z, ψ y + ⟪G y, z - y⟫ ≤ ψ z) → Continuous ψ

end BcoDim.Lib
