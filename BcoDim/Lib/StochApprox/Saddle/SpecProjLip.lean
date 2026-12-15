/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Saddle.SpecStep

/-!
# The exact projection on the cone is nonexpansive: statements

* `SadProjLipSpec`: the exact projection `sadProj` on `perspCone K lam` in the block metric
  `|Π_V Δp|² + ρ |Π_U Δp|² + Δz²` is nonexpansive in that metric (the variational inequality of a nearest point of a
  closed convex set, at the two points, summed).
* `SadProjContSpec`: it is continuous (the block metric is equivalent to the norm for `ρ > 0`).

A run's measurability in its inputs uses the second.

Junk values: none; `K` is closed, convex and contains `0`, and `ρ, λ > 0`.
-/

@[expose] public section

namespace BcoDim.Lib

/-- The exact projection on the cone is nonexpansive in the block metric. -/
def SadProjLipSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E)
    (K : Set E) (ρ lam : ℝ), IsClosed K → Convex ℝ K → (0 : E) ∈ K → 0 < ρ → 0 < lam → ∀ y y' : E × ℝ,
    sadBlockSq U ρ (sadProj U K ρ lam y - sadProj U K ρ lam y') ≤ sadBlockSq U ρ (y - y')

/-- The exact projection on the cone is continuous. -/
def SadProjContSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E)
    (K : Set E) (ρ lam : ℝ), IsClosed K → Convex ℝ K → (0 : E) ∈ K → 0 < ρ → 0 < lam →
    Continuous (sadProj U K ρ lam)

end BcoDim.Lib
