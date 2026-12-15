/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.Persp.SpecOp

/-!
# The exact perspective operation as a function of its input

`perspMin U E M P B b ρ ω λ a` is a minimiser of the perspective problem (1) (`perspObj`) over the cone
`perspCone E λ`, chosen; `perspV` is its output `Π_V p + Π_U a`. Under `PerspData` the minimiser exists and is unique
(`PerspMinSpec`), so `perspMin` is that minimiser and every statement of `PerspLeadSpec` and `PerspSignSpec` holds at
it. The solve approximates `perspV`; the count reads it through those statements.

Junk values: without a minimiser `Classical.epsilon` returns an arbitrary point; the users assume `PerspData`.
-/

@[expose] public section

namespace BcoDim.Lib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A minimiser of the perspective problem over the cone, chosen. -/
noncomputable def perspMin (U : Submodule ℝ E) [U.HasOrthogonalProjection] (Ecut : Set E) (M : E → ℝ)
    (P : ℝ → ℝ) (B b ρ ω lam : ℝ) (a : E) : E × ℝ :=
  Classical.epsilon fun x : E × ℝ => x ∈ perspCone Ecut lam ∧
    ∀ y ∈ perspCone Ecut lam, perspObj U M P B b ρ ω a x ≤ perspObj U M P B b ρ ω a y

/-- The exact perspective operation: `v = Π_V p + Π_U a` at the minimiser `(p, z)`. -/
noncomputable def perspV (U : Submodule ℝ E) [U.HasOrthogonalProjection] (Ecut : Set E) (M : E → ℝ)
    (P : ℝ → ℝ) (B b ρ ω lam : ℝ) (a : E) : E :=
  perspOut U a (perspMin U Ecut M P B b ρ ω lam a)

end BcoDim.Lib
