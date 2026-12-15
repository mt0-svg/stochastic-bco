/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# The perspective of a convex function and the penalty `χ`: statements

* `persp φ (p, z) = z φ(p/z)`, the perspective of `φ : E → ℝ`.
* `perspCone K λ = {(p, z) : λ ≤ z, p/z ∈ K}`, the cone over `K` above the floor `λ`.
* `chiPen P B r = sup_{0 ≤ q ≤ 2} (q (r - B) - P(q))`, the penalty of a level `r` above `B`.

The perspective of a convex function is convex on the open cone over its domain, positively homogeneous of degree
one, and a step along `(u, 1)` with `u` in the domain costs at most `φ(u)` per unit. The penalty is nonnegative,
zero at levels `r ≤ B`, at least `r - B - P(1)`, nondecreasing, convex and `2`-Lipschitz, so that `b + χ(M(·))` is
convex where `M` is.

Each `...Spec` is a closed statement, every variable bound; a proof file proves `theorem foo : FooSpec`.

Junk values: `z⁻¹ = 0` at `z = 0`, so `persp φ (p, 0) = 0`; the statements use the perspective only at `z > 0`.
`chiPen` is an `sSup` of a set bounded above (by `2 |r - B|` when `P ≥ 0` on `[0, 2]`) and nonempty.
-/

@[expose] public section

namespace BcoDim.Lib

section Defs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The perspective `z φ(p/z)` of `φ`, at `x = (p, z)`. -/
noncomputable def persp (φ : E → ℝ) (x : E × ℝ) : ℝ := x.2 * φ (x.2⁻¹ • x.1)

/-- The cone over `K` above the floor `λ`: the points `(p, z)` with `λ ≤ z` and `p/z ∈ K`. -/
def perspCone (K : Set E) (lam : ℝ) : Set (E × ℝ) := {x | lam ≤ x.2 ∧ x.2⁻¹ • x.1 ∈ K}

end Defs

/-- The penalty `χ(r) = sup_{0 ≤ q ≤ 2} (q (r - B) - P(q))`. -/
noncomputable def chiPen (P : ℝ → ℝ) (B r : ℝ) : ℝ :=
  sSup ((fun q => q * (r - B) - P q) '' Set.Icc (0 : ℝ) 2)

/-- The perspective of a convex function is convex on the open cone over its domain. -/
def PerspConvexSpec : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (K : Set E) (φ : E → ℝ), ConvexOn ℝ K φ →
    ConvexOn ℝ {x : E × ℝ | 0 < x.2 ∧ x.2⁻¹ • x.1 ∈ K} (persp φ)

/-- The cone over a convex set above a positive floor is convex. -/
def PerspConeConvexSpec : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (K : Set E) (lam : ℝ), Convex ℝ K → 0 < lam →
    Convex ℝ (perspCone K lam)

/-- The perspective is positively homogeneous of degree one. -/
def PerspSmulSpec : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (φ : E → ℝ) (x : E × ℝ) (t : ℝ), 0 < t →
    persp φ (t • x) = t * persp φ x

/-- A step along `(u, 1)` from a point of the open cone, with `u ∈ K`: the point stays over `K` and the perspective
grows by at most `ε φ(u)`. -/
def PerspAddDirSpec : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (K : Set E) (φ : E → ℝ), ConvexOn ℝ K φ →
    ∀ x : E × ℝ, 0 < x.2 → x.2⁻¹ • x.1 ∈ K → ∀ u ∈ K, ∀ ε : ℝ, 0 ≤ ε →
      (x + ε • (u, (1 : ℝ))).2⁻¹ • (x + ε • (u, (1 : ℝ))).1 ∈ K ∧
        persp φ (x + ε • (u, (1 : ℝ))) ≤ persp φ x + ε * φ u

/-- The penalty: nonnegative, zero at levels at most `B`, at least `q (r - B) - P(q)` for each `q ∈ [0, 2]` (so at
least `r - B - P(1)`), nondecreasing, convex and `2`-Lipschitz, for `P(0) = 0` and `P ≥ 0` on `[0, 2]`. -/
def ChiPenSpec : Prop :=
  ∀ (P : ℝ → ℝ) (B : ℝ), P 0 = 0 → (∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q) →
    (∀ r, 0 ≤ chiPen P B r) ∧ (∀ r, r ≤ B → chiPen P B r = 0) ∧
    (∀ r, ∀ q ∈ Set.Icc (0 : ℝ) 2, q * (r - B) - P q ≤ chiPen P B r) ∧
    Monotone (chiPen P B) ∧ ConvexOn ℝ Set.univ (chiPen P B) ∧
    (∀ r r', |chiPen P B r - chiPen P B r'| ≤ 2 * |r - r'|)

/-- The kernel of the perspective problem, `w ↦ b + χ(M(w))`, is convex where `M` is. -/
def ChiKernelConvexSpec : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (K : Set E) (M : E → ℝ) (P : ℝ → ℝ) (B b : ℝ), ConvexOn ℝ K M →
    P 0 = 0 → (∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q) → ConvexOn ℝ K (fun w => b + chiPen P B (M w))

end BcoDim.Lib
