/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.TypeStar

/-!
# The weighted partial minimum over a subspace: statements (the held span lemma, the radius lemma of the solve)

For a convex `ψ` on a real inner product space, a subspace `S`, a weight `ε > 0` and a centre
`w₀ ∈ S`, the weighted partial minimum `ψ^ε x = inf_{w ∈ S} ψ (x + w) + (ε/2) ‖w - w₀‖²`
(`partialMin`) and the joint objective
`J (x, w) = ‖x - a‖²/2 + ψ (x + w) + (ε/2) ‖w - w₀‖²` on `Sᗮ × S` (`jointObj`).

* `ProxSubgradientSpec`: at a minimiser `x'` of `‖· - a‖²/2 + φ` over a convex set `C` on which
  `φ` is convex, `a - x'` is a subgradient of `φ` on `C`.
* `PartialMinConvexSpec` (the convexity part of the held span lemma): `ψ^ε` is convex when `ψ` is bounded below.
* `JointProxSpec` (the existence part of the held span lemma): for `ψ` convex and differentiable on a
  finite-dimensional space, `J` has a unique minimiser on `Sᗮ × S` (the proximal point of
  `v ↦ ψ (Qv + w₀ + ε^{-1/2} P v)` at `a`, `P`, `Q` the projections on `S`, `Sᗮ`).
* `PartialMinSpec` (the proximal and subgradient parts of the held span lemma): at a minimiser `(x', w')`
  of `J`, the partial minimum
  is attained at `w'`, `x'` is the proximal point of `ψ^ε` at `a` on `Sᗮ` with subgradient
  `a - x'`, `(a - x') - ε (w' - w₀)` is a subgradient of `ψ` at `x' + w'` (the identity of item (iii),
  and of item (i) when `ψ` is differentiable), and `ε ‖w' - w₀‖² ≤ ‖a‖² + 2 (ψ w₀ - m)` for a lower
  bound `m` of `ψ`.
* `ProxRadiusSpec` (the core of the radius lemma of the solve): at a minimiser `v` of
  `‖· - b‖²/2 + φ` with `φ ≥ m`, comparing with any point `v'` bounds `‖b - v‖`, `‖v‖` and `φ v`.

The derivative of `ψ^ε` is not stated: the subgradient forms above are what
the sign step (`SignPathSpec`) and the certificate use, and they need no differentiability.

Junk values: `partialMin` is an `iInf` over `S`, a true infimum when `ψ` is bounded below
(`m ≤ ψ` in every statement that reads it; `S` is never empty); `0 < ε`. `PartialMinSpec` is
on a finite-dimensional space: its subgradient of `ψ` holds at every point because
`E = S ⊕ Sᗮ` there; on a space where `S + Sᗮ` is not everything (a dense `S`) a convex `ψ` that
is not continuous may violate it.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The weighted partial minimum over `S`:
`ψ^ε x = inf_{w ∈ S} ψ (x + w) + (ε/2) ‖w - w₀‖²`. -/
noncomputable def partialMin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (ψ : E → ℝ) (ε : ℝ) (w₀ x : E) : ℝ :=
  ⨅ w : S, (ψ (x + w) + ε / 2 * ‖(w : E) - w₀‖ ^ 2)

/-- The joint objective `‖x - a‖²/2 + ψ (x + w) + (ε/2) ‖w - w₀‖²`. -/
noncomputable def jointObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (ε : ℝ) (w₀ a x w : E) : ℝ :=
  (1 / 2) * ‖x - a‖ ^ 2 + ψ (x + w) + ε / 2 * ‖w - w₀‖ ^ 2

/-- The proximal point over a convex set is a subgradient point: if `x' ∈ C` minimises
`‖· - a‖²/2 + φ` over `C` and `φ` is convex on `C`, then
`φ x' + ⟪a - x', y - x'⟫ ≤ φ y` for every `y ∈ C`. -/
def ProxSubgradientSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) (φ : E → ℝ)
    (a x' : E), ConvexOn ℝ C φ → x' ∈ C →
    (∀ x ∈ C, (1 / 2) * ‖x' - a‖ ^ 2 + φ x' ≤ (1 / 2) * ‖x - a‖ ^ 2 + φ x) →
    ∀ y ∈ C, φ x' + ⟪a - x', y - x'⟫ ≤ φ y

/-- The convexity part of the held span lemma: the weighted partial minimum of a convex function bounded below
is convex. -/
def PartialMinConvexSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Submodule ℝ E) (ψ : E → ℝ)
    (ε m : ℝ) (w₀ : E), ConvexOn ℝ Set.univ ψ → 0 < ε → (∀ z, m ≤ ψ z) → w₀ ∈ S →
    ConvexOn ℝ Set.univ (partialMin S ψ ε w₀)

/-- The existence part of the held span lemma: for `ψ` convex and differentiable on a finite-dimensional space,
the joint objective has a unique minimiser on `Sᗮ × S`. -/
def JointProxSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Submodule ℝ E) (ψ : E → ℝ) (ε : ℝ) (w₀ a : E),
    ConvexOn ℝ Set.univ ψ → Differentiable ℝ ψ → 0 < ε → w₀ ∈ S → a ∈ Sᗮ →
    ∃ x' ∈ Sᗮ, ∃ w' ∈ S,
      (∀ x ∈ Sᗮ, ∀ w ∈ S, jointObj ψ ε w₀ a x' w' ≤ jointObj ψ ε w₀ a x w) ∧
      ∀ x'' ∈ Sᗮ, ∀ w'' ∈ S,
        (∀ x ∈ Sᗮ, ∀ w ∈ S, jointObj ψ ε w₀ a x'' w'' ≤ jointObj ψ ε w₀ a x w) →
        x'' = x' ∧ w'' = w'

/-- The proximal and subgradient parts of the held span lemma: at a minimiser `(x', w')` of the joint objective
on `Sᗮ × S`, the partial minimum is attained at `w'`; `x'` is the proximal point of `ψ^ε` at `a` on `Sᗮ`, with
subgradient `a - x'`; `(a - x') - ε (w' - w₀)` is a subgradient of `ψ` at `x' + w'`; and
`ε ‖w' - w₀‖² ≤ ‖a‖² + 2 (ψ w₀ - m)`. -/
def PartialMinSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Submodule ℝ E) (ψ : E → ℝ)
    (ε m : ℝ) (w₀ a x' w' : E), ConvexOn ℝ Set.univ ψ → 0 < ε → (∀ z, m ≤ ψ z) →
    w₀ ∈ S → a ∈ Sᗮ → x' ∈ Sᗮ → w' ∈ S →
    (∀ x ∈ Sᗮ, ∀ w ∈ S, jointObj ψ ε w₀ a x' w' ≤ jointObj ψ ε w₀ a x w) →
    partialMin S ψ ε w₀ x' = ψ (x' + w') + ε / 2 * ‖w' - w₀‖ ^ 2 ∧
    (∀ x ∈ Sᗮ, (1 / 2) * ‖x' - a‖ ^ 2 + partialMin S ψ ε w₀ x' ≤
      (1 / 2) * ‖x - a‖ ^ 2 + partialMin S ψ ε w₀ x) ∧
    (∀ y ∈ Sᗮ, partialMin S ψ ε w₀ x' + ⟪a - x', y - x'⟫ ≤ partialMin S ψ ε w₀ y) ∧
    (∀ y, ψ (x' + w') + ⟪(a - x') - ε • (w' - w₀), y - (x' + w')⟫ ≤ ψ y) ∧
    ε * ‖w' - w₀‖ ^ 2 ≤ ‖a‖ ^ 2 + 2 * (ψ w₀ - m)

/-- The core of the radius lemma of the solve: at a minimiser `v` of `‖· - b‖²/2 + φ` with `φ ≥ m`, any
point `v'` gives `‖b - v‖² ≤ ‖v' - b‖² + 2 (φ v' - m)`, `‖v‖ ≤ ‖b‖ + ‖b - v‖` and
`φ v ≤ ‖v' - b‖²/2 + φ v'`. -/
def ProxRadiusSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ : E → ℝ) (b v v' : E) (m : ℝ),
    (∀ z, m ≤ φ z) → (∀ z, (1 / 2) * ‖v - b‖ ^ 2 + φ v ≤ (1 / 2) * ‖z - b‖ ^ 2 + φ z) →
    ‖b - v‖ ^ 2 ≤ ‖v' - b‖ ^ 2 + 2 * (φ v' - m) ∧ ‖v‖ ≤ ‖b‖ + ‖b - v‖ ∧
      φ v ≤ (1 / 2) * ‖v' - b‖ ^ 2 + φ v'

end BcoDim.Lib
