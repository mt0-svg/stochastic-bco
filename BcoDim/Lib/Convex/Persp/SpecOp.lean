/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.Persp.Spec
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# The perspective operation: statements

The perspective problem (1) of the solve. A subspace `U` (held directions) with `V = U^⊥`, a compact convex cut `E`
holding `0`, a function `M` convex and continuous on `E` with `M(0) ≤ B`, a penalty `P` with `P(0) = 0`, `P ≥ 0` on
`[0, 2]` and `P(1) ≤ C_P`, positive `λ, ρ, ω` and `b ≥ 0`. For an input `a`, minimise over the cone
`{(p, z) : z ≥ λ, p/z ∈ E}`

`½ |Π_V (p - a)|² + (ρ/2) |Π_U p|² + (ω/2) z² + z (b + χ(M(p/z)))`

(`perspObj`), and return `v = Π_V p + Π_U a` (`perspOut`).

* `PerspMinSpec`: the problem has exactly one minimiser on the cone.
* `PerspLeadSpec`, (2) and (5): at a minimiser `(p, z)`, `⟪a - v, u⟫ ≤ b + ω z + ρ |Π_U p| |Π_U u|` for every
  `u ∈ E` with `M(u) ≤ B`, and `|Π_V (p - a)|² + ρ |Π_U p|² + ω z² ≤ |Π_V a|² + 2 b λ + ω λ²`.
* `PerspSignSpec`, (3), (4) and (6): at a minimiser, with `r = M(p/z)`,
  `⟪Π_V (a - p), Π_V p⟫ - ρ |Π_U p|² ≥ z χ(r)`, with equality to `z (b + χ(r)) + ω z²` when `z > λ`; and for
  `a = g + n` with `⟪Π_V n, w⟫ ≤ ν` on `S = {w ∈ E : M(w) ≤ B + 1}` and `(1 + C_P) ν ≤ min(b, 1)`,
  `⟪g - v, v⟫ ≥ -(1 + C_P) ν λ - ⟪Π_U n, Π_U a⟫`.

The minimiser is not assumed differentiable anywhere: the proofs compare the objective at the minimiser with its value
along feasible segments (towards `(u, 1)`, along the ray `t (p, z)`, towards `(0, z)` and at `(0, λ)`).

Each `...Spec` is a closed statement, every variable bound; a proof file proves `theorem foo : FooSpec`.

Junk values: `z⁻¹ • p` is read on the cone only, where `z ≥ λ > 0`; `chiPen` as in `BcoDim.Lib.Convex.Persp.Spec`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The objective (1) of the perspective problem at `x = (p, z)`. -/
noncomputable def perspObj (U : Submodule ℝ E) [U.HasOrthogonalProjection] (M : E → ℝ) (P : ℝ → ℝ)
    (B b ρ ω : ℝ) (a : E) (x : E × ℝ) : ℝ :=
  1 / 2 * ‖Uᗮ.starProjection (x.1 - a)‖ ^ 2 + ρ / 2 * ‖U.starProjection x.1‖ ^ 2 + ω / 2 * x.2 ^ 2 +
    persp (fun w => b + chiPen P B (M w)) x

/-- The output `v = Π_V p + Π_U a` of the perspective operation at `x = (p, z)`. -/
noncomputable def perspOut (U : Submodule ℝ E) [U.HasOrthogonalProjection] (a : E) (x : E × ℝ) : E :=
  Uᗮ.starProjection x.1 + U.starProjection a

end Defs

/-- The data of the perspective problem: the cut, the kernel `M`, the penalty `P` and the constants. -/
structure PerspData {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Ecut : Set E) (M : E → ℝ)
    (P : ℝ → ℝ) (B b ρ ω lam CP : ℝ) : Prop where
  cut_convex : Convex ℝ Ecut
  cut_compact : IsCompact Ecut
  zero_mem : (0 : E) ∈ Ecut
  M_convex : ConvexOn ℝ Ecut M
  M_cont : ContinuousOn M Ecut
  M_zero : M 0 ≤ B
  P_zero : P 0 = 0
  P_nonneg : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q
  P_one : P 1 ≤ CP
  b_nonneg : 0 ≤ b
  ρ_pos : 0 < ρ
  ω_pos : 0 < ω
  lam_pos : 0 < lam

/-- The perspective problem has exactly one minimiser on the cone. -/
def PerspMinSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E)
    (Ecut : Set E) (M : E → ℝ) (P : ℝ → ℝ) (B b ρ ω lam CP : ℝ) (a : E),
    PerspData Ecut M P B b ρ ω lam CP →
    ∃! x : E × ℝ, x ∈ perspCone Ecut lam ∧
      ∀ y ∈ perspCone Ecut lam, perspObj U M P B b ρ ω a x ≤ perspObj U M P B b ρ ω a y

/-- (2) and (5) at a minimiser: the lead of the discarded part `a - v` on a point `u` of the cut at level at most
`B`, and the size of the minimiser. -/
def PerspLeadSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E)
    (Ecut : Set E) (M : E → ℝ) (P : ℝ → ℝ) (B b ρ ω lam CP : ℝ) (a : E) (x : E × ℝ),
    PerspData Ecut M P B b ρ ω lam CP → x ∈ perspCone Ecut lam →
    (∀ y ∈ perspCone Ecut lam, perspObj U M P B b ρ ω a x ≤ perspObj U M P B b ρ ω a y) →
    (∀ u ∈ Ecut, M u ≤ B →
      ⟪a - perspOut U a x, u⟫ ≤ b + ω * x.2 + ρ * ‖U.starProjection x.1‖ * ‖U.starProjection u‖) ∧
    ‖Uᗮ.starProjection (x.1 - a)‖ ^ 2 + ρ * ‖U.starProjection x.1‖ ^ 2 + ω * x.2 ^ 2 ≤
      ‖Uᗮ.starProjection a‖ ^ 2 + 2 * b * lam + ω * lam ^ 2

/-- (3), (4) and (6) at a minimiser: the two forms of the sign identity, and the sign bound for an input
`a = g + n` whose noise `n` has its `V` part bounded by `ν` on `S = {w ∈ E : M(w) ≤ B + 1}`. -/
def PerspSignSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E)
    (Ecut : Set E) (M : E → ℝ) (P : ℝ → ℝ) (B b ρ ω lam CP : ℝ) (a : E) (x : E × ℝ),
    PerspData Ecut M P B b ρ ω lam CP → x ∈ perspCone Ecut lam →
    (∀ y ∈ perspCone Ecut lam, perspObj U M P B b ρ ω a x ≤ perspObj U M P B b ρ ω a y) →
    x.2 * chiPen P B (M (x.2⁻¹ • x.1)) ≤
      ⟪Uᗮ.starProjection (a - x.1), Uᗮ.starProjection x.1⟫ - ρ * ‖U.starProjection x.1‖ ^ 2 ∧
    (lam < x.2 →
      ⟪Uᗮ.starProjection (a - x.1), Uᗮ.starProjection x.1⟫ - ρ * ‖U.starProjection x.1‖ ^ 2 =
        x.2 * (b + chiPen P B (M (x.2⁻¹ • x.1))) + ω * x.2 ^ 2) ∧
    ∀ (g n : E) (ν : ℝ), a = g + n → (∀ w ∈ Ecut, M w ≤ B + 1 → ⟪Uᗮ.starProjection n, w⟫ ≤ ν) →
      (1 + CP) * ν ≤ min b 1 →
      -((1 + CP) * ν * lam) - ⟪U.starProjection n, U.starProjection a⟫ ≤
        ⟪g - perspOut U a x, perspOut U a x⟫

end BcoDim.Lib
