/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Notation

/-!
# The radial clip, the proximal point, the dilation of a sublevel set, the sign step, the lead:
statements

* `clipBall ρ`, the radial projection on the closed ball of radius `ρ` about `0`; it lands in
  the ball and moves no point away from a point of the ball.
* The proximal point of a differentiable convex function on a finite-dimensional space
  (Moreau, Bull. Soc. Math. France 1965): it exists, is unique, and `a - Y` is a subgradient
  at `Y`.
* The dilation of a sublevel set about one of its points (star-shapedness of convex sublevel
  sets): a linear form bounded by `N` on `{M ≤ M o + b₀}` cut at radius `R` about `o` is bounded
  by `N max (1, (M x - M o)/b₀, |x - o|/R)` at every `x`.
* The sign step: at a proximal point `Y` of `κ M (o + ·)` at the input `β + p`, the sign term
  `⟪β - Y, Y⟫` is bounded below by the level of `o + Y` and the bound `N` of the noise `p` on
  the cut sublevel set (items (i) to (iii)), with no hypothesis on `|Y|`.
* The lead inequality for a subgradient selection of a convex function and a random cloud.

Each `...Spec` is a closed statement, every variable bound; a proof file proves
`theorem foo : FooSpec`.

Junk values: `clipBall ρ 0 = 0` (`ρ / 0 = 0`); the denominators `b₀`, `R`, `κ b₀` and
`1 - N/(κ b₀)` are positive under the hypotheses; the integrals of `Lead2Spec` are of functions
assumed integrable.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The radial projection on the closed ball of radius `ρ` about `0`. -/
noncomputable def clipBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : ℝ) (x : E) :
    E :=
  (min 1 (ρ / ‖x‖)) • x

/-- The clip lands in the ball and does not move a point away from a point of the ball. -/
def ClipBallSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : ℝ) (x Y : E), 0 ≤ ρ →
    ‖Y‖ ≤ ρ → ‖clipBall ρ x‖ ≤ ρ ∧ ‖clipBall ρ x - Y‖ ≤ ‖x - Y‖

/-- The proximal point of a differentiable convex function exists and is unique, and its
optimality condition holds. -/
def ProxSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (a : E), ConvexOn ℝ Set.univ ψ → Differentiable ℝ ψ →
    ∃! Y : E, (∀ x, (1 / 2) * ‖Y - a‖ ^ 2 + ψ Y ≤ (1 / 2) * ‖x - a‖ ^ 2 + ψ x) ∧
      ∀ z, ψ Y + ⟪a - Y, z - Y⟫ ≤ ψ z

/-- The dilation of a sublevel set about one of its points: a bound `N` of `|⟪p, x - o⟫|` on
`{M ≤ M o + b₀}` cut at radius `R` about `o` gives
`|⟪p, x - o⟫| ≤ N max (1, (M x - M o)/b₀, |x - o|/R)` at every `x`. -/
def SublevelDilationSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : E → ℝ) (o p : E)
    (b₀ R N : ℝ), ConvexOn ℝ Set.univ M → 0 < b₀ → 0 < R →
    (∀ x, M x ≤ M o + b₀ → ‖x - o‖ ≤ R → |⟪p, x - o⟫| ≤ N) →
    ∀ x, |⟪p, x - o⟫| ≤ N * max (max 1 ((M x - M o) / b₀)) (‖x - o‖ / R)

/-- The sign step (i): `Y` is the proximal point through the subgradient `(β + p - Y)/κ` of `M`
at `o + Y`, and `N` bounds `|⟪p, x - o⟫|` on the sublevel set `M ≤ M o + b₀` cut at radius `R`
about `o`; then `⟪β - Y, Y⟫ ≥ κ m - N max (1, m/b₀, |Y|/R)` with `m = M (o + Y) - M o`. -/
def SignPathSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : E → ℝ) (o β p Y : E)
    (κ b₀ R N : ℝ),
    ConvexOn ℝ Set.univ M → 0 < κ → 0 < b₀ → 0 < R →
    (∀ z, M (o + Y) + ⟪κ⁻¹ • (β + p - Y), z - (o + Y)⟫ ≤ M z) →
    (∀ x, M x ≤ M o + b₀ → ‖x - o‖ ≤ R → |⟪p, x - o⟫| ≤ N) →
    κ * (M (o + Y) - M o) - N * max (max 1 ((M (o + Y) - M o) / b₀)) (‖Y‖ / R) ≤ ⟪β - Y, Y⟫

/-- The sign step (ii): with `N ≤ κ b₀` and a subgradient of norm at most `g₀` at `o`,
`⟪β - Y, Y⟫ ≥ -N max (1, |Y|/R) - κ g₀ |Y|`. -/
def SignPathTwoSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : E → ℝ) (o β p Y q : E)
    (κ b₀ R N g₀ : ℝ),
    ConvexOn ℝ Set.univ M → 0 < κ → 0 < b₀ → 0 < R →
    (∀ z, M (o + Y) + ⟪κ⁻¹ • (β + p - Y), z - (o + Y)⟫ ≤ M z) →
    (∀ x, M x ≤ M o + b₀ → ‖x - o‖ ≤ R → |⟪p, x - o⟫| ≤ N) →
    (∀ z, M o + ⟪q, z - o⟫ ≤ M z) → ‖q‖ ≤ g₀ → N ≤ κ * b₀ →
    -(N * max 1 (‖Y‖ / R)) - κ * g₀ * ‖Y‖ ≤ ⟪β - Y, Y⟫

/-- The sign step (iii): with `ρ = N/(κ b₀) < 1` the level of the kept point is bounded by the
sign term, `κ m ≤ max (κ b₀, Z/(1 - ρ), Z + N |Y|/R)`, `Z = ⟪β - Y, Y⟫`. -/
def SignPathThreeSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : E → ℝ) (o β p Y : E)
    (κ b₀ R N : ℝ),
    ConvexOn ℝ Set.univ M → 0 < κ → 0 < b₀ → 0 < R →
    (∀ z, M (o + Y) + ⟪κ⁻¹ • (β + p - Y), z - (o + Y)⟫ ≤ M z) →
    (∀ x, M x ≤ M o + b₀ → ‖x - o‖ ≤ R → |⟪p, x - o⟫| ≤ N) → N < κ * b₀ →
    κ * (M (o + Y) - M o) ≤
      max (κ * b₀) (max (⟪β - Y, Y⟫ / (1 - N / (κ * b₀))) (⟪β - Y, Y⟫ + N * ‖Y‖ / R))

/-- The sign step (iii), ball form: with `ρ = N/(κ b₀) < 1`,
`κ m ≤ max (κ b₀ max (1, |Y|/R), Z/(1 - ρ))`; where `|Y| ≤ R` this is
`κ m ≤ max (κ b₀, Z/(1 - ρ))`. -/
def SignPathThreeBallSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : E → ℝ) (o β p Y : E)
    (κ b₀ R N : ℝ),
    ConvexOn ℝ Set.univ M → 0 < κ → 0 < b₀ → 0 < R →
    (∀ z, M (o + Y) + ⟪κ⁻¹ • (β + p - Y), z - (o + Y)⟫ ≤ M z) →
    (∀ x, M x ≤ M o + b₀ → ‖x - o‖ ≤ R → |⟪p, x - o⟫| ≤ N) → N < κ * b₀ →
    κ * (M (o + Y) - M o) ≤
      max (κ * b₀ * max 1 (‖Y‖ / R)) (⟪β - Y, Y⟫ / (1 - N / (κ * b₀)))

/-- The lead inequality for a subgradient selection `ξ` of a convex `F` and an integrable cloud
`W`: `⟪g, u - o⟫ ≤ 2⟪g, y - o⟫ + F u + E F(o + 2rW) - 2 E F(y + rW)`, `g = E ξ(y + rW)`. -/
def Lead2Spec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : E → ℝ) (ξ : E → E) (W : Ω → E) (r : ℝ) (y o u : E),
    (∀ x z, F x + ⟪ξ x, z - x⟫ ≤ F z) →
    Integrable (fun ω => ξ (y + r • W ω)) μ →
    Integrable (fun ω => F (y + r • W ω)) μ →
    Integrable (fun ω => F (o + (2 * r) • W ω)) μ →
    ⟪∫ ω, ξ (y + r • W ω) ∂μ, u - o⟫ ≤
      2 * ⟪∫ ω, ξ (y + r • W ω) ∂μ, y - o⟫ + F u + (∫ ω, F (o + (2 * r) • W ω) ∂μ)
        - 2 * ∫ ω, F (y + r • W ω) ∂μ

end BcoDim.Lib
