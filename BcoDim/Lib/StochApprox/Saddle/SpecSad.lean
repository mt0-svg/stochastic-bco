/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.Persp.SpecOp
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The saddle function of the perspective problem: statements

The saddle function (7) of the perspective problem (1), on `X₂ = C × [0, 2]` with `C = perspCone K λ`, and its
operator `F = (∇_p L, ∂_z L, -∂_q L)`:

`L(p, z, q) = ½ |Π_V (p - a)|² + (ρ/2) |Π_U p|² + (ω/2) z² + z (b + q (M(p/z) - B) - P(q))`,

`F(p, z, q) = (Π_V (p - a) + ρ Π_U p + q ∇M(w), ω z + b + q (M(w) - B - ⟪∇M(w), w⟫) - P(q), -z (M(w) - B - P'(q)))`
at `w = p/z`, with a gradient field `gM` of `M` (the subgradient inequality `M w + ⟪gM w, w' - w⟫ ≤ M w'`) and the
derivative `dP` of `P`. The metric (14) is `‖x‖²_M = |Π_V p|² + ρ |Π_U p|² + z² + σ q²` (`sadNormSq`), and `F`
pairs with a vector of `E × ℝ × ℝ` coordinate by coordinate (`sadPair`).

* `SadSpec` (Lemmas F.1 and F.2 of the paper, in the form Lemma F.8 of the paper uses them): at a minimiser `u⋆ = (p⋆, z⋆)` of problem (1) on the cone, the maximiser `q⋆` of
  `q (M(p⋆/z⋆) - B) - P(q)` on `[0, 2]` exists, and `x⋆ = (u⋆, q⋆)` satisfies
  `⟪F(x), x - x⋆⟫ ≥ ω ‖x - x⋆‖²_M` for every `x ∈ X₂`, when `ω ≤ 1` and `ω σ ≤ λ`. This is the variational
  inequality at the saddle point added to the strong monotonicity of `F`; the saddle point comes from the minimiser of
  (1) by a one-sided derivative along segments (the maximiser in `q` is unique and `1`-Lipschitz in the level, so
  Sion's theorem is not needed).
* `SadDistSpec` (the distance part of Lemma "The point x⋆"): from (5) of Lemma "Perspective operation",
  `‖(0, λ, 0) - x⋆‖²_M ≤ (6 C_a² + 16)/ω` and `|Π_V p⋆|² ≤ 4 C_a² + 6` when `|a| ≤ C_a`, `b, λ ≤ 1`,
  `0 < ω ≤ 1` and `σ ≤ 1`.
* `SadConvexSpec`: the first-order inequality of `L(·, ·, q)` in `(p, z)` at `z, z' > 0`, `q ≥ 0`, with the modulus
  `ω` in the metric: `L(p', z', q) ≥ L(p, z, q) + ⟪F_p, p' - p⟫ + F_z (z' - z) + (ω/2) ‖(p' - p, z' - z, 0)‖²_M`
  (the perspective of the convex `q (M - B)` has the gradient `(q ∇M(w), q (M(w) - B - ⟪∇M(w), w⟫))`).
* `SadConcaveSpec`: the first-order inequality of `L(p, z, ·)` on `[0, 2]` with the modulus `z`:
  `L(p, z, q') ≤ L(p, z, q) - F_q (q' - q) - (z/2)(q' - q)²`.

Each `...Spec` is a closed statement, every variable bound; a proof file proves `theorem foo : FooSpec`.

Junk values: `z⁻¹ • p` is read at `z ≥ λ > 0`; the operator is read on `X₂` only.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The saddle function (7) at `x = (p, z, q)`. -/
noncomputable def sadL (U : Submodule ℝ E) [U.HasOrthogonalProjection] (M : E → ℝ) (P : ℝ → ℝ) (B b ρ ω : ℝ) (a : E)
    (x : E × ℝ × ℝ) : ℝ :=
  1 / 2 * ‖Uᗮ.starProjection (x.1 - a)‖ ^ 2 + ρ / 2 * ‖U.starProjection x.1‖ ^ 2 + ω / 2 * x.2.1 ^ 2 +
    x.2.1 * (b + x.2.2 * (M (x.2.1⁻¹ • x.1) - B) - P x.2.2)

/-- The operator `F = (∇_p L, ∂_z L, -∂_q L)` of the saddle function, with the gradient field `gM` of `M` and the
derivative `dP` of `P`. -/
noncomputable def sadF (U : Submodule ℝ E) [U.HasOrthogonalProjection] (M : E → ℝ) (gM : E → E) (P dP : ℝ → ℝ)
    (B b ρ ω : ℝ) (a : E) (x : E × ℝ × ℝ) : E × ℝ × ℝ :=
  (Uᗮ.starProjection (x.1 - a) + ρ • U.starProjection x.1 + x.2.2 • gM (x.2.1⁻¹ • x.1),
    ω * x.2.1 + b + x.2.2 * (M (x.2.1⁻¹ • x.1) - B - ⟪gM (x.2.1⁻¹ • x.1), x.2.1⁻¹ • x.1⟫) - P x.2.2,
    -(x.2.1 * (M (x.2.1⁻¹ • x.1) - B - dP x.2.2)))

/-- The pairing of a dual vector `g` with a vector `x` of `E × ℝ × ℝ`. -/
def sadPair (g x : E × ℝ × ℝ) : ℝ := ⟪g.1, x.1⟫ + g.2.1 * x.2.1 + g.2.2 * x.2.2

/-- The squared metric (14): `‖x‖²_M = |Π_V p|² + ρ |Π_U p|² + z² + σ q²`. -/
noncomputable def sadNormSq (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ σ : ℝ) (x : E × ℝ × ℝ) : ℝ :=
  ‖Uᗮ.starProjection x.1‖ ^ 2 + ρ * ‖U.starProjection x.1‖ ^ 2 + x.2.1 ^ 2 + σ * x.2.2 ^ 2

end Defs

/-- Lemmas "The point x⋆" and "Strong monotonicity at x⋆", as Lemma "Mean square of a run" uses them: at a minimiser `u⋆` of problem (1) on the cone there is a
maximiser `q⋆ ∈ [0, 2]` of `q (M(p⋆/z⋆) - B) - P(q)`, and `x⋆ = (u⋆, q⋆)` satisfies
`ω ‖x - x⋆‖²_M ≤ ⟪F(x), x - x⋆⟫` on `C × [0, 2]`. -/
def SadSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E)
    (K : Set E) (M : E → ℝ) (gM : E → E) (P dP : ℝ → ℝ) (B b ρ ω lam σ : ℝ) (a : E) (u : E × ℝ),
    Convex ℝ K → (∀ w w', M w + ⟪gM w, w' - w⟫ ≤ M w') → Continuous M → Continuous gM →
    (∀ q ∈ Set.Icc (0 : ℝ) 2, HasDerivAt P (dP q) q) →
    (∀ q ∈ Set.Icc (0 : ℝ) 2, ∀ q' ∈ Set.Icc (0 : ℝ) 2, P q + dP q * (q' - q) + (q' - q) ^ 2 / 2 ≤ P q') →
    0 < ρ → 0 < ω → ω ≤ 1 → 0 < lam → 0 < σ → ω * σ ≤ lam →
    u ∈ perspCone K lam → (∀ y ∈ perspCone K lam, perspObj U M P B b ρ ω a u ≤ perspObj U M P B b ρ ω a y) →
    ∃ q ∈ Set.Icc (0 : ℝ) 2, (∀ q' ∈ Set.Icc (0 : ℝ) 2,
        q' * (M (u.2⁻¹ • u.1) - B) - P q' ≤ q * (M (u.2⁻¹ • u.1) - B) - P q) ∧
      ∀ x : E × ℝ × ℝ, (x.1, x.2.1) ∈ perspCone K lam → x.2.2 ∈ Set.Icc (0 : ℝ) 2 →
        ω * sadNormSq U ρ σ (x - (u.1, u.2, q)) ≤ sadPair (sadF U M gM P dP B b ρ ω a x) (x - (u.1, u.2, q))

/-- The distance part of Lemma "The point x⋆": from (5) of Lemma "Perspective operation" at the minimiser `u⋆` and any `q⋆ ∈ [0, 2]`, the start
`x₀ = (0, λ, 0)` is within `((6 C_a² + 16)/ω)^{1/2}` of `x⋆` in the metric, and `|Π_V p⋆|² ≤ 4 C_a² + 6`. -/
def SadDistSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E)
    (K : Set E) (M : E → ℝ) (P : ℝ → ℝ) (B b ρ ω lam CP σ Ca : ℝ) (a : E) (u : E × ℝ) (q : ℝ),
    PerspData K M P B b ρ ω lam CP → ω ≤ 1 → b ≤ 1 → lam ≤ 1 → σ ≤ 1 → 0 ≤ σ → ‖a‖ ≤ Ca →
    u ∈ perspCone K lam → (∀ y ∈ perspCone K lam, perspObj U M P B b ρ ω a u ≤ perspObj U M P B b ρ ω a y) →
    q ∈ Set.Icc (0 : ℝ) 2 →
    sadNormSq U ρ σ (((0 : E), lam, (0 : ℝ)) - (u.1, u.2, q)) ≤ (6 * Ca ^ 2 + 16) / ω ∧
      ‖Uᗮ.starProjection u.1‖ ^ 2 ≤ 4 * Ca ^ 2 + 6

/-- The first-order inequality of `L` in `(p, z)` at `z, z' > 0` and `q ≥ 0`, with the modulus `ω` in the metric. -/
def SadConvexSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E)
    (M : E → ℝ) (gM : E → E) (P dP : ℝ → ℝ) (B b ρ ω : ℝ) (a : E) (x x' : E × ℝ × ℝ),
    (∀ w w', M w + ⟪gM w, w' - w⟫ ≤ M w') → 0 ≤ ρ → 0 ≤ ω → ω ≤ 1 → 0 < x.2.1 → 0 < x'.2.1 → 0 ≤ x.2.2 →
    x'.2.2 = x.2.2 →
    sadL U M P B b ρ ω a x + ⟪(sadF U M gM P dP B b ρ ω a x).1, x'.1 - x.1⟫ +
        (sadF U M gM P dP B b ρ ω a x).2.1 * (x'.2.1 - x.2.1) + ω / 2 * sadNormSq U ρ 0 (x' - x) ≤
      sadL U M P B b ρ ω a x'

/-- The first-order inequality of `L` in `q` on `[0, 2]`, with the modulus `z`. -/
def SadConcaveSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E)
    (M : E → ℝ) (gM : E → E) (P dP : ℝ → ℝ) (B b ρ ω : ℝ) (a : E) (x x' : E × ℝ × ℝ),
    (∀ q ∈ Set.Icc (0 : ℝ) 2, ∀ q' ∈ Set.Icc (0 : ℝ) 2, P q + dP q * (q' - q) + (q' - q) ^ 2 / 2 ≤ P q') →
    0 ≤ x.2.1 → x.2.2 ∈ Set.Icc (0 : ℝ) 2 → x'.2.2 ∈ Set.Icc (0 : ℝ) 2 → x'.1 = x.1 → x'.2.1 = x.2.1 →
    sadL U M P B b ρ ω a x' ≤
      sadL U M P B b ρ ω a x - (sadF U M gM P dP B b ρ ω a x).2.2 * (x'.2.2 - x.2.2) -
        x.2.1 / 2 * (x'.2.2 - x.2.2) ^ 2

end BcoDim.Lib
