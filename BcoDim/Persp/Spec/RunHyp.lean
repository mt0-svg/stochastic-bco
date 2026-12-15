/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Run

/-!
# Interface: Lemma "Moments of the estimate", the rows of a step

The pieces of Lemma "Moments of the estimate" (Lemma F.7 of the paper) and of the penalty's facts that turn Lemma "One read" into the
hypotheses `BcoDim.Lib.SadRunHyp` of a run at the solve's parameters (`PSRunHypSpec`). A step at the state
`x = (p, z, q)` with the read `r = (M̃, m̃)` is `g = (Π_V(p - a) + ρ Π_U p + q m̃, ω z + b + q (M̃ - B - ⟪m̃, w⟫) - P(q),
-z (M̃ - B - P'(q)))` with `w = p/z`; its dual norm is the sum of the four rows `|Π_V g_p|²`, `|Π_U g_p|²/ρ`, `g_z²`,
`g_q²/σ`.

* `PSRowsBoundSpec`: the almost sure bound of the four rows from bounds on the read (`Γ`).
* `PSRowsSqSpec`: the pointwise bound of the four rows by squares of the read, whose means give `V`.
* `PSRowsBiasSpec`: the bias of a step paired with `y`, from the biases of the read, in the metric of `y` (`β`).
* `PSPenFactsSpec`: the penalty `P(q) = q²/2 + q^ℓ` has derivative `psDP`, is `1`-strongly convex on `[0, 2]`, and on
  `[0, 2]`: `0 ≤ P ≤ 2 + 4H₁`, `0 ≤ P' ≤ 2 + 2ℓH₁`, `H₁ ≤ P'(2)`, `P'(2) - P'(q) ≤ (1 + ℓ²H₁)(2 - q)`.

Junk values: `x.2.1⁻¹ • x.1` at `z = 0` is `0`; the hypotheses `0 < ρ`, `0 < σ` make the divisions and roots honest.
-/

@[expose] public section

open scoped RealInnerProductSpace

open BcoDim.Lib

namespace BcoDim.Persp

/-- The almost sure bound of a step in the dual metric, row by row (Lemma "Moments of the estimate", `Γ`). -/
def PSRowsBoundSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E)
    (pen dP : ℝ → ℝ) (B b ρ ω σ Δ0 Ca Z Pm Dm H G1 G2 G3 : ℝ) (a : E) (x : E × ℝ × ℝ) (r : ℝ × E),
    0 < ρ → 0 < σ → 0 ≤ ω → ω ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ x.2.1 → x.2.1 ≤ Z → 0 ≤ x.2.2 → x.2.2 ≤ 2 →
    ‖Uᗮ.starProjection x.1‖ ≤ 3 * Δ0 → ρ * ‖U.starProjection x.1‖ ^ 2 ≤ (3 * Δ0) ^ 2 → ‖a‖ ≤ Ca →
    0 ≤ pen x.2.2 → pen x.2.2 ≤ Pm → |dP x.2.2| ≤ Dm →
    |r.1 - B| ≤ H → ‖r.2‖ ≤ G1 → ‖U.starProjection r.2‖ ≤ G2 → |⟪r.2, x.2.1⁻¹ • x.1⟫| ≤ G3 →
    sadDualSq U ρ σ (sadG U pen dP B b ρ ω a x r) ≤
      (3 * Δ0 + Ca + 2 * G1) ^ 2 + (3 * Δ0 + 2 * G2 / √ρ) ^ 2 + (Z + 1 + Pm + 2 * H + 2 * G3) ^ 2 +
        Z ^ 2 / σ * (H + Dm) ^ 2

/-- The second moment of a step in the dual metric, row by row, pointwise in the read (Lemma "Moments of the estimate", `V`). -/
def PSRowsSqSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E)
    (pen dP : ℝ → ℝ) (B b ρ ω σ Δ0 Ca Z Pm Dm : ℝ) (a : E) (x : E × ℝ × ℝ) (r : ℝ × E),
    0 < ρ → 0 < σ → 0 ≤ ω → ω ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ x.2.1 → x.2.1 ≤ Z → 0 ≤ x.2.2 → x.2.2 ≤ 2 →
    ‖Uᗮ.starProjection x.1‖ ≤ 3 * Δ0 → ρ * ‖U.starProjection x.1‖ ^ 2 ≤ (3 * Δ0) ^ 2 → ‖a‖ ≤ Ca →
    0 ≤ pen x.2.2 → pen x.2.2 ≤ Pm → |dP x.2.2| ≤ Dm →
    sadDualSq U ρ σ (sadG U pen dP B b ρ ω a x r) ≤
      2 * (3 * Δ0 + Ca) ^ 2 + 8 * ‖r.2‖ ^ 2 + 2 * (3 * Δ0) ^ 2 + 8 * ‖U.starProjection r.2‖ ^ 2 / ρ +
        4 * ((Z + 1) ^ 2 + Pm ^ 2 + 4 * (r.1 - B) ^ 2 + 4 * ⟪r.2, x.2.1⁻¹ • x.1⟫ ^ 2) +
        2 * Z ^ 2 / σ * ((r.1 - B) ^ 2 + Dm ^ 2)

/-- The bias of a step paired with a direction `y`: with `A₁` the bias of the gradient read along `y_p`, `A₂` the bias
of the value read and `A₃` the bias of the gradient read along `w`, the pairing's bias is at most
`(2 c₁ (1 + ρ^{-1/2}) + 2 β_M + 2 c₁ G + Z β_M σ^{-1/2}) ‖y‖` (Lemma "Moments of the estimate", `β`). -/
def PSRowsBiasSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E)
    (ρ σ z q Z c1 βM G A1 A2 A3 : ℝ) (y : E × ℝ × ℝ),
    0 < ρ → 0 < σ → 0 ≤ z → z ≤ Z → 0 ≤ q → q ≤ 2 → 0 ≤ c1 → 0 ≤ G →
    |A1| ≤ c1 * ‖y.1‖ → |A2| ≤ βM → |A3| ≤ c1 * G →
    |q * A1 + q * y.2.1 * A2 - q * y.2.1 * A3 - z * y.2.2 * A2| ≤
      (2 * c1 * (1 + 1 / √ρ) + 2 * βM + 2 * c1 * G + Z * βM / √σ) * √(sadNormSq U ρ σ y)

/-- The penalty's facts at the solve's parameters. -/
def PSPenFactsSpec : Prop :=
  ∀ P : PSParams, P.Valid →
    (∀ q : ℝ, HasDerivAt P.pen (psDP P q) q) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 2, ∀ q' ∈ Set.Icc (0 : ℝ) 2,
      P.pen q + psDP P q * (q' - q) + (q' - q) ^ 2 / 2 ≤ P.pen q') ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P.pen q ∧ P.pen q ≤ 2 + 4 * P.H1) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ psDP P q ∧ psDP P q ≤ 2 + 2 * (P.ell : ℝ) * P.H1) ∧
    P.H1 ≤ psDP P 2 ∧
    ∀ q ∈ Set.Icc (0 : ℝ) 2, psDP P 2 - psDP P q ≤ (1 + (P.ell : ℝ) ^ 2 * P.H1) * (2 - q)

end BcoDim.Persp
