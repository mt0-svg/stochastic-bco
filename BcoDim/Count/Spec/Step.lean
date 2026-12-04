/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Smooth

@[expose] public section

/-!
# Interface: one step of the accelerated method with the leaderless peel

The step of the run, on variables: from the iterates `x₋₋`, `x₋` and the mirror point `z`, the query `y`,
the span `S`, the estimate `ĝ` with error `e = ĝ - ∇Φ(y)` and the solve's output `T ∈ S^⊥`, the step
`g = Π_S ĝ - T`, the new iterate `x = y - γ_a g` and the new mirror point `z' = z - a g`. The sign term is
`⟪θ* - T, T⟫` with `θ* = -Π_{S^⊥} ∇Φ(y)`. `Φ` is `1/(2γ_a)`-smooth (`FirstOrder`), `γ_a = R₀²/(2G)`, and the span's
error is `D ‖Π_S e‖ ≤ b_S G` ((S3)).

* `energyAt`, `potentialAt`: the energy `Φ(x) - f⋆ + ‖x - x₋‖²/(2γ_a)` and the potential `A (Φ(x) - Φ(u)) + ‖z - u‖²/2`.
* `GradBoundSpec`: the energy before the stage at most `E_max G` gives `R₀ ‖∇Φ(y)‖ ≤ 2 E_max^{1/2} G`,
  `‖x₋ - x₋₋‖ ≤ R₀ E_max^{1/2}` and `Φ(y) - f⋆ ≤ 2 E_max G`, for `y - x₋ = β (x₋ - x₋₋)`, `|β| ≤ 1`.
* `EnergyStageSpec` (the energy identity, with CountStep's identities and the span's bounds):
  `E' + (γ_a/4)‖g‖² ≤ E - γ_a ⟪θ* - T, T⟫ + (R₀/D)(2 b_S E_max^{1/2} + (b_S²/2) R₀/D) G`.
* `PotStageSpec` (the potential identity, with CountStep's identities and the decomposition of the potential lemma):
  `P' ≤ P + A'((R₀/D)(b_S E_max^{1/2} + (b_S²/2) R₀/D) G - γ_a ⟪θ* - T, T⟫)
  + a (⟪-Π_{S^⊥} ĝ - T, u⟫ + (b_F + b_S (1 + ζ)) G)`, for `⟪e, u⟫ ≤ b_F G`, `‖u‖ ≤ D` and `‖z - u‖ ≤ ζ D`.
-/

open scoped RealInnerProductSpace

namespace BcoDim.Count

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The energy `Φ(x) - f⋆ + ‖x - x₋‖²/(2γ_a)`. -/
noncomputable def energyAt (Φ : E → ℝ) (fs γa : ℝ) (x xm : E) : ℝ := Φ x - fs + ‖x - xm‖ ^ 2 / (2 * γa)

/-- The potential `A (Φ(x) - Φ(u)) + ‖z - u‖²/2`. -/
noncomputable def potentialAt (Φ : E → ℝ) (A : ℝ) (u x z : E) : ℝ := A * (Φ x - Φ u) + ‖z - u‖ ^ 2 / 2

end Defs

/-- The bounds that the energy before a stage gives at the stage's query. -/
def GradBoundSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : E → ℝ) (grad : E → E) (xmm xm y : E)
    (fs γa G R0 Emax β : ℝ),
    FirstOrder Φ grad (1 / (2 * γa)) → (∀ x, fs ≤ Φ x) → 0 < G → 0 < R0 → γa = R0 ^ 2 / (2 * G) → 0 ≤ Emax →
    y - xm = β • (xm - xmm) → |β| ≤ 1 → energyAt Φ fs γa xm xmm ≤ Emax * G →
    R0 * ‖grad y‖ ≤ 2 * √Emax * G ∧ ‖xm - xmm‖ ≤ R0 * √Emax ∧ Φ y - fs ≤ 2 * Emax * G

/-- The energy step of a stage with the leaderless peel. -/
def EnergyStageSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Submodule ℝ E)
    (Φ : E → ℝ) (grad : E → E) (xmm xm y gh T : E) (fs γa G R0 D Emax bS β : ℝ),
    FirstOrder Φ grad (1 / (2 * γa)) → 0 < G → 0 < R0 → 0 < D → γa = R0 ^ 2 / (2 * G) → 0 ≤ Emax → 0 ≤ bS →
    y - xm = β • (xm - xmm) → |β| ≤ 1 → xm - xmm ∈ S → T ∈ Sᗮ →
    D * ‖S.starProjection (gh - grad y)‖ ≤ bS * G →
    R0 * ‖grad y‖ ≤ 2 * √Emax * G → ‖xm - xmm‖ ≤ R0 * √Emax →
    energyAt Φ fs γa (y - γa • (S.starProjection gh - T)) xm + γa / 4 * ‖S.starProjection gh - T‖ ^ 2 ≤
      energyAt Φ fs γa xm xmm - γa * ⟪-Sᗮ.starProjection (grad y) - T, T⟫
        + R0 / D * (2 * bS * √Emax + bS ^ 2 / 2 * (R0 / D)) * G

/-- The potential step of a stage with the leaderless peel. -/
def PotStageSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Submodule ℝ E)
    (Φ : E → ℝ) (grad : E → E) (xm y z u gh T : E) (γa G R0 D Emax bS bF ζ A A' a : ℝ),
    FirstOrder Φ grad (1 / (2 * γa)) → 0 < G → 0 < R0 → 0 < D → γa = R0 ^ 2 / (2 * G) → 0 ≤ Emax → 0 ≤ bS →
    0 ≤ ζ → 0 ≤ A → 0 ≤ a → A' = A + a → a ^ 2 = γa * A' → A' • y = A • xm + a • z →
    z ∈ S → T ∈ Sᗮ →
    D * ‖S.starProjection (gh - grad y)‖ ≤ bS * G → ⟪gh - grad y, u⟫ ≤ bF * G → ‖u‖ ≤ D → ‖z - u‖ ≤ ζ * D →
    R0 * ‖grad y‖ ≤ 2 * √Emax * G →
    potentialAt Φ A' u (y - γa • (S.starProjection gh - T)) (z - a • (S.starProjection gh - T)) ≤
      potentialAt Φ A u xm z
        + A' * (R0 / D * (bS * √Emax + bS ^ 2 / 2 * (R0 / D)) * G - γa * ⟪-Sᗮ.starProjection (grad y) - T, T⟫)
        + a * (⟪-Sᗮ.starProjection gh - T, u⟫ + (bF + bS * (1 + ζ)) * G)

end BcoDim.Count
