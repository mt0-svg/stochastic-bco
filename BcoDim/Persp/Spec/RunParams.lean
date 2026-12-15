/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Run

/-!
# Interface: the arithmetic of one run at the solve's parameters

The real inequalities that turn Lemma "Mean square of a run", Lemma "Exit of a run" and Lemma "Levels of a run" into Lemma "A run at level j" and Lemma "Levels of a run" at the solve's
parameters (Lemmas F.10 and F.12 of the paper).

* `PSParamPosSpec`: signs and sizes of the constants under `Valid`: `λ, ρ, σ, Δ₀, V, Γ > 0`, `Δ₀² ≥ 16`,
  `0 ≤ β ≤ 1/24`, `0 ≤ β_M ≤ 1/48`, and at every level `0 < ε_j ≤ 1`, `η_j > 0`, `η_j ω ≤ 1`, `η_j V = ω ε_j/4`.
* `PSMSCondSpec` (Lemma "A run at level j", the mean square): with (B_j), `e^{-ω η_j N_j} Δ₀² + η_j V/ω + β²/ω² ≤ 3ε_j/4`.
* `PSExitCondSpec` (Lemma "A run at level j", the exit): with (G_j), (X_j), (D_j) and `λ' = log(4Δ₀²/ε_j) > 0`, the condition of
  `BcoDim.Lib.SadExitSpec` at `N = N_j` holds, and `e^{-λ'} = ε_j/(4Δ₀²)`.
* `PSDPSpec`: `P(q) ≥ 0` and `P'(q) ≤ (2 + ℓ) + ℓ P(q)` on `[0, 2]` for the penalty `q²/2 + q^ℓ`.
* `PSLevelCondSpec` (Lemma "Levels of a run", the constant): with `ℓ₁ = 2 + ℓ`, `ℓ₂ = ℓ` and `ε_j ≤ 1/K`, the per-step
  constant of `BcoDim.Lib.SadLevelSpec` is at most `4 + 3ℓZ₊`.

Junk values: none; every division is by a constant that `Valid` makes positive.
-/

@[expose] public section

namespace BcoDim.Persp

/-- Signs and sizes of the solve's constants. -/
def PSParamPosSpec : Prop :=
  ∀ P : PSParams, P.Valid →
    0 < P.lam ∧ 0 < P.ρ ∧ 0 < P.σ ∧ 0 < P.Δ0 ∧ 0 < P.V ∧ 0 < P.Γ ∧ 16 ≤ P.Δ0 ^ 2 ∧
    0 ≤ P.β ∧ P.β ≤ 1 / 24 ∧ 0 ≤ P.βM ∧ P.βM ≤ 1 / 48 ∧
    ∀ j : ℕ, 0 < P.ε j ∧ P.ε j ≤ 1 ∧ 0 < P.η j ∧ P.η j * P.ω ≤ 1 ∧ P.η j * P.V = P.ω * P.ε j / 4

/-- The mean square of Lemma "A run at level j": `e^{-ω η_j N_j} Δ₀² + η_j V/ω + β²/ω² ≤ 3ε_j/4` under (B_j). -/
def PSMSCondSpec : Prop :=
  ∀ (P : PSParams) (j : ℕ), P.Valid → P.β ^ 2 ≤ P.ω ^ 2 * P.ε j / 4 →
    Real.exp (-(P.ω * P.η j * (P.Nst j : ℝ))) * P.Δ0 ^ 2 + P.η j * P.V / P.ω + P.β ^ 2 / P.ω ^ 2 ≤
      3 * P.ε j / 4

/-- The exit of Lemma "A run at level j": the condition of Lemma "Exit of a run" at `N_j` and `λ' = log(4Δ₀²/ε_j)`, under (G_j), (X_j),
(D_j). -/
def PSExitCondSpec : Prop :=
  ∀ (P : PSParams) (j : ℕ), P.Valid → P.η j * P.Γ ≤ P.Δ0 →
    P.Lg j * (17 * P.ε j * P.Lg j + 16 * P.η j * P.Γ * P.Δ0 + P.η j ^ 2 * P.Γ ^ 2) ≤ P.Δ0 ^ 2 →
    P.ε j * P.Lg j / 4 + 9 * P.β * P.Δ0 * P.Lg j / P.ω ≤ P.Δ0 ^ 2 →
    0 < Real.log (4 * P.Δ0 ^ 2 / P.ε j) ∧
    Real.exp (-Real.log (4 * P.Δ0 ^ 2 / P.ε j)) = P.ε j / (4 * P.Δ0 ^ 2) ∧
    P.Δ0 ^ 2 + (P.Nst j : ℝ) * (P.η j ^ 2 * P.V + 8 * P.η j * P.β * P.Δ0) +
        √(2 * ((P.Nst j : ℝ) * (128 * P.η j ^ 2 * P.V * P.Δ0 ^ 2 + 2 * P.η j ^ 4 * P.Γ ^ 2 * P.V)) *
          Real.log (4 * P.Δ0 ^ 2 / P.ε j)) +
        (8 * P.η j * P.Γ * P.Δ0 + P.η j ^ 2 * P.Γ ^ 2) * Real.log (4 * P.Δ0 ^ 2 / P.ε j) / 3 ≤ 4 * P.Δ0 ^ 2

/-- The penalty is nonnegative on `[0, 2]` and its derivative is at most `(2 + ℓ) + ℓ P`. -/
def PSDPSpec : Prop :=
  ∀ (P : PSParams), P.Valid → ∀ q ∈ Set.Icc (0 : ℝ) 2,
    0 ≤ P.pen q ∧ psDP P q ≤ (2 + (P.ell : ℝ)) + (P.ell : ℝ) * P.pen q

/-- The per-step constant of Lemma "Levels of a run" at the solve's parameters is at most `4 + 3ℓZ₊`. -/
def PSLevelCondSpec : Prop :=
  ∀ (P : PSParams) (j : ℕ), P.Valid → P.ε j ≤ 1 / (P.K : ℝ) →
    P.βM + (2 + (P.ell : ℝ)) + (P.ell : ℝ) * (P.ω * (P.lam + 3 * P.Δ0) + P.b + P.β) +
        2 * (P.ell : ℝ) * (P.lam + 4 * P.Δ0) + 2 * P.σ * (P.ω / P.lam + (P.b + P.β) / P.lam ^ 2) +
        4 * P.σ / P.lam + 2 * P.η j * P.V * P.σ / P.lam ^ 3 + P.η j * P.V * √P.σ / P.lam ^ 2 ≤
      4 + 3 * (P.ell : ℝ) * P.Zp

end BcoDim.Persp
