/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.Defs

@[expose] public section

/-!
# Interface: the frame of the count's step

* `ReflectProxSpec` (the reflected proximal bound): for the proximal map `T` of a function on a subspace,
  in subgradient form, `‖θ - 2T(θ + q)‖ ≤ ‖θ‖ + 2‖T(q)‖` (the reflected resolvent is nonexpansive).
* `SignStageSpec` (the sign bound of one stage with `ω = 0`, as in the energy lemma): the
  sign term of the solve's output `T = Y + ς̄ + ς^c` against the exact one at `Y`, with the martingale increment
  `⟪θ - 2Y - 2ς̄, ς^c⟫` and its weight's norm.
* `SumByPartsSpec`: summation by parts against a nondecreasing nonnegative weight,
  `|Σ_{j≤k} A_j X_j| ≤ 2 A_k max_{i≤k} |S_i|`.
* `SumMonoSpec`: `Σ_{j≤k} A_j d_j ≤ A_k Σ_{j≤k} d_j` for a nondecreasing weight and `d ≥ 0`.
-/

open scoped RealInnerProductSpace

open Finset

namespace BcoDim.Count

/-- The reflected proximal bound: `y₁` is the proximal point at `θ + q` and `y₂` the proximal point at `q` of `Ψ`
on the subspace `V` (subgradient form); then `‖θ - 2 y₁‖ ≤ ‖θ‖ + 2‖y₂‖`. -/
def ReflectProxSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (V : Submodule ℝ E) (Ψ : E → ℝ) (θ q y₁ y₂ : E),
    y₁ ∈ V → y₂ ∈ V →
    (∀ y ∈ V, Ψ y₁ + ⟪θ + q - y₁, y - y₁⟫ ≤ Ψ y) →
    (∀ y ∈ V, Ψ y₂ + ⟪q - y₂, y - y₂⟫ ≤ Ψ y) →
    ‖θ - (2 : ℝ) • y₁‖ ≤ ‖θ‖ + 2 * ‖y₂‖

/-- The sign bound of one stage with `ω = 0`: for the output `T = Y + ς̄ + ς^c` and `‖θ - 2Y‖ ≤ Γ`,
`⟪θ - T, T⟫ ≥ ⟪θ - Y, Y⟫ + ⟪θ - 2Y - 2ς̄, ς^c⟫ - ‖ς^c‖² - Γ‖ς̄‖ - ‖ς̄‖²` and `‖θ - 2Y - 2ς̄‖ ≤ Γ + 2‖ς̄‖`. -/
def SignStageSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (θ Y sb sc : E) (Γ : ℝ),
    ‖θ - (2 : ℝ) • Y‖ ≤ Γ →
    ⟪θ - Y, Y⟫ + ⟪θ - (2 : ℝ) • Y - (2 : ℝ) • sb, sc⟫ - ‖sc‖ ^ 2 - Γ * ‖sb‖ - ‖sb‖ ^ 2 ≤
        ⟪θ - (Y + sb + sc), Y + sb + sc⟫ ∧
      ‖θ - (2 : ℝ) • Y - (2 : ℝ) • sb‖ ≤ Γ + 2 * ‖sb‖

/-- Summation by parts: for `0 ≤ A₀ ≤ A₁ ≤ ... ≤ A_k` and partial sums `S_i = Σ_{j≤i} X_j` with `|S_i| ≤ B` for
`i ≤ k`, `|Σ_{j≤k} A_j X_j| ≤ 2 A_k B`. -/
def SumByPartsSpec : Prop :=
  ∀ (k : ℕ) (A X : ℕ → ℝ) (B : ℝ), 0 ≤ A 0 → (∀ i < k, A i ≤ A (i + 1)) →
    (∀ i ≤ k, |∑ j ∈ range (i + 1), X j| ≤ B) →
    |∑ j ∈ range (k + 1), A j * X j| ≤ 2 * A k * B

/-- A nondecreasing weight against nonnegative terms: `Σ_{j≤k} A_j d_j ≤ A_k Σ_{j≤k} d_j`. -/
def SumMonoSpec : Prop :=
  ∀ (k : ℕ) (A d : ℕ → ℝ), (∀ i < k, A i ≤ A (i + 1)) → (∀ j ≤ k, 0 ≤ d j) →
    ∑ j ∈ range (k + 1), A j * d j ≤ A k * ∑ j ∈ range (k + 1), d j

end BcoDim.Count
