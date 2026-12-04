/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The iteration driven by the coordinates of a finite product: statements

The iteration of the stochastic gradient descent, `X 1 = 0`,
`X (t+1) = X t - (t + t_s)⁻¹ (X t - a + γ t)`, where the estimate of step `t` is `orc (X t) (ω (k₀ + t - 1))` for
`1 ≤ t ≤ n` (a fresh coordinate of `ω ∈ Fin T → Ξ` per step) and the mean field `G (X t)` after step `n`. Under the
product `pi ρ` of probability measures, with `orc x` of mean `G x` and second moment at most `ν²` under every `ρ k`,
the hypotheses of `SgdSpec` hold for every `t`: the estimates are square integrable with second moment at most `ν²`
and orthogonal to every `X t - x` after removing their mean field. The iterate `X t` reads only the coordinates
`k₀, ..., k₀ + t - 2`, so runs on disjoint blocks are independent, and the orthogonality is the mean of the
estimate at the coordinate `k₀ + t - 1`, which `X t` does not read (Fubini at that coordinate).

Junk values: the estimate at `t = 0` is `G (X 0)` (the guard `1 ≤ t` avoids the truncated `k₀ + t - 1`), and steps
past the end of the product use the mean field; the bound `‖G x‖ ≤ ν` is a hypothesis (it follows from the two
moment hypotheses when `T ≥ 1`).
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The estimate of step `t` at the point `x`: `orc x (ω (k₀ + t - 1))` at the steps `1 ≤ t ≤ n` inside the product,
the mean field `G x` otherwise. -/
noncomputable def piGrad {Ξ E : Type} {T : ℕ} (orc : E → Ξ → E) (G : E → E) (k₀ n : ℕ) (ω : Fin T → Ξ) (t : ℕ)
    (x : E) : E :=
  if h : 1 ≤ t ∧ t ≤ n ∧ k₀ + t - 1 < T then orc x (ω ⟨k₀ + t - 1, h.2.2⟩) else G x

/-- The iteration `X 1 = 0`, `X (t+1) = X t - (t + t_s)⁻¹ (X t - a + γ t)` with the estimates `piGrad`. -/
noncomputable def piRun {Ξ E : Type} [NormedAddCommGroup E] [Module ℝ E] {T : ℕ} (orc : E → Ξ → E) (G : E → E)
    (a : E) (ts k₀ n : ℕ) (ω : Fin T → Ξ) : ℕ → E
  | 0 => 0
  | t + 1 =>
    if t = 0 then 0 else
      piRun orc G a ts k₀ n ω t - (((t + ts : ℕ) : ℝ))⁻¹ •
        (piRun orc G a ts k₀ n ω t - a + piGrad orc G k₀ n ω t (piRun orc G a ts k₀ n ω t))

/-- The iteration driven by the coordinates of a finite product satisfies the hypotheses of `SgdSpec`, and its
iterate `t` reads only the coordinates `k₀, ..., k₀ + t - 2`. -/
def SgdPiSpec : Prop :=
  ∀ (Ξ : Type) [MeasurableSpace Ξ] (T : ℕ) (ρ : Fin T → Measure Ξ) [∀ k, IsProbabilityMeasure (ρ k)]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (orc : E → Ξ → E) (G : E → E) (a : E) (ν : ℝ) (ts k₀ n : ℕ),
    Measurable (fun p : E × Ξ => orc p.1 p.2) → Measurable G → (∀ x, ‖G x‖ ≤ ν) →
    (∀ k x, MemLp (orc x) 2 (ρ k)) → (∀ k x, ∫ p, orc x p ∂(ρ k) = G x) →
    (∀ k x, ∫ p, ‖orc x p‖ ^ 2 ∂(ρ k) ≤ ν ^ 2) →
    (∀ t, Measurable fun ω : Fin T → Ξ => piRun orc G a ts k₀ n ω t) ∧
    (∀ t (ω ω' : Fin T → Ξ), (∀ j : Fin T, k₀ ≤ (j : ℕ) → (j : ℕ) + 1 < k₀ + t → ω j = ω' j) →
      piRun orc G a ts k₀ n ω t = piRun orc G a ts k₀ n ω' t) ∧
    (∀ t, MemLp (fun ω => piGrad orc G k₀ n ω t (piRun orc G a ts k₀ n ω t)) 2 (Measure.pi ρ)) ∧
    (∀ t, ∫ ω, ‖piGrad orc G k₀ n ω t (piRun orc G a ts k₀ n ω t)‖ ^ 2 ∂(Measure.pi ρ) ≤ ν ^ 2) ∧
    (∀ t, MemLp (fun ω => G (piRun orc G a ts k₀ n ω t)) 2 (Measure.pi ρ)) ∧
    ∀ t, 1 ≤ t → ∀ x : E, ∫ ω, ⟪piGrad orc G k₀ n ω t (piRun orc G a ts k₀ n ω t) - G (piRun orc G a ts k₀ n ω t),
      piRun orc G a ts k₀ n ω t - x⟫ ∂(Measure.pi ρ) = 0

end BcoDim.Lib
