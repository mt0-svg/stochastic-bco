/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Tactic.Positivity.Finset

/-!
# Dual averaging, strongly convex stochastic gradient, the level identity, randomised telescoping:
statements

The deterministic and real-sequence parts of the solve's iteration: the iteration
`X (t+1) = X t - (X t - a + γ t)/(t + ts)` from `X 1 = 0` is a dual average (Nesterov's dual
averaging); the rate `Q/(t + ts)` and the regret `ts ρ₁/2 + G²(1 + log N)/2` of strongly convex
stochastic gradient descent on real sequences (Hazan, Agarwal and Kale, Machine Learning 2007;
Rakhlin, Shamir and Sridharan, ICML 2012); the identity of the level of a proximal step; the
randomised telescoping estimator (the single-term estimator of McLeish, Monte Carlo Methods
Appl. 2011, and of Rhee and Glynn, Oper. Res. 2015) with a level of law `2^{-(l+1)}` truncated at
`L`, its unbiasedness and its moments.

Each `...Spec` is a closed statement, every variable bound; a proof file proves
`theorem foo : FooSpec`.

Junk values: the denominators are `t + ts` with `1 ≤ t` (a natural number at least `1`) and
`t - 1 + ts` with `2 ≤ t`; `Real.log 0 = 0` makes the regret bound at `N = 0` read `0 ≤ ...`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- Dual averaging: the iteration `X (t+1) = X t - (X t - a + γ t)/(t + ts)` from `X 1 = 0`
satisfies `(t + ts) X (t+1) = t a - ∑_{s ≤ t} γ s`. -/
def DualAveragingSpec : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (a : E) (γ X : ℕ → E) (ts : ℕ), X 1 = 0 →
    (∀ t, 1 ≤ t → X (t + 1) = X t - (((t + ts : ℕ) : ℝ))⁻¹ • (X t - a + γ t)) →
    ∀ t, 1 ≤ t → (((t + ts : ℕ) : ℝ)) • X (t + 1) = (t : ℝ) • a - ∑ s ∈ Finset.Icc 1 t, γ s

/-- The rate of strongly convex stochastic gradient descent on real sequences: the recursion
`r (t+1) ≤ (1 - 2/(t + ts)) r t + G²/(t + ts)²` gives `r (t+1) ≤ Q/(t + ts)`. -/
def SgdRateSpec : Prop :=
  ∀ (r : ℕ → ℝ) (G2sq Q : ℝ) (ts : ℕ), 0 ≤ G2sq → G2sq ≤ Q → (∀ t, 0 ≤ r t) →
    (ts : ℝ) * r 1 ≤ Q →
    (∀ t, 1 ≤ t → r (t + 1) ≤
      (1 - 2 / ((t + ts : ℕ) : ℝ)) * r t + G2sq / ((t + ts : ℕ) : ℝ) ^ 2) →
    ∀ t, 1 ≤ t → r (t + 1) ≤ Q / ((t + ts : ℕ) : ℝ)

/-- The regret of strongly convex stochastic gradient descent on real sequences: the one-step
bounds telescope. -/
def SgdRegretSpec : Prop :=
  ∀ (d ρ : ℕ → ℝ) (G2sq : ℝ) (ts N : ℕ), 0 ≤ G2sq → (∀ t, 0 ≤ ρ t) →
    (∀ t, 1 ≤ t → d t ≤ ((((t + ts : ℕ) : ℝ)) - 1) / 2 * ρ t
        - ((t + ts : ℕ) : ℝ) / 2 * ρ (t + 1) + G2sq / (2 * ((t + ts : ℕ) : ℝ))) →
    ∑ t ∈ Finset.Icc 1 N, d t ≤ (ts : ℝ) / 2 * ρ 1 + G2sq / 2 * (1 + Real.log N)

/-- The level identity of a proximal step. -/
def LevelIdentitySpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ψ : E → ℝ) (a X Y : E),
    ψ X - ψ Y = ((1 / 2) * ‖X - a‖ ^ 2 + ψ X) - ((1 / 2) * ‖Y - a‖ ^ 2 + ψ Y)
      + ⟪a - Y, X - Y⟫ - (1 / 2) * ‖X - Y‖ ^ 2

/-- The square-root sum of the levels: `∑_{t=2}^{N} (Q/(t - 1 + ts))^{1/2} ≤ 2 (Q N)^{1/2}`. -/
def SqrtSumSpec : Prop :=
  ∀ (Q : ℝ) (ts N : ℕ), 0 ≤ Q →
    ∑ t ∈ Finset.Icc 2 N, Real.sqrt (Q / (((t - 1 + ts : ℕ) : ℝ))) ≤ 2 * Real.sqrt (Q * N)

/-- The law of the level `Λ` of the randomised telescoping sum: `P(Λ = l) = 2^{-(l+1)}` for
`l < L` and `P(Λ = L) = 2^{-L}`. -/
noncomputable def rtLaw (L l : ℕ) : ℝ :=
  if l < L then (2 : ℝ)⁻¹ ^ (l + 1) else if l = L then (2 : ℝ)⁻¹ ^ L else 0

/-- The randomised telescoping sum is unbiased for the top level. -/
def RtUnbiasedSpec : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (L : ℕ) (ξ : ℕ → E),
    ∑ k ∈ Finset.range (L + 1),
      rtLaw L k • (ξ 0 + ∑ l ∈ Finset.Icc 1 k, (2 : ℝ) ^ l • (ξ l - ξ (l - 1))) = ξ L

/-- The mean number of plays of the randomised telescoping sum, `E 2^Λ = 1 + L/2`, and the
bound `E 2^{Λ/2} ≤ 2.71`. -/
def RtLevelSpec : Prop :=
  ∀ L : ℕ, (∑ k ∈ Finset.range (L + 1), rtLaw L k * (2 : ℝ) ^ k = 1 + (L : ℝ) / 2) ∧
    (∑ k ∈ Finset.range (L + 1), rtLaw L k * Real.sqrt ((2 : ℝ) ^ k) ≤ 2.71)

end BcoDim.Lib
