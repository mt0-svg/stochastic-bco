/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Tactic.TypeStar

/-!
# Recursive regularisation, pathwise: statement

A convex `β`-smooth `F` on a real inner product space, given by a field `g` with
`F x + ⟪g x, y - x⟫ ≤ F y ≤ F x + ⟪g x, y - x⟫ + (β/2) ‖y - x‖²` (so `g = ∇F`), a start
`x̂ 0` with `F (x̂ 0) - inf F ≤ Δ`, `λ > 0`, `λ_k = λ 2^k`, `Λ_r = λ (2^{r+1} - 1)`. The objective
of round `r` is `F^{(r)} = F + ∑_{k ≤ r} (λ_k/2) ‖· - x̂ k‖²` (`recurReg`), `x* r` a minimiser of
it, `x̂ (r+1)` any point, `e (r+1) = F^{(r)} (x̂ (r+1)) - F^{(r)} (x* r)` (`recurErr`) and
`δ (r+1) = ‖x̂ (r+1) - x* r‖`. The recursive regularisation of Allen-Zhu, NeurIPS 2018, in the form of
Foster, Sekhari, Shamir, Srebro, Sridharan and Woodworth, COLT 2019, Algorithm 1, bounds, deterministically in the
errors `e`: the moves of the centres, `δ`, the gradient at the output and the distance travelled.

Junk values: `recurErr _ _ _ _ 0` reads `r - 1 = 0` and is never used (every statement reads
`e r` at `r ≥ 1`); `Real.sqrt` is applied to `e r ≥ 0` (minimality) and to `Δ ≥ 0`; the
divisions are by `λ (2^r - 1) > 0` at `r ≥ 1`; `0 ≤ β`, `0 < λ`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The objective of round `r`: `F + ∑_{k ≤ r} (λ 2^k / 2) ‖· - x̂ k‖²`. -/
noncomputable def recurReg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (lam : ℝ) (xhat : ℕ → E) (r : ℕ) (x : E) : ℝ :=
  F x + ∑ k ∈ Finset.range (r + 1), lam * 2 ^ k / 2 * ‖x - xhat k‖ ^ 2

/-- The error of round `r ≥ 1`: `F^{(r-1)} (x̂ r) - F^{(r-1)} (x* (r-1))`. -/
noncomputable def recurErr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (lam : ℝ) (xhat xstar : ℕ → E) (r : ℕ) : ℝ :=
  recurReg F lam xhat (r - 1) (xhat r) - recurReg F lam xhat (r - 1) (xstar (r - 1))

/-- The recursive regularisation: for `r ≥ 1`, (1) `‖x* r - x̂ r‖ ≤ δ r`; (2) `‖x* r - x* (r-1)‖ ≤ 2 δ r`;
`δ r ≤ (2 e r / Λ_{r-1})^{1/2}`; (3) for every `S`,
`‖∇F (x̂ (S+1))‖ ≤ (2 λ Δ)^{1/2} + 6 ∑_{t ≤ S} (λ_t e t)^{1/2} + 2 (2 (β + Λ_S) e (S+1))^{1/2}`;
(4) `min F^{(r)} ≤ F (x̂ 0) + ∑_{k ≤ r} e k`; (5)
`‖x̂ (S+1) - x̂ 0‖ ≤ (2Δ/λ)^{1/2} + 2 ∑_{t ≤ S} δ t + (2 e (S+1)/Λ_S)^{1/2}`. -/
def RecurSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : E → ℝ) (g : E → E)
    (β lam Δ : ℝ) (xhat xstar : ℕ → E), 0 ≤ β → 0 < lam →
    (∀ x y, F x + ⟪g x, y - x⟫ ≤ F y) →
    (∀ x y, F y ≤ F x + ⟪g x, y - x⟫ + β / 2 * ‖y - x‖ ^ 2) →
    (∀ y, F (xhat 0) - F y ≤ Δ) →
    (∀ r y, recurReg F lam xhat r (xstar r) ≤ recurReg F lam xhat r y) →
    (∀ r, 1 ≤ r → ‖xstar r - xhat r‖ ≤ ‖xhat r - xstar (r - 1)‖) ∧
    (∀ r, 1 ≤ r → ‖xstar r - xstar (r - 1)‖ ≤ 2 * ‖xhat r - xstar (r - 1)‖) ∧
    (∀ r, 1 ≤ r → ‖xhat r - xstar (r - 1)‖ ≤
      Real.sqrt (2 * recurErr F lam xhat xstar r / (lam * (2 ^ r - 1)))) ∧
    (∀ S : ℕ, ‖g (xhat (S + 1))‖ ≤ Real.sqrt (2 * lam * Δ)
      + 6 * ∑ t ∈ Finset.Icc 1 S, Real.sqrt (lam * 2 ^ t * recurErr F lam xhat xstar t)
      + 2 * Real.sqrt (2 * (β + lam * (2 ^ (S + 1) - 1)) * recurErr F lam xhat xstar (S + 1))) ∧
    (∀ r, recurReg F lam xhat r (xstar r) ≤
      F (xhat 0) + ∑ k ∈ Finset.Icc 1 r, recurErr F lam xhat xstar k) ∧
    ∀ S : ℕ, ‖xhat (S + 1) - xhat 0‖ ≤ Real.sqrt (2 * Δ / lam)
      + 2 * ∑ t ∈ Finset.Icc 1 S, ‖xhat t - xstar (t - 1)‖
      + Real.sqrt (2 * recurErr F lam xhat xstar (S + 1) / (lam * (2 ^ (S + 1) - 1)))

end BcoDim.Lib
