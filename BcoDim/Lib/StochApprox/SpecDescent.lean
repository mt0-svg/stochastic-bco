/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecRecur
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Recursive regularisation with stochastic gradient rounds: the closed statements (the descent theorem)

The pieces of the descent theorem that read no machine.

* `RoundStepSpec` (one step of a round): for `Φ` `μ`-strongly convex and `β_Φ`-smooth (two-sided bounds of a
  field `g`, the form of `RecurSpec`) with minimiser `x⋆`, a law `ρ` of estimates of mean `g x` and variance at most
  `σ²` gives `E‖x - τγ - x⋆‖² ≤ (1 - μτ)‖x - x⋆‖² - 2τ(1 - β_Φ τ)(Φ x - Φ x⋆) + τ²σ²` (expand the square, the lower
  bound at `(x, x⋆)`, and `‖g x‖² ≤ 2 β_Φ (Φ x - Φ x⋆)` from the upper bound at `(x, x - g x/β_Φ)`).
* `SumInvLogSpec`: `∑_{t ≤ T} 1/(t + t₀) ≤ log(1 + T/t₀)`, the steps `1/(μ(t + t₀))` summed.
* `RecurMinSpec`: the objective of round `r` of `RecurSpec` has a minimiser, chosen as a function of the centres,
  `Λ_r^{-1} ∑ λ_k`-Lipschitz in them (so the potentials of the descent are measurable in its state).
* `DescentRateSpec` (the two rate claims of the descent theorem): from the bounds of one round in expectation,
  `T⋆ E e_t ≤ (2β + 3Λ_{t-1}) E‖x̂_{t-1} - x⋆_{t-1}‖² + (σ²/Λ_{t-1}) log(1 + T⋆)` (`Er t = E e_t`,
  `DS t = E‖x̂_{t-1} - x⋆_{t-1}‖²`), and the distances of the starts from the recursive regularisation (`DS 1 ≤ 2Δ/λ`,
  `DS t ≤ 2 E e_{t-1}/Λ_{t-2}`), with `λ = η²/(8Δ)`, `λ ≤ β`, `β/λ ≤ 2^S`, `S ≥ 1` and the horizon `T⋆`
  (`BcoDim.OriginParams.Valid.Tst_ge` with `Δ` in place of `C₁ h`): `λ_t E e_t ≤ η²/(576 S²)` for `1 ≤ t ≤ S` and
  `(β + Λ_S) E e_{S+1} ≤ η²/512`.
* `DescentItemsSpec` (items 1 to 3 on reals): from the same hypotheses and the two rate claims, the bounds that
  items 3, 4 and 5 of the recursive regularisation and Jensen turn into `E‖∇F(x̂)‖ ≤ (7/8)η`,
  `E(F x̂ - inf F) ≤ (103/100)Δ`, `E‖x̂ - x̂ 0‖ ≤ 6Δ/η` and the round bills summed: at most `(103/100)(S + 1) T⋆ Δ`.

Here `λ_t = λ 2^t` and `Λ_r = λ (2^{r+1} - 1)`.

Junk values: `η > 0`, `Δ > 0`, so `λ > 0`; the divisions are by `η²`, `λ`, `Δ`, `S² ≥ 1`, `t₀ > 0`, `β_Φ > 0` and
`λ (2^t - 1) > 0` at `t ≥ 1` (every `Λ_{t-1}` and `Λ_{t-2}` is read at `t ≥ 1`, resp. `t ≥ 2`); `log (1 + T⋆)` at
`T⋆ ≥ 0`; `Real.sqrt` only on the right of an upper bound. `RoundStepSpec` concludes the integrability that makes
its integral a true one; the estimates' moments are hypotheses on true integrals (`MemLp id 2 ρ`).
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- One step of a round: the expected squared distance to the minimiser after a step `τ` along an estimate of
mean `g x` and variance at most `σ²`. -/
def RoundStepSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (Φ : E → ℝ) (g : E → E) (μ βΦ τ σ2 : ℝ) (x xs : E) (ρ : Measure E) [IsProbabilityMeasure ρ],
    0 < μ → 0 < βΦ → 0 ≤ τ →
    (∀ y z, Φ y + ⟪g y, z - y⟫ + μ / 2 * ‖z - y‖ ^ 2 ≤ Φ z) →
    (∀ y z, Φ z ≤ Φ y + ⟪g y, z - y⟫ + βΦ / 2 * ‖z - y‖ ^ 2) →
    (∀ y, Φ xs ≤ Φ y) →
    MemLp id 2 ρ → ∫ γ, γ ∂ρ = g x → ∫ γ, ‖γ - g x‖ ^ 2 ∂ρ ≤ σ2 →
    Integrable (fun γ => ‖x - τ • γ - xs‖ ^ 2) ρ ∧
      ∫ γ, ‖x - τ • γ - xs‖ ^ 2 ∂ρ ≤
        (1 - μ * τ) * ‖x - xs‖ ^ 2 - 2 * τ * (1 - βΦ * τ) * (Φ x - Φ xs) + τ ^ 2 * σ2

/-- The steps of a round summed: `∑_{t=1}^{T} 1/(t + t₀) ≤ log(1 + T/t₀)` for `t₀ > 0`. -/
def SumInvLogSpec : Prop :=
  ∀ (T : ℕ) (t0 : ℝ), 0 < t0 → ∑ t ∈ Finset.Icc 1 T, 1 / ((t : ℝ) + t0) ≤ Real.log (1 + T / t0)

/-- The minimiser of the objective of round `r` (`recurReg`), as a function of the centres, Lipschitz in them:
`Λ_r ‖m c - m c'‖ ≤ ∑_{k ≤ r} λ_k ‖c k - c' k‖`. -/
def RecurMinSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (F : E → ℝ) (g : E → E)
    (β lam : ℝ), 0 ≤ β → 0 < lam →
    (∀ x y, F x + ⟪g x, y - x⟫ ≤ F y) →
    (∀ x y, F y ≤ F x + ⟪g x, y - x⟫ + β / 2 * ‖y - x‖ ^ 2) →
    ∀ r : ℕ, ∃ m : (ℕ → E) → E, (∀ c y, recurReg F lam c r (m c) ≤ recurReg F lam c r y) ∧
      ∀ c c', lam * (2 ^ (r + 1) - 1) * ‖m c - m c'‖ ≤
        ∑ k ∈ Finset.range (r + 1), lam * 2 ^ k * ‖c k - c' k‖

/-- The two rate claims of the descent theorem, on reals: from one round's bound in expectation and the
distances of the starts of the recursive regularisation, `λ_t E e_t ≤ η²/(576 S²)` for `1 ≤ t ≤ S` and
`(β + Λ_S) E e_{S+1} ≤ η²/512`. -/
def DescentRateSpec : Prop :=
  ∀ (η Δ lam β σ2 : ℝ) (S Tst : ℕ) (Er DS : ℕ → ℝ), 0 < η → 0 < Δ → lam = η ^ 2 / (8 * Δ) → lam ≤ β →
    β / lam ≤ 2 ^ S → 1 ≤ S → 0 ≤ σ2 →
    2304 * (S : ℝ) ^ 2 * (σ2 / η ^ 2) * Real.log (1 + Tst) + 23168 * (S : ℝ) ^ 2 * (β * Δ / η ^ 2) + 2560 ≤ Tst →
    (∀ t ∈ Finset.Icc 1 (S + 1), (Tst : ℝ) * Er t ≤
      (2 * β + 3 * (lam * (2 ^ t - 1))) * DS t + σ2 / (lam * (2 ^ t - 1)) * Real.log (1 + Tst)) →
    DS 1 ≤ 2 * Δ / lam →
    (∀ t ∈ Finset.Icc 2 (S + 1), DS t ≤ 2 * Er (t - 1) / (lam * (2 ^ (t - 1) - 1))) →
    (∀ t ∈ Finset.Icc 1 S, lam * 2 ^ t * Er t ≤ η ^ 2 / (576 * (S : ℝ) ^ 2)) ∧
      (β + lam * (2 ^ (S + 1) - 1)) * Er (S + 1) ≤ η ^ 2 / 512

/-- Items 1 to 3 of the descent theorem, on reals: from the hypotheses of `DescentRateSpec` and its two rate claims, the
gradient bound `7/8 η`, the level `(103/100) Δ`, the distance `6 Δ/η` and the summed bill
`(103/100)(S + 1) T⋆ Δ`. -/
def DescentItemsSpec : Prop :=
  ∀ (η Δ lam β σ2 : ℝ) (S Tst : ℕ) (Er DS : ℕ → ℝ), 0 < η → 0 < Δ → lam = η ^ 2 / (8 * Δ) → lam ≤ β →
    β / lam ≤ 2 ^ S → 1 ≤ S → 0 ≤ σ2 →
    2304 * (S : ℝ) ^ 2 * (σ2 / η ^ 2) * Real.log (1 + Tst) + 23168 * (S : ℝ) ^ 2 * (β * Δ / η ^ 2) + 2560 ≤ Tst →
    DS 1 ≤ 2 * Δ / lam →
    (∀ t ∈ Finset.Icc 2 (S + 1), DS t ≤ 2 * Er (t - 1) / (lam * (2 ^ (t - 1) - 1))) →
    (∀ t ∈ Finset.Icc 1 S, lam * 2 ^ t * Er t ≤ η ^ 2 / (576 * (S : ℝ) ^ 2)) →
    (β + lam * (2 ^ (S + 1) - 1)) * Er (S + 1) ≤ η ^ 2 / 512 →
    Real.sqrt (2 * lam * Δ) + 6 * ∑ t ∈ Finset.Icc 1 S, Real.sqrt (lam * 2 ^ t * Er t) +
        2 * Real.sqrt (2 * (β + lam * (2 ^ (S + 1) - 1)) * Er (S + 1)) ≤ 7 / 8 * η ∧
      Δ + ∑ t ∈ Finset.Icc 1 (S + 1), Er t ≤ 103 / 100 * Δ ∧
      Real.sqrt (2 * Δ / lam) + 2 * ∑ t ∈ Finset.Icc 1 S, Real.sqrt (2 * Er t / (lam * (2 ^ t - 1))) +
          Real.sqrt (2 * Er (S + 1) / (lam * (2 ^ (S + 1) - 1))) ≤ 6 * Δ / η ∧
      ∑ t ∈ Finset.Icc 1 (S + 1), ((2 * β + 3 * (lam * (2 ^ t - 1))) * DS t +
          σ2 / (lam * (2 ^ t - 1)) * Real.log (1 + Tst) + Tst * (Δ + ∑ k ∈ Finset.Icc 1 (t - 1), Er k)) ≤
        103 / 100 * (S + 1) * Tst * Δ

end BcoDim.Lib
