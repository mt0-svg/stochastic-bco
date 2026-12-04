/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.Spec
public import Mathlib.Probability.Independence.Basic

/-!
# The vote with its probability: statement (second wave)

`m` independent random vectors, each with mean square distance at most `t₀` to a point `Y`.
The rule returns the first point that has more than half of the points within `R = 4 t₀^{1/2}`
of it (`0` if there is none), then clips it to the ball of radius `ρ ≥ |Y|`. Off an event of
probability at most `exp (-m/8)` the result is within `6 t₀^{1/2}` of `Y`, and it is always
within `2ρ` of `Y`: each point is within `2 t₀^{1/2}` of `Y` with probability at least `3/4`
(Markov's inequality on the square), more than half of them are with probability at least
`1 - exp (-m/8)` (`MedianCountSpec`), and on that event `VoteSpec` and `ClipBallSpec` apply.

Junk values: `voteRule` is `0` when no point has a majority within `R`; the mean square
distance is assumed integrable, so its integral is not the junk `0`; `t₀ > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib

open Classical in
/-- The vote's rule: the first point (least index) with more than half of the points within `R`
of it, and `0` if there is none. -/
noncomputable def voteRule {E : Type*} [NormedAddCommGroup E] {m : ℕ} (R : ℝ) (ξ : Fin m → E) :
    E :=
  if h : (Finset.univ.filter (fun i => (m : ℝ) / 2 <
      ((Finset.univ.filter (fun j => ‖ξ j - ξ i‖ ≤ R)).card : ℝ))).Nonempty
  then ξ ((Finset.univ.filter (fun i => (m : ℝ) / 2 <
      ((Finset.univ.filter (fun j => ‖ξ j - ξ i‖ ≤ R)).card : ℝ))).min' h)
  else 0

/-- The vote with its probability: off `exp (-m/8)` the clipped vote is within `6 t₀^{1/2}` of
`Y`, and it is always within `2ρ` of `Y`. -/
def VoteProbSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m : ℕ) (ξ : Fin m → Ω → E) (Y : E) (t₀ ρ : ℝ), 0 < t₀ → ‖Y‖ ≤ ρ →
    (∀ i, Measurable (ξ i)) → iIndepFun ξ μ →
    (∀ i, Integrable (fun ω => ‖ξ i ω - Y‖ ^ 2) μ) → (∀ i, ∫ ω, ‖ξ i ω - Y‖ ^ 2 ∂μ ≤ t₀) →
    μ.real {ω | 6 * Real.sqrt t₀ <
        ‖clipBall ρ (voteRule (4 * Real.sqrt t₀) (fun i => ξ i ω)) - Y‖} ≤
      Real.exp (-(m : ℝ) / 8) ∧
    ∀ ω, ‖clipBall ρ (voteRule (4 * Real.sqrt t₀) (fun i => ξ i ω)) - Y‖ ≤ 2 * ρ

end BcoDim.Lib
