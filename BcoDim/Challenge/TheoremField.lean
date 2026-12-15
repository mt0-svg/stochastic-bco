/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Challenge.Statement

@[expose] public section

/-!
# The regret bound for losses drawn at random

The ball `ball D`, the minimum `fmin`, the class `Flip D` and the learners `IsLearner` are those of
`BcoDim.Statement`, unchanged. The game is another one: the losses of the rounds are random functions drawn
independently from one law, and the learner observes the value of the loss of the round at the point it plays,
with no other noise.

* A random loss (`FieldLoss D L`): a measurable space `Θ` of parameters and a map `L : Θ → (Fin D → ℝ) → ℝ` such
  that every `L θ` is in `Flip D` (convex and `1`-Lipschitz on `B^D` for the Euclidean norm) with values in
  `[0, 1]` on `B^D`, and `θ ↦ L θ x` is measurable at every `x ∈ B^D`. A law of losses is a law `P` on `Θ`; the loss
  of a round is `L θ` with `θ` of law `P`.
* A round: the learner plays `x_t ∈ B^D` and observes `l_t (x_t)`. Rounds are numbered `t = 0, ..., n - 1`; the
  play of round `t` is a measurable function of the learner's seed and of the observations
  `l_0 (x_0), ..., l_{t-1} (x_{t-1})` (`histL`, `IsLearner`). The learner may depend on the horizon `n`.
* The losses `l_t = L (θ t)` have `θ 0, ..., θ (n - 1)` independent of law `P` and independent of the learner's seed
  (`expRegL`, the product `μ ⊗ P^n`). The law is unknown to the learner (it is chosen before `Θ`, `P` and `L`).
* Regret `R_n = Σ_{t < n} l_t (x_t) - min_{x ∈ B^D} Σ_{t < n} l_t (x)`, against the best point of the ball for the
  realised losses (`regretL`).
* `RegretBoundField b`: there are constants `C` and `s` such that for every dimension `D ≥ 1` and horizon `n ≥ 2`
  some learner has, for every random loss and every law of it, an integrable regret of expectation at most
  `C D^b √n log^s(2Dn)`.
* `TheoremField12 = RegretBoundField (17 / 12)`, with `17/12 = 3/2 - 1/12`.

A Borel law on the convex `1`-Lipschitz functions `B^D → [0, 1]`, a compact set `K` for the uniform norm, is the
case `Θ = K` with its Borel σ-algebra and `L θ x = θ x` on the ball (evaluation at a point is continuous on `K`);
conversely the law of `L θ` is a law on `K`. Values of `L θ` off the ball never enter: every play lies in the ball
and the minimum is over the ball.

Junk values. The minimum `fmin D (fun x => Σ_{t < n} l_t x)` is the infimum over the compact ball of a function
continuous on it, so it is attained. The integrability of the regret is part of the conclusion, so that the Bochner
integral in `expRegL` cannot be `0` by default. `padLoss` extends the losses of the first `n` rounds by the loss `0`;
the observations before round `n` and the regret over `n` rounds read only the first `n` losses.
`(D : ℝ) ^ b` is a real power of a base `D ≥ 1`, positive for every real `b`.
-/

namespace BcoDim

open MeasureTheory ProbabilityTheory Real

/-- Observations `Y_0, ..., Y_{t-1}` of a deterministic policy `pol` against the losses `l`:
`Y_s = l s (pol s (Y_0, ..., Y_{s-1}))`, the loss of round `s` at the point played in round `s`. -/
def histL {D : ℕ} (l : ℕ → (Fin D → ℝ) → ℝ) (pol : (t : ℕ) → (Fin t → ℝ) → (Fin D → ℝ)) :
    (t : ℕ) → Fin t → ℝ
  | 0 => Fin.elim0
  | t + 1 => Fin.snoc (α := fun _ => ℝ) (histL l pol t) (l t (pol t (histL l pol t)))

/-- Regret over the rounds `0, ..., n - 1` against the best point of the ball for the realised losses. -/
noncomputable def regretL {D : ℕ} (l : ℕ → (Fin D → ℝ) → ℝ) (pol : (t : ℕ) → (Fin t → ℝ) → (Fin D → ℝ))
    (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, l t (pol t (histL l pol t)) - fmin D (fun x => ∑ t ∈ Finset.range n, l t x)

/-- The losses `l_t = L (θ t)` of the first `n` rounds, extended by the loss `0`. -/
def padLoss {Θ : Type} {D n : ℕ} (L : Θ → (Fin D → ℝ) → ℝ) (θ : Fin n → Θ) : ℕ → (Fin D → ℝ) → ℝ :=
  fun t => if h : t < n then L (θ ⟨t, h⟩) else fun _ => 0

/-- A random loss on `B^D`: every `L θ` is convex and `1`-Lipschitz on the ball with values in `[0, 1]` there, and
its value at each point of the ball is a measurable function of the parameter. -/
def FieldLoss (D : ℕ) {Θ : Type} [MeasurableSpace Θ] (L : Θ → (Fin D → ℝ) → ℝ) : Prop :=
  (∀ x ∈ ball D, Measurable fun θ => L θ x) ∧ ∀ θ, L θ ∈ Flip D ∧ ∀ x ∈ ball D, L θ x ∈ Set.Icc (0 : ℝ) 1

/-- Expected regret of a learner with seed law `μ` and policies `pol` when the losses of the `n` rounds are
`L (θ t)` with `θ 0, ..., θ (n - 1)` independent of law `P` and independent of the seed. -/
noncomputable def expRegL {D : ℕ} {Ω Θ : Type} [MeasurableSpace Ω] [MeasurableSpace Θ] (μ : Measure Ω)
    (pol : (t : ℕ) → Ω → (Fin t → ℝ) → (Fin D → ℝ)) (P : ProbabilityMeasure Θ) (L : Θ → (Fin D → ℝ) → ℝ)
    (n : ℕ) : ℝ :=
  ∫ p : Ω × (Fin n → Θ), regretL (padLoss L p.2) (fun t => pol t p.1) n
    ∂(μ.prod (Measure.pi fun _ : Fin n => (P : Measure Θ)))

/-- The regret bound at exponent `b` for losses drawn at random: some learner has expected regret at most
`C D^b √n log^s(2Dn)` for every random loss on `B^D` and every law of it, for all `D ≥ 1` and `n ≥ 2`. -/
def RegretBoundField (b : ℝ) : Prop :=
  ∃ (C : ℝ) (s : ℕ), ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 2 ≤ n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (pol : (t : ℕ) → Ω → (Fin t → ℝ) → (Fin D → ℝ)), IsLearner pol ∧
      ∀ (Θ : Type) (_ : MeasurableSpace Θ) (P : ProbabilityMeasure Θ) (L : Θ → (Fin D → ℝ) → ℝ),
        FieldLoss D L →
        Integrable (fun p : Ω × (Fin n → Θ) => regretL (padLoss L p.2) (fun t => pol t p.1) n)
          (μ.prod (Measure.pi fun _ : Fin n => (P : Measure Θ))) ∧
        expRegL μ pol P L n ≤ C * (D : ℝ) ^ b * √(n : ℝ) * log (2 * (D : ℝ) * n) ^ s

/-- The regret bound at exponent `17/12 = 3/2 - 1/12` for losses drawn at random. -/
def TheoremField12 : Prop := RegretBoundField (17 / 12)

end BcoDim
