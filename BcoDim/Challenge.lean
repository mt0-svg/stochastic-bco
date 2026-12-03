/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
-- Comparator challenge of config.json: BcoDim/Statement.lean verbatim, its theorem and the witness that its hypotheses
-- can be met, proved by `sorry` (code/formal-proof/challenge.sh). Nothing imports this module; the warnings
-- `declaration uses sorry` are expected.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

/-!
# The statement of Theorem 1.1

Stochastic bandit convex optimisation on the Euclidean unit ball `B^D` of `ℝ^D`, the game of Section 1.1 of the paper.

* A round: the learner plays `a_t ∈ B^D` and observes `Y_t = f a_t + Z_t`. Rounds are numbered `t = 0, ..., n - 1`;
  the action of round `t` is a measurable function of the learner's seed and of the observations `Y_0, ..., Y_{t-1}`
  (`hist`, `IsLearner`). The learner may depend on the horizon `n`.
* Regret `Reg_n = Σ_{t < n} (f a_t - min_{B^D} f)` (`regret`, `fmin`).
* The class `Flip D`: the functions `f` that are convex on `B^D` and `1`-Lipschitz on `B^D` for the Euclidean
  norm, written out with the dot product (the type `Fin D → ℝ` carries the sup norm, which is not the one meant).
  Values of `f` off the ball never enter: every play lies in the ball.
* The noise class `SubG1`: the probability laws `ν` on `ℝ` that are `1`-subgaussian in the moment generating function
  sense, `x ↦ exp (λ x)` integrable and `∫ exp (λ x) dν(x) ≤ exp (λ²/2)` for every real `λ`. Such a law is centred
  with variance at most `1`; `N(0, 1)` and the point mass at `0` belong to it.
* The noises `Z_0, ..., Z_{n-1}` are independent and independent of the learner's seed, and `Z_t` has law
  `ν t ∈ SubG1` (`expRegN`). The laws are unknown to the learner (it is chosen before them), may differ from round to
  round and may depend on `f`.
* Theorem 1.1 (`TheoremOct30`): there are constants `C` and `s` such that for every dimension `D ≥ 1` and horizon
  `n ≥ 2` some learner has, for every `f ∈ Flip D` and every sequence `ν` of laws in `SubG1`, an integrable regret of
  expectation at most `C D^{22/15} √n log^s(2Dn)`.

Junk values. `fmin` is the infimum of `f` over the compact ball, attained since `f` is continuous on it. The
integrability of the regret is part of the conclusion, so that the Bochner integral in `expRegN` cannot be `0` by
default. `SubG1` carries the integrability of `x ↦ exp (λ x)` (the field `integrable_exp_mul` of `HasSubgaussianMGF`),
so its bound is not met by the junk value `0` of a non-integrable moment generating function.
-/

namespace BcoDim

section

open MeasureTheory ProbabilityTheory Real Matrix

/-- The closed Euclidean unit ball of `ℝ^D`. -/
def ball (D : ℕ) : Set (Fin D → ℝ) := {x | x ⬝ᵥ x ≤ 1}

/-- The minimum of `f` over the ball. -/
noncomputable def fmin (D : ℕ) (f : (Fin D → ℝ) → ℝ) : ℝ := sInf (f '' ball D)

/-- Observations `Y_0, ..., Y_{t-1}` of a deterministic policy `pol` against the loss `f` and the noise sequence `z`:
`Y_s = f (pol s (Y_0, ..., Y_{s-1})) + z s`. -/
def hist {D : ℕ} (f : (Fin D → ℝ) → ℝ) (pol : (t : ℕ) → (Fin t → ℝ) → (Fin D → ℝ)) (z : ℕ → ℝ) :
    (t : ℕ) → Fin t → ℝ
  | 0 => Fin.elim0
  | t + 1 => Fin.snoc (α := fun _ => ℝ) (hist f pol z t) (f (pol t (hist f pol z t)) + z t)

/-- Regret over the rounds `0, ..., n - 1`. -/
noncomputable def regret {D : ℕ} (f : (Fin D → ℝ) → ℝ) (pol : (t : ℕ) → (Fin t → ℝ) → (Fin D → ℝ))
    (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, (f (pol t (hist f pol z t)) - fmin D f)

/-- The noise vector of the first `n` rounds, extended by `0`. -/
def padNoise {n : ℕ} (z : Fin n → ℝ) : ℕ → ℝ := fun t => if h : t < n then z ⟨t, h⟩ else 0

/-- A learner on `B^D`: measurable policies with values in the ball. -/
def IsLearner {D : ℕ} {Ω : Type} [MeasurableSpace Ω] (pol : (t : ℕ) → Ω → (Fin t → ℝ) → (Fin D → ℝ)) : Prop :=
  (∀ t, Measurable fun p : Ω × (Fin t → ℝ) => pol t p.1 p.2) ∧ ∀ t ω y, pol t ω y ∈ ball D

end

section

open MeasureTheory ProbabilityTheory Real

/-- Convex losses that are `1`-Lipschitz on the unit ball for the Euclidean norm. -/
def Flip (D : ℕ) : Set ((Fin D → ℝ) → ℝ) :=
  {f | ConvexOn ℝ (ball D) f ∧
    ∀ x ∈ ball D, ∀ y ∈ ball D, |f x - f y| ≤ √((x - y) ⬝ᵥ (x - y))}

/-- The noise class: a probability law on `ℝ` that is `1`-subgaussian in the moment generating function sense. -/
def SubG1 (ν : ProbabilityMeasure ℝ) : Prop := HasSubgaussianMGF id 1 (ν : Measure ℝ)

/-- Expected regret of a learner with seed law `μ` and policies `pol` against `f` when the noise of round `t` has law
`ν t`, the noises independent and independent of the seed. -/
noncomputable def expRegN {D : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (pol : (t : ℕ) → Ω → (Fin t → ℝ) → (Fin D → ℝ)) (f : (Fin D → ℝ) → ℝ) (n : ℕ)
    (ν : ℕ → ProbabilityMeasure ℝ) : ℝ :=
  ∫ p : Ω × (Fin n → ℝ), regret f (fun t => pol t p.1) (padNoise p.2) n
    ∂(μ.prod (Measure.pi fun t : Fin n => (ν t : Measure ℝ)))

/-- Theorem 1.1 of the paper. -/
def TheoremOct30 : Prop :=
  ∃ (C : ℝ) (s : ℕ), ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 2 ≤ n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (pol : (t : ℕ) → Ω → (Fin t → ℝ) → (Fin D → ℝ)), IsLearner pol ∧
      ∀ f ∈ Flip D, ∀ ν : ℕ → ProbabilityMeasure ℝ, (∀ t, SubG1 (ν t)) →
        Integrable (fun p : Ω × (Fin n → ℝ) => regret f (fun t => pol t p.1) (padNoise p.2) n)
          (μ.prod (Measure.pi fun t : Fin n => (ν t : Measure ℝ))) ∧
        expRegN μ pol f n ν ≤ C * (D : ℝ) ^ (22 / 15 : ℝ) * √(n : ℝ) * log (2 * (D : ℝ) * n) ^ s

end

end BcoDim

namespace BcoDim

/-- Theorem 1.1 of the paper: the theorem that the solution module `BcoDim.Solution` proves. -/
theorem Oct30.theoremOct30 : TheoremOct30 := by
  sorry

/-- The hypotheses of `TheoremOct30` can be met together at every `D ≥ 1` and `n ≥ 2`: the solution proves it in
`BcoDim/Sanity.lean`. -/
theorem Sanity.hyps_satisfiable : ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 2 ≤ n →
    (Flip D).Nonempty ∧ ∃ ν : ℕ → MeasureTheory.ProbabilityMeasure ℝ, ∀ t, SubG1 (ν t) := by
  sorry

end BcoDim
