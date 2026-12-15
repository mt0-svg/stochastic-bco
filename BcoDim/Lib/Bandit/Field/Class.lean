/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Field.Run
public import BcoDim.Lib.Bandit.Field.Noise

@[expose] public section

/-!
# Centred subgaussian oracles

`O.Centred φ c`: at every point `x` the observation `O.ev θ x` (`θ ~ O.P`) is integrable with mean `φ x`, and its
centred part `O.ev θ x - φ x` is `c`-subgaussian in the moment generating function sense. This is what most
components read of the noise of a play (Lemma "The noise of random losses" (a) of the paper: conditional centring and a conditional subgaussian
bound given the past and the query); the rounds are independent and of one law by the construction of the
semantics (Field/Run.lean).

* The oracle of a random loss is centred at `physOracle R.mean` with `c = 1/4` (`RandLoss.oracle_centred`).
* `Centred.comap`, `Centred.addKnown`: playing through a map and shifting by a known function keep the class.
* `Centred.mono`: the proxy can be raised.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

namespace ROracle

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- The observation at every point has mean `φ x` and a `c`-subgaussian centred part. -/
structure Centred (O : ROracle X) (φ : X → ℝ) (c : NNReal) : Prop where
  integrable : ∀ x, Integrable (fun θ => O.ev θ x) O.P
  mean : ∀ x, ∫ θ, O.ev θ x ∂O.P = φ x
  subG : ∀ x, HasSubgaussianMGF (fun θ => O.ev θ x - φ x) c O.P

variable {O : ROracle X} {φ : X → ℝ} {c : NNReal}

lemma Centred.mono (h : O.Centred φ c) {c' : NNReal} (hc : c ≤ c') : O.Centred φ c' :=
  ⟨h.integrable, h.mean, fun x => hasSubgaussianMGF_mono (h.subG x) hc⟩

lemma Centred.comap (h : O.Centred φ c) {ψ : Y → X} (hψ : Measurable ψ) : (O.comap hψ).Centred (φ ∘ ψ) c :=
  ⟨fun y => h.integrable (ψ y), fun y => h.mean (ψ y), fun y => h.subG (ψ y)⟩

lemma Centred.addKnown (h : O.Centred φ c) {β : X → ℝ} (hβ : Measurable β) :
    (O.addKnown hβ).Centred (fun x => φ x + β x) c := by
  refine ⟨fun x => (h.integrable x).add (integrable_const _), fun x => ?_, fun x => ?_⟩
  · show ∫ θ, (O.ev θ x + β x) ∂O.P = φ x + β x
    rw [integral_add (h.integrable x) (integrable_const _), h.mean x]
    simp
  · have : (fun θ => (O.addKnown hβ).ev θ x - (φ x + β x)) = fun θ => O.ev θ x - φ x := by
      funext θ; show O.ev θ x + β x - (φ x + β x) = O.ev θ x - φ x; ring
    rw [this]
    exact h.subG x

end ROracle

/-- The oracle of a random loss is centred at the mean loss of the played point, with proxy `1/4`. -/
lemma RandLoss.oracle_centred {D : ℕ} (R : RandLoss D) : R.oracle.Centred (physOracle R.mean) (1 / 4) :=
  ⟨R.integrable_obs, R.integral_obs, R.hasSubgaussianMGF_noise⟩

end BcoDim.Lib.Bandit
