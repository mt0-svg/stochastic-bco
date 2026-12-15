/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.FinalStage
public import BcoDim.Lib.Bandit.Field.Moments

@[expose] public section

/-!
# The final stage of Lemma 4.6 of the paper against a random oracle: the moments of the antithetic noise

Field port of BcoDim/Count/FinalStage.lean. The class `N ∈ noiseN3` becomes a random oracle `O : ROracle X` centred at
the loss `φ` with proxy `1` (`O.Centred φ 1`). A read at the point `x u` observes `O.ev θ (x u)`, whose centred part
`O.ev θ (x u) - φ (x u)` is the noise of the read (`readNoiseF`). The two reads of a pair are at points fixed by the
state and the seed, so under the law `O.seqLaw` of the parameter sequence their noises are those of
Field/Moments.lean: centred, uncorrelated, of second moment at most `1`.

* `integrable_noiseOf_quadF`: the quadratic `α + β(ζ₀ - ζ₁) + γ(ζ₀ - ζ₁)²` of the two reads is integrable;
* `integral_noiseOf_quad_leF`: for `γ ≥ 0` its mean is at most `α + 2γ`. This is the inequality of
  `integral_noiseOf_quad_le`; the equality `integral_noise_quad` of the Gaussian case is not available for a general
  oracle, and the inequality is all the final stage uses.

The noise-free declarations of FinalStage.lean (the ball, the proximal step, the machine `finalM` and its parameters)
are used by name from that module.
-/

open MeasureTheory ProbabilityTheory Filter

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count

open BcoDim BcoDim.Stage

variable {X : Type} [MeasurableSpace X]

/-- The centred observation of the read of round `u` at the point `x u`, as a function of the parameter sequence `θ`:
`O.ev (θ u) (x u) - φ (x u)`. -/
noncomputable def readNoiseF {O : ROracle X} (φ : X → ℝ) (x : ℕ → X) (θ : ℕ → O.Θ) (u : ℕ) : ℝ :=
  O.ev (θ u) (x u) - φ (x u)

/-- The quadratic of the two reads of a pair is integrable under the law of the parameters of an oracle centred at `φ`
with proxy `1`. -/
lemma integrable_noiseOf_quadF {O : ROracle X} {φ : X → ℝ} (h : O.Centred φ 1) (x : ℕ → X) (α β γ : ℝ) :
    Integrable (fun θ : ℕ → O.Θ => α + β * (readNoiseF φ x θ 0 - readNoiseF φ x θ 1) +
      γ * (readNoiseF φ x θ 0 - readNoiseF φ x θ 1) ^ 2) O.seqLaw := by
  have h1 : MemLp (fun θ : ℕ → O.Θ => readNoiseF φ x θ 0 - readNoiseF φ x θ 1) 2 O.seqLaw :=
    (ROracle.memLp_seqLaw_noise h x 0 (p := 2) ENNReal.ofNat_ne_top).sub
      (ROracle.memLp_seqLaw_noise h x 1 (p := 2) ENNReal.ofNat_ne_top)
  exact ((integrable_const α).add ((h1.integrable one_le_two).const_mul β)).add (h1.integrable_sq.const_mul γ)

/-- The mean of the quadratic of the two reads of a pair, for a nonnegative quadratic coefficient, is at most `α + 2γ`:
the two noises are centred, uncorrelated and of second moment at most `1`. -/
lemma integral_noiseOf_quad_leF {O : ROracle X} {φ : X → ℝ} (h : O.Centred φ 1) (x : ℕ → X) (α β : ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    ∫ θ : ℕ → O.Θ, (α + β * (readNoiseF φ x θ 0 - readNoiseF φ x θ 1) +
      γ * (readNoiseF φ x θ 0 - readNoiseF φ x θ 1) ^ 2) ∂O.seqLaw ≤ α + 2 * γ := by
  have hi0 : Integrable (fun θ : ℕ → O.Θ => readNoiseF φ x θ 0) O.seqLaw :=
    ROracle.integrable_seqLaw_noise h x 0
  have hi1 : Integrable (fun θ : ℕ → O.Θ => readNoiseF φ x θ 1) O.seqLaw :=
    ROracle.integrable_seqLaw_noise h x 1
  have h1 : MemLp (fun θ : ℕ → O.Θ => readNoiseF φ x θ 0 - readNoiseF φ x θ 1) 2 O.seqLaw :=
    (ROracle.memLp_seqLaw_noise h x 0 (p := 2) ENNReal.ofNat_ne_top).sub
      (ROracle.memLp_seqLaw_noise h x 1 (p := 2) ENNReal.ofNat_ne_top)
  have hi : Integrable (fun θ : ℕ → O.Θ => readNoiseF φ x θ 0 - readNoiseF φ x θ 1) O.seqLaw :=
    h1.integrable one_le_two
  have e1 : ∫ θ : ℕ → O.Θ, (readNoiseF φ x θ 0 - readNoiseF φ x θ 1) ∂O.seqLaw = 0 := by
    rw [integral_sub hi0 hi1]
    simp only [readNoiseF]
    rw [ROracle.integral_seqLaw_noise h x 0, ROracle.integral_seqLaw_noise h x 1, sub_zero]
  have hsq0 : Integrable (fun θ : ℕ → O.Θ => readNoiseF φ x θ 0 ^ 2) O.seqLaw :=
    (ROracle.memLp_seqLaw_noise h x 0 (p := 2) ENNReal.ofNat_ne_top).integrable_sq
  have hsq1 : Integrable (fun θ : ℕ → O.Θ => readNoiseF φ x θ 1 ^ 2) O.seqLaw :=
    (ROracle.memLp_seqLaw_noise h x 1 (p := 2) ENNReal.ofNat_ne_top).integrable_sq
  have hmul : Integrable (fun θ : ℕ → O.Θ => readNoiseF φ x θ 0 * readNoiseF φ x θ 1) O.seqLaw :=
    ROracle.integrable_seqLaw_noise_mul h x 0 1
  have e2 : ∫ θ : ℕ → O.Θ, (readNoiseF φ x θ 0 - readNoiseF φ x θ 1) ^ 2 ∂O.seqLaw ≤ 2 := by
    have hfun : ∀ θ : ℕ → O.Θ, (readNoiseF φ x θ 0 - readNoiseF φ x θ 1) ^ 2 =
        readNoiseF φ x θ 0 ^ 2 + readNoiseF φ x θ 1 ^ 2 - 2 * (readNoiseF φ x θ 0 * readNoiseF φ x θ 1) :=
      fun θ => by ring
    have hsum : Integrable (fun θ : ℕ → O.Θ => readNoiseF φ x θ 0 ^ 2 + readNoiseF φ x θ 1 ^ 2) O.seqLaw :=
      hsq0.add hsq1
    have hmix : ∫ θ : ℕ → O.Θ, readNoiseF φ x θ 0 * readNoiseF φ x θ 1 ∂O.seqLaw = 0 :=
      ROracle.integral_seqLaw_noise_mul h x (by norm_num : (0 : ℕ) ≠ 1)
    rw [integral_congr_ae (Eventually.of_forall hfun), integral_sub hsum (hmul.const_mul 2),
      integral_add hsq0 hsq1, integral_const_mul, hmix]
    have b0 : ∫ θ : ℕ → O.Θ, readNoiseF φ x θ 0 ^ 2 ∂O.seqLaw ≤ ((1 : NNReal) : ℝ) :=
      ROracle.integral_seqLaw_noise_sq_le h x 0
    have b1 : ∫ θ : ℕ → O.Θ, readNoiseF φ x θ 1 ^ 2 ∂O.seqLaw ≤ ((1 : NNReal) : ℝ) :=
      ROracle.integral_seqLaw_noise_sq_le h x 1
    rw [NNReal.coe_one] at b0 b1
    linarith
  have hA : Integrable (fun θ : ℕ → O.Θ => α + β * (readNoiseF φ x θ 0 - readNoiseF φ x θ 1)) O.seqLaw :=
    (integrable_const α).add (hi.const_mul β)
  rw [integral_add hA (h1.integrable_sq.const_mul γ), integral_add (integrable_const α) (hi.const_mul β),
    integral_const, integral_const_mul, integral_const_mul, e1, probReal_univ, one_smul, mul_zero, add_zero]
  nlinarith [mul_le_mul_of_nonneg_left e2 hγ]

end BcoDim.Count
