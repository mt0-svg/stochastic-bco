/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Interfaces.Stage.SmoothPhi
public import BcoDim.Oct30.Interfaces.Stage.BatchUla
public import BcoDim.Oct30.Model.Play

@[expose] public section

/-!
# Interface: Theorem 6.3 of the paper, as the assembly reads it

Theorem 6.3 of the paper for a stage and an oracle that read a parameter `θ`: one machine `M`, built before the loss,
from `(θ, (w₀, x₀))` to the returned point. At the top of Theorem 1.1 of the paper the oracle is Lemma 7.7, whose
parameter (the level `λ_t` and the second frame in the first frame's coordinates) is computed at random by the earlier
phases of the same run, so the octave is one machine with `θ` in its input; the top stage passes a stage that ignores
`θ` (`St.comap Prod.snd`).

The hypotheses are those of the octave statement written out (the regime of Definition 5.5 of the paper, the frame
hypotheses, Lemma 5.2 of the paper for `f̂ = smoothed φ s`, the stage hypothesis, the threshold oracle with `c_p = 2`,
the directions of the oracle), at the stage and the oracle frozen at `θ` (the condition `432 C_L² ≤ n` of the final
stage is `Regime.CL_n`). The conclusions are those of the octave statement that the assembly reads: its items 1 and 3
in the form of the returned point (by Markov's inequality on the good event `H`:
`P(a G < φ(x) - ψ⋆) ≤ P(Hᶜ) + 0.34/a`), and its item 5, the bill, with the length of the final stage
`⌈100 C₀ κ² R² n/G²⌉` (`Count.finT`) written out. Items 2 and 4 are the oracle's business, given by Lemma 7.7 of the
paper. The length of the machine is explicit, at most `K (|St| + (N_tot + 1) |O|) + 2 T` with `T` that length, so that
a consumer bills the plays off the good events at most `2` each.

The statement is proved from the unparametric octave statement through the parametric machines of `Model/Param.lean`:
the octave machine written with the parametric combinators, frozen at `θ`, is `octM` with the stage and the oracle
frozen at `θ`.

`OctFParamN` is the same statement under every noise of the class N3 (Model/N3/Class.lean): the stage's `StageSpecN`
and the oracle's `ThresholdOracleN`, the oracle's bill and the conclusions for every `N ∈ noiseN3`, the machine being
built before the noise.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

/-- **Theorem 6.3 of the paper**, parametric form, under every noise of the class N3:
  the stage's guarantee `StageSpecN`, the
oracle's `ThresholdOracleN` and the oracle's bill hold for every `N ∈ noiseN3`, and so do the conclusions; the bill of
a stage is that of `stagePlaysN`. -/
def OctFParamN : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (P : OctParams), 0 < P.τ0 →
  ∀ (Θ : Type) [MeasurableSpace Θ] (St : Machine E (Θ × E) E) (O : Machine E (Θ × E) (Bool × E)),
  ∃ M : Machine E (Θ × (E × E)) E,
    M.bound ≤ P.K * (St.bound + (P.Ntot + 1) * O.bound) + 2 * ⌈100 * P.C0 * P.κ ^ 2 * P.R ^ 2 * P.n / P.G ^ 2⌉₊ ∧
  ∀ (θ : Θ) (φ : E → ℝ) (ψs : ℝ) (v x0 w0 : E) (Kout Dir : Set E) (pst δL : ℝ) (co : ℝ≥0∞),
    Regime P →
    OctFrame P φ ψs v x0 Kout →
    SmoothPhiAt P (smoothed φ P.s) ψs →
    StageSpecN P pst φ ψs Kout (St.comap (Prod.mk θ) measurable_prodMk_left) →
    ThresholdOracleN P 2 δL φ v Kout Dir (O.comap (Prod.mk θ) measurable_prodMk_left) →
    (∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) →
    (∀ N ∈ noiseN3, ∀ g : E, O.ecostN N φ (octBill φ ψs) (θ, g) ≤ co) →
    ∀ N ∈ noiseN3,
    (∀ a : ℝ, 0 < a → M.olawN N φ (θ, (w0, x0)) {x | a * P.G < φ x - ψs} ≤
        P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL + ENNReal.ofReal (0.34 / a)) ∧
    M.ecostN N φ (octBill φ ψs) (θ, (w0, x0)) ≤
      P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (5 * P.G)) +
        P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (P.G * (1 + 908 * (P.D / P.R) ^ 2))) *
          min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) +
        P.Ntot * co + ENNReal.ofReal (0.64 * P.G * (⌈100 * P.C0 * P.κ ^ 2 * P.R ^ 2 * P.n / P.G ^ 2⌉₊ : ℕ)) +
        ENNReal.ofReal (P.G * (⌈100 * P.C0 * P.κ ^ 2 * P.R ^ 2 * P.n / P.G ^ 2⌉₊ : ℕ) *
            (0.07 + 91 * (P.D / P.R) ^ 2)) *
          min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL)

end BcoDim.Oct30.Count
