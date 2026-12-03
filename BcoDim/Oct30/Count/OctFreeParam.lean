/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.OctFParam
public import BcoDim.Oct30.Count.OctFree

@[expose] public section

/-!
# The price of an octave whether or not a comparator exists, parametric form

The octaves of Case S of Lemma 7.7 of the paper run with a stage and an oracle
that read a parameter `θ` (the level, the second frame and the direction, computed at random by the earlier phases),
from a start that is the previous octave's output: the machine `octFP` of OctFParam.lean. Frozen at `θ` it is `octM`
with the stage and the oracle frozen at `θ` (`octFP_freeze`), so the conclusions of the run without comparator transfer:

* the expected bill at `(θ, (w₀, x₀))` is the bill of the run without comparator, under its hypotheses at `θ`;
* the law of the returned point is the second marginal of the law of `octM` at `θ`, so every bound
  of the run without comparator on the run's end reads on the output through it;
* the same under every noise of the class N3, through `octFreeN`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

attribute [local instance] inhabE

variable {Θ : Type} [MeasurableSpace Θ] {P : OctParams} {St : Machine E (Θ × E) E}
  {O : Machine E (Θ × E) (Bool × E)} {φ : E → ℝ} {ψs : ℝ} {x0 w0 : E} {Kout Dir : Set E} {pst δL : ℝ}

/-- The bill of an octave whether or not a comparator exists (`octFreeN`, item 3), parametric, under every noise of
the class N3. -/
theorem octFP_ecost_freeN (hτ : 0 < P.τ0) (θ : Θ)
    (H : OctHyp0N P φ ψs x0 w0 Kout Dir pst δL (St.comap (Prod.mk θ) measurable_prodMk_left)
      (O.comap (Prod.mk θ) measurable_prodMk_left)) {co : ℝ≥0∞}
    (hOc : ∀ Nz ∈ noiseN3, ∀ g : E, O.ecostN Nz φ (octBill φ ψs) (θ, g) ≤ co) {Nz : NoiseSeq}
    (hNz : Nz ∈ noiseN3) :
    (octFP P St O hτ).toMachine.ecostN Nz φ (octBill φ ψs) (θ, (w0, x0)) ≤
      P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (6 * P.G)) +
        P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (P.G * (1.22 + 843 * (P.D / P.R) ^ 2))) *
          min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) +
        P.Ntot * co + ENNReal.ofReal (2.8 * P.G * finT P) +
        ENNReal.ofReal (P.G * finT P * (2.42 + 82 * (P.D / P.R) ^ 2)) *
          min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) := by
  have hOc' : ∀ Nz ∈ noiseN3, ∀ g,
      (O.comap (Prod.mk θ) measurable_prodMk_left).ecostN Nz φ (octBill φ ψs) g ≤ co := fun Nz' hNz' g => by
    rw [Machine.ecostN_comap]
    exact hOc Nz' hNz' g
  obtain ⟨-, -, h3⟩ := octFreeN H hτ hOc' hNz
  have hφ := H.base.measurable_φ
  have hb : Measurable (octBill φ ψs) := ENNReal.measurable_ofReal.comp (hφ.sub_const _)
  rw [PMachine.ecostN_toMachine, octFP_freeze P St O hτ θ, Machine.ecostN_andThen_pure hφ hb, Machine.ecostN_comap]
  exact h3

end BcoDim.Oct30.Count
