/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Defs

@[expose] public section

/-!
# Interface: Lemma 4.3 of the paper

Lemma 4.3 of the paper, as the final stage of the accelerated method of Section "The accelerated method" of version 1.2 of the paper reads it.

An antithetic pair at `y` plays `y + sW` and `y - sW`, `W ∼ N(0, I)`; without the observation noise its estimate is
`pairEst P φ y W = (κ/2)(φ(y + sW) - φ(y - sW)) W`, `κ = 1/s`. For `φ` that is `(5/2) C_L n^{-1/2}`-Lipschitz, the
smoothed loss `f̂ = smoothed φ s` has a gradient `∇f̂`, the estimate is integrable with mean `∇f̂(y)` (Stein's
identity), and its second moment about the mean is at most `75 C_L²`. The observation noise adds `(κ/2) ζ W`,
`ζ ∼ N(0, 2)` independent, of mean `0` and second moment `κ² n/2`; that part is handled by the counting argument.

Junk values: the mean is a Bochner integral, stated together with integrability; the second moment is a lower
Lebesgue integral of `‖·‖ₑ²`, with no junk value; `κ = 1/s` reads `s > 0` under the hypotheses.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The estimate of one antithetic pair without the observation noise, `(κ/2)(φ(y + sW) - φ(y - sW)) W`. -/
noncomputable def pairEst (P : OctParams) (φ : E → ℝ) (y W : E) : E :=
  (P.κ / 2 * (φ (y + P.s • W) - φ (y - P.s • W))) • W

end

end BcoDim.Count
