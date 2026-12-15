/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.Spec
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# The error of the radial clip: statements

For `c > 0`, `clipBall c b = min (1, c/‖b‖) b` has norm at most `min (c, ‖b‖)` and moves `b` by
`(‖b‖ - c)₊ ≤ ‖b‖²/(4c)` (the last since `(‖b‖ - 2c)² ≥ 0`). This is the step of part (a) of the solve proposition
that bounds the bias the clip adds by the second moment of the clipped vector. The clip is a measurable map.

Junk values: `clipBall c 0 = 0` (`c/0 = 0`); `c > 0` is a hypothesis of the error bound, which is false at `c = 0`
(`‖b‖ ≤ ‖b‖²/0 = 0` fails for `b ≠ 0`).
-/

@[expose] public section

open MeasureTheory

namespace BcoDim.Lib

/-- The clip at a positive radius does not increase the norm, lands in the ball, and moves a point by at most
`‖b‖²/(4c)`. -/
def ClipBallErrSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) (b : E), 0 < c →
    ‖clipBall c b‖ ≤ ‖b‖ ∧ ‖clipBall c b‖ ≤ c ∧ ‖clipBall c b - b‖ ≤ ‖b‖ ^ 2 / (4 * c)

/-- The clip is measurable. -/
def MeasurableClipBallSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (c : ℝ), Measurable (clipBall (E := E) c)

end BcoDim.Lib
