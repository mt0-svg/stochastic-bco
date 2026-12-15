/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.TheoremOct12
public import BcoDim.Lib.Bandit.Octave

@[expose] public section

/-!
# Interface: the three ranges of `G` at the exponent `17/12`

The octave bound at the exponent `17/12`, with `D^{17/6}` in the octave price, from three sources:

* the near learner (`BcoDim.Lib.Bandit.octavePriceN_le_near`) for `G ≥ D^{-5/12}`, where `D²/G² ≤ D^{17/6}`;
* the anchor alone, an octave bound at the exponent `3/2` (`OctaveBoundN (3/2) C_A s_A`), whose `D³` is
  `D^{17/6} D^{1/6}`: for `D < D₀` the factor `D^{1/6}` is at most `D₀`, and for `G < exp(-D^{c₁})` it is at most
  `log^{⌈1/(6 c₁)⌉}(2D/G)`;
* the middle range `StageRangeBound12 c₁ D₀ C_S s_S`, for `D ≥ D₀` and `exp(-D^{c₁}) ≤ G < D^{-5/12}`.

`OctaveRanges12Spec` combines them with the constants `rangesConst12` and the power `rangesPow12`;
`TheoremOct12OfRangesSpec` gives `TheoremOct12` through the equivalence (`regretBound_of_octaveBound`).

Junk values: `log(2D/G)` with `D ≥ 1` and `0 < G ≤ 1` is at least `log 2 > 0`; `⌈1/(6 c₁)⌉₊` with `c₁ > 0`.
-/

open Real

open BcoDim.Lib.Bandit

namespace BcoDim.PMain

/-- The middle range at the exponent `17/12`: for `D ≥ D₀` and `exp(-D^{c₁}) ≤ G < D^{-5/12}`,
`Q_D(G) ≤ C D^{17/6} log^s(2D/G)`. -/
def StageRangeBound12 (c1 : ℝ) (D0 : ℕ) (C : ℝ) (s : ℕ) : Prop :=
  ∀ D : ℕ, D0 ≤ D → 1 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → exp (-(D : ℝ) ^ c1) ≤ G →
    G < (D : ℝ) ^ (-(5 / 12 : ℝ)) →
    octavePriceN D G ≤ ENNReal.ofReal (C * (D : ℝ) ^ (17 / 6 : ℝ) * log (2 * D / G) ^ s)

/-- The power of the logarithm of the combined bound at the exponent `17/12`. -/
noncomputable def rangesPow12 (c1 : ℝ) (sA sS : ℕ) : ℕ := max (sA + ⌈1 / (6 * c1)⌉₊) sS

/-- The constant of the combined bound at the exponent `17/12`. -/
noncomputable def rangesConst12 (CA CS c1 : ℝ) (sA sS D0 : ℕ) : ℝ :=
  (20000000 + max CA 0 * (D0 + 1) + max CS 0) / log 2 ^ rangesPow12 c1 sA sS

/-- The three ranges give the octave bound at the exponent `17/12`. -/
def OctaveRanges12Spec : Prop :=
  ∀ (CA CS c1 : ℝ) (sA sS D0 : ℕ), 0 < c1 → OctaveBoundN (3 / 2) CA sA → StageRangeBound12 c1 D0 CS sS →
    OctaveBoundN (17 / 12) (rangesConst12 CA CS c1 sA sS D0) (rangesPow12 c1 sA sS)

/-- The three ranges give the regret bound at the exponent `17/12`. -/
def TheoremOct12OfRangesSpec : Prop :=
  ∀ (CA CS c1 : ℝ) (sA sS D0 : ℕ), 0 < c1 → OctaveBoundN (3 / 2) CA sA → StageRangeBound12 c1 D0 CS sS →
    TheoremOct12

end BcoDim.PMain
