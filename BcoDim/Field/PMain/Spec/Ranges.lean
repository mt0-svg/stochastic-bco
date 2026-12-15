/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Spec.Ranges
public import BcoDim.TheoremField
public import BcoDim.Lib.Bandit.Field.Octave

@[expose] public section

/-!
# Interface: the three ranges of `G` at the exponent `17/12` for random losses

The field form of BcoDim/PMain/Spec/Ranges.lean: the octave prices are those of random losses (`octavePriceF`,
BcoDim/Lib/Bandit/Field/Octave.lean), the constants `rangesConst12` and the power `rangesPow12` are those of the N3
statement.

* `StageRangeBound12F c₁ D₀ C s`: the middle range, for `D ≥ D₀` and `exp(-D^{c₁}) ≤ G < D^{-5/12}`,
  `Q^F_D(G) ≤ C D^{17/6} log^s(2D/G)`.
* `OctaveRanges12SpecF`: the near learner, the anchor alone at the exponent `3/2` and the middle range give the field
  octave bound at the exponent `17/12`.
* `TheoremField12OfRangesSpec`: they give `TheoremField12`.
-/

open Real

open BcoDim.Lib.Bandit

namespace BcoDim.PMain

/-- The middle range at the exponent `17/12` for random losses: for `D ≥ D₀` and `exp(-D^{c₁}) ≤ G < D^{-5/12}`,
`Q^F_D(G) ≤ C D^{17/6} log^s(2D/G)`. -/
def StageRangeBound12F (c1 : ℝ) (D0 : ℕ) (C : ℝ) (s : ℕ) : Prop :=
  ∀ D : ℕ, D0 ≤ D → 1 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → exp (-(D : ℝ) ^ c1) ≤ G →
    G < (D : ℝ) ^ (-(5 / 12 : ℝ)) →
    octavePriceF D G ≤ ENNReal.ofReal (C * (D : ℝ) ^ (17 / 6 : ℝ) * log (2 * D / G) ^ s)

/-- The three ranges give the field octave bound at the exponent `17/12`. -/
def OctaveRanges12SpecF : Prop :=
  ∀ (CA CS c1 : ℝ) (sA sS D0 : ℕ), 0 < c1 → OctaveBoundF (3 / 2) CA sA → StageRangeBound12F c1 D0 CS sS →
    OctaveBoundF (17 / 12) (rangesConst12 CA CS c1 sA sS D0) (rangesPow12 c1 sA sS)

/-- The three ranges give the field regret bound at the exponent `17/12`. -/
def TheoremField12OfRangesSpec : Prop :=
  ∀ (CA CS c1 : ℝ) (sA sS D0 : ℕ), 0 < c1 → OctaveBoundF (3 / 2) CA sA → StageRangeBound12F c1 D0 CS sS →
    TheoremField12

end BcoDim.PMain
