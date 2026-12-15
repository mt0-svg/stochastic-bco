/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Challenge.Theorem

@[expose] public section

/-!
# The regret bound at exponent `17/12`

The game, the class of losses `Flip`, the noise class `SubG1`, the learners `IsLearner`, the regret, the expected
regret `expRegN` and the bound at a general exponent `RegretBound` are those of `BcoDim.Statement` and
`BcoDim.Theorem`, unchanged; this file only fixes the exponent.

* `TheoremOct12 = RegretBound (17 / 12)`, with `17/12 = 3/2 - 1/12`, the bound of version 1.3 of the paper: there are
  constants `C` and `s` such that for every dimension `D ≥ 1` and horizon `n ≥ 2` some learner has, for every
  `f ∈ Flip D` and every sequence `ν` of laws in `SubG1`, an integrable regret of expectation at most
  `C D^{17/12} √n log^s(2Dn)`.

`TheoremOct18 = RegretBound (13 / 9)` of `BcoDim.Theorem` stays as it is; since `17/12 < 13/9`, `TheoremOct12`
implies it.

Junk values: those of `BcoDim.Theorem`. `(D : ℝ) ^ (17 / 12)` is a real power of a base `D ≥ 1`, positive.
-/

namespace BcoDim

/-- The regret bound at exponent `17/12 = 3/2 - 1/12`. -/
def TheoremOct12 : Prop := RegretBound (17 / 12)

end BcoDim
