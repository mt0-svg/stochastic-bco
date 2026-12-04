/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Statements

@[expose] public section

/-!
# Interface: the anchor alone

What the assembly reads of the anchor for range (b) of `G` and for the dimensions below the stage's threshold
(Proposition 2.8 of the paper, the anchor alone): one valid choice of the constants, `ExistsValid`,
and Lemma 4.3 of the paper (regret at a horizon), `LemmaREGTN`, both exactly as stated in `Anchor/Statements.lean`.
Nothing is restated here; the two statements are frozen as interfaces.

How the assembly uses them: `ExistsValid` gives `k` with `k.Valid`, the size conditions at every `d ≥ 1`, `n ≥ 2`, and
`k.HorizonOK`; `LemmaREGTN` is applied at the horizon `T = anchorHorizon k D h` on an `LGSettingN` built on the space
`(ℕ → Euc D) × (ℕ → ℝ)` of the machine (exploration vectors and noise); `HorizonOK` turns its bound
`(5/2) F_max/η + 12` into `h T/2 + 12`. Lemma 2.2 of the paper (the radial extension) is proved in the model part
of the repository.
-/

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

/-- What the assembly reads of the anchor alone under the noise class N3: `ExistsValid` and Lemma 4.3 of the paper on a
setting of the class (`LemmaREGTN`). -/
def AnchorAloneInputsN : Prop := ExistsValid ∧ LemmaREGTN

end BcoDim.Anchor
