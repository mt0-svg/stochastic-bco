/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.PMain.Final12
public import BcoDim.Field.Stage.Lemma

/-!
# Theorem "Losses drawn at random": `TheoremField12`

`theoremField12`: for losses drawn i.i.d. from any law of convex 1-Lipschitz random functions on the unit ball, some
learner has expected regret at most `C d^{17/12} n^{1/2} log^s(2dn)` (`TheoremField12`, BcoDim/TheoremField.lean).
It is `theoremField12_of_stage` (BcoDim/Field/PMain/Final12.lean) at the field stage lemma for `N3.stageF`
(`lemmaStage_atF`, BcoDim/Field/Stage/Lemma.lean).
-/

@[expose] public section

namespace BcoDim

/-- The field stage lemma for the machine `N3.stageF` of the parameters. -/
theorem PMain.lemmaStageAtStageF : PMain.LemmaStageAtStageF :=
  fun _E _ _ _ _ _ S hR hF φ ψs Kout hfr => Stage.lemmaStage_atF S hR hF φ ψs Kout hfr

/-- **Theorem "Losses drawn at random"**, `α ≤ 17/12` for random losses. -/
theorem theoremField12 : TheoremField12 :=
  PMain.theoremField12_of_stage PMain.lemmaStageAtStageF

end BcoDim
