/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Top.RangeC
public import BcoDim.Oct30.Model.Top.Link1
public import BcoDim.Oct30.Count.Frame2Machine
public import BcoDim.Oct30.Count.FaLeaderS
public import BcoDim.Oct30.Stage.N3.Good
public import BcoDim.Oct30.Stage.SmoothPhi.Lemma
public import BcoDim.Oct30.Anchor.Learner.Exists
public import BcoDim.Oct30.Width.AnchorWidth

@[expose] public section

/-!
# Theorem 1.1 of the paper

The frozen statement `BcoDim.TheoremOct30` (BcoDim/Statement.lean), from the following results:

* the constants of the anchor (`existsValid`) and Lemma 4.3 of the paper (`lemmaREGTN`);
* Proposition B.1 of the paper (`propAnchorWidthN`);
* Lemma 4.8 of the paper (`frame2N`), Theorem 6.3 of the paper (`octFParamN`) and Lemma 7.7 of the paper
  (`faLeaderN3`);
* link 3 (`lemmaStageN`) and Lemma 5.2 of the paper (`lemmaSmoothPhi`);
* the anchor alone (`octaveBound_anchorAloneN`), the regret bound at exponent `3/2` (`regThreeHalves_anchorN`),
  link 1 (`link1N`), the middle range (`stageRangeN`) and the assembly of the ranges (`theoremOct30_of_ranges`).
-/

namespace BcoDim.Oct30

open Anchor

/-- **Theorem 1.1 of the paper.** -/
theorem theoremOct30 : TheoremOct30 := by
  have hAI : AnchorAloneInputsN := ⟨existsValid, lemmaREGTN⟩
  obtain ⟨CA, hA⟩ := octaveBound_anchorAloneN hAI
  obtain ⟨k, hk, hS, hH⟩ := existsValid
  obtain ⟨C, a, hL⟩ := Link1.link1N Width.propAnchorWidthN k hk hS hH
  obtain ⟨Cr, hReg⟩ := regThreeHalves_anchorN hAI
  obtain ⟨c1, hc1, D0, CS, s, hR⟩ := TopOct.stageRangeN hk hH hL (Count.frame2N hL)
    (Count.faLeaderN3 hk C a Stage.N3.lemmaStageN hReg Stage.lemmaSmoothPhi) Count.octFParamN
    Stage.N3.lemmaStageN Stage.lemmaSmoothPhi
  exact theoremOct30_of_ranges hc1 hA hR

end BcoDim.Oct30
