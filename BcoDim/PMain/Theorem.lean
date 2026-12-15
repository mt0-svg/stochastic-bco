/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Leaves12
public import BcoDim.Persp.RunHyp
public import BcoDim.Persp.TeleBill
public import BcoDim.Persp.Tele
public import BcoDim.Persp.ProjMeas.Main
public import BcoDim.Persp.Read.EstPS

/-!
# `TheoremOct12`: the regret bound at exponent `17/12`

The frozen statement `BcoDim.TheoremOct12 = RegretBound (17 / 12)` (BcoDim/TheoremOct12.lean), proved by the
assembly `theoremOct12_of_leaves` (BcoDim/PMain/Leaves12.lean) at its four leaves:

* the measurability of the projection on the cone (`psProjMeas_spec`);
* the run's hypotheses, Lemma "Moments of the estimate", SAD, CAP and PROJ, from Lemma "One read" (`psRunHyp_of psRead_spec`);
* Lemma "The telescoping sum" given Lemma "A run at level j" (`psTele_of`);
* the decoded bill given one run's bill (`psTeleBill_of`).
-/

@[expose] public section

namespace BcoDim.PMain

open BcoDim.Persp

/-- `TheoremOct12` from the projection's measurability and Lemma "The telescoping sum" given Lemma "A run at level j". -/
theorem theoremOct12_of_two (hPM : PSProjMeasSpec) (hT : PSRunSpec → PSTeleSpec) : TheoremOct12 :=
  theoremOct12_of_leaves hPM (psRunHyp_of psRead_spec) hT psTeleBill_of

end BcoDim.PMain

namespace BcoDim

/-- **The regret bound at exponent `17/12 = 3/2 - 1/12`.** -/
theorem theoremOct12 : TheoremOct12 :=
  PMain.theoremOct12_of_two Persp.psProjMeas_spec Persp.psTele_of

end BcoDim
