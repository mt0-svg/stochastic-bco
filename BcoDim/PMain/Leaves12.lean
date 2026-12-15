/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.TheoremOf12
public import BcoDim.Persp.Solve
public import BcoDim.Persp.Machine.Main
public import BcoDim.Persp.RunLevel
public import BcoDim.Persp.RunBill
public import BcoDim.Persp.RunParams

/-!
# `TheoremOct12` from the solve's remaining leaves

The solve `PSSolveSpec` (Theorem "The solve", `psSolve_of`) from the machine (`psMachine_spec_of`, given the
measurability of the projection `PSProjMeasSpec`), Lemma "The telescoping sum" (`PSTeleSpec`, from Lemma "A run at level j" `PSRunSpec`) and the
decoded bill (`PSTeleBillSpec`, from one run's bill `PSRunBillSpec`). Lemma "A run at level j", Lemma "Levels of a run" and one run's bill
come from the run's hypotheses `PSRunHypSpec` and the arithmetic of the solve's parameters (`psParam_pos`,
`psMS_cond`, `psExit_cond`, `psDP_bound`, `psLevel_cond`). With `theoremOct12_of_solve`, the frozen statement then
rests on these four leaves alone.
-/

@[expose] public section

namespace BcoDim.PMain

open BcoDim.Persp

/-- Theorem "The solve" from the projection's measurability, the run's hypotheses, Lemma "The telescoping sum" given Lemma "A run at level j", and
the decoded bill given one run's bill. -/
theorem psSolveSpec_of_leaves (hPM : PSProjMeasSpec) (hRH : PSRunHypSpec) (hT : PSRunSpec → PSTeleSpec)
    (hTB : PSRunBillSpec → PSTeleBillSpec) : PSSolveSpec :=
  have hRun : PSRunSpec := psRun_of hRH psParam_pos psMS_cond psExit_cond
  psSolve_of (psMachine_spec_of hPM) (hT hRun)
    (hTB (psRunBill_of (psRunLevel_of hRun hRH psParam_pos psDP_bound psLevel_cond) hRH psParam_pos psDP_bound))

/-- `TheoremOct12` from the four leaves of the solve. -/
theorem theoremOct12_of_leaves (hPM : PSProjMeasSpec) (hRH : PSRunHypSpec) (hT : PSRunSpec → PSTeleSpec)
    (hTB : PSRunBillSpec → PSTeleBillSpec) : TheoremOct12 :=
  theoremOct12_of_solve (psSolveSpec_of_leaves hPM hRH hT hTB)

end BcoDim.PMain
