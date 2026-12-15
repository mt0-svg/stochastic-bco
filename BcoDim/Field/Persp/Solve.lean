/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Persp.Machine
public import BcoDim.Field.Persp.Tele
public import BcoDim.Field.Persp.TeleBill
public import BcoDim.Field.Persp.Run
public import BcoDim.Field.Persp.RunBill
public import BcoDim.Field.Persp.RunHyp
public import BcoDim.Field.Persp.Read.Main
public import BcoDim.Persp.RunParams
public import BcoDim.Persp.ProjMeas.Main

/-!
# Theorem "The solve": the perspective solve against a random oracle

The field form of BcoDim/Persp/Solve.lean and of the assembly of BcoDim/PMain/{Leaves12,Theorem}.lean.

* `psSolveF_of`: `PSSolveSpecF` from the machine (`PSMachineSpecF`), Lemma "The telescoping sum" on the decoded output
  (`PSTeleSpecF`) and the bound on the decoded bill (`PSTeleBillSpecF`). The integrals against the output law are the
  integrals of the decoded output against the seed and the parameters (`integral_map`). No continuity of the oracle
  is needed: the decoded output is measurable because the oracle is jointly measurable.
* `psSolveSpecF : PSSolveSpecF`: the machine from the projection's measurability (`psProjMeas_spec`), the run's
  hypotheses from Lemma "Reads of random losses" (`psRunHypF_of ReadAux.psReadF_spec`), Lemma "A run at level j", Lemma "Levels of a run" and one run's
  bill from them and the arithmetic of the solve's parameters (`psParam_pos`, `psMS_cond`, `psExit_cond`,
  `psDP_bound`, `psLevel_cond`, reused as they are), then Lemma "The telescoping sum" (`psTeleF_of`) and the decoded bill
  (`psTeleBillF_of`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

/-- **Theorem "The solve"** from the machine, Lemma "The telescoping sum" and the bill of the decoded schedule. -/
theorem psSolveF_of (hM : PSMachineSpecF) (hT : PSTeleSpecF) (hB : PSTeleBillSpecF) : PSSolveSpecF := by
  intro E F _ _ _ _ _ _ _ _ _ _ P hP hR hd
  obtain ⟨Sv, hbound, hSv⟩ := hM E F P hP hR
  refine ⟨Sv, hbound, fun O φ b fs i hb hH hO => ?_⟩
  obtain ⟨hlaw, hcost⟩ := hSv O b i hb
  have hT' := hT E F P O φ b fs i hP hR hd hH hO
  have hmem := hT'.1
  have hmean := hT'.2.1
  have hsq := hT'.2.2
  set μ := (psSeedLaw (E := E) P).prod O.seqLaw
  have hf : AEMeasurable (psHatF P O i) μ := (MemLp.aestronglyMeasurable hmem).aemeasurable
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlaw, memLp_map_measure_iff aestronglyMeasurable_id hf]
    exact hmem
  · have e := integral_map hf (aestronglyMeasurable_id (μ := μ.map (psHatF P O i)))
    simp only [id] at e
    rw [hlaw, e]
    exact hmean
  · have e := integral_map hf (f := fun x : E => ‖x - psV P φ i‖ ^ 2)
      ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
    rw [hlaw, e]
    exact hsq
  · rw [hcost]
    exact hB E F P O φ b fs i hP hR hd hb hH hO

/-- **Theorem "The solve"**: the perspective solve as a machine of the frame, against every random oracle of
`PSOracleF`. -/
theorem psSolveSpecF : PSSolveSpecF :=
  have hRH : PSRunHypSpecF := psRunHypF_of ReadAux.psReadF_spec
  have hRun : PSRunSpecF := psRunF_of hRH psParam_pos psMS_cond psExit_cond
  psSolveF_of (psMachineF_spec_of psProjMeas_spec) (psTeleF_of hRun)
    (psTeleBillF_of (psRunBillF_of (psRunLevelF_of hRun hRH psParam_pos psDP_bound psLevel_cond) hRH psParam_pos
      psDP_bound))

end BcoDim.Persp
