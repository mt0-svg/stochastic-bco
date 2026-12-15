/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Tele
public import Mathlib.Analysis.Convex.Continuous

/-!
# Theorem "The solve" from the machine and Lemma "The telescoping sum"

`psSolve_of`: `PSSolveSpec` follows from the machine of the interleaved schedule (`PSMachineSpec`: its output law is the
law of the decoded output and its expected bill the mean of the decoded bill), Lemma "The telescoping sum" on the decoded output
(`PSTeleSpec`) and the bound on the decoded bill (`PSTeleBillSpec`). The frame oracle is continuous, being convex on
the whole finite-dimensional space; the integrals against the output law are the integrals of the decoded output
against the seed and the noise (`integral_map`), and the square integrability passes to the image law.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

/-- **Theorem "The solve"** from the machine, Lemma "The telescoping sum" and the bill of the decoded schedule. -/
theorem psSolve_of (hM : PSMachineSpec) (hT : PSTeleSpec) (hB : PSTeleBillSpec) : PSSolveSpec := by
  intro E F _ _ _ _ _ _ _ _ _ _ P hP hR hd
  obtain ⟨Sv, hbound, hSv⟩ := hM E F P hP hR
  refine ⟨Sv, hbound, fun φ b fs i hb hH N hN => ?_⟩
  have hφc : Continuous φ := continuousOn_univ.1 (ConvexOn.continuousOn isOpen_univ hH.convex)
  obtain ⟨hlaw, hcost⟩ := hSv φ b i N hφc hb
  have hT' := hT E F P φ b fs i N hP hR hd hH hN
  have hmem := hT'.1
  have hmean := hT'.2.1
  have hsq := hT'.2.2
  set μ := (psSeedLaw (E := E) P).prod (noiseOf N)
  have hf : AEMeasurable (psHat P φ i) μ := (MemLp.aestronglyMeasurable hmem).aemeasurable
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlaw, memLp_map_measure_iff aestronglyMeasurable_id hf]
    exact hmem
  · have e := integral_map hf (aestronglyMeasurable_id (μ := μ.map (psHat P φ i)))
    simp only [id] at e
    rw [hlaw, e]
    exact hmean
  · have e := integral_map hf (f := fun x : E => ‖x - psV P φ i‖ ^ 2)
      ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
    rw [hlaw, e]
    exact hsq
  · rw [hcost]
    exact hB E F P φ b fs i N hP hR hd hb hH hN

end BcoDim.Persp
