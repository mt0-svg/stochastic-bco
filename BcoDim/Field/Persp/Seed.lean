/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Persp.Spec.Seed
public import BcoDim.Persp.Seed

/-!
# Means under the seed of the interleaved schedule, any noise factor

`psSeed_lintegralF : PSSeedLintegralSpecF` and `psSeed_integralF : PSSeedIntegralSpecF`: the proofs of
BcoDim/Persp/Seed.lean, which use of the noise law `noiseOf N` only that it is a probability measure, with any
probability measure `ν` in its place.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

/-- The lower integral of a function of the seed and `ν`. -/
theorem psSeed_lintegralF : PSSeedLintegralSpecF := by
  intro E Z _ _ _ _ _ _ P ν _ f hf
  have hA := MeasureTheory.measurePreserving_prodAssoc (psJLaw P)
    (((3 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 3)).prod
      (Measure.infinitePi fun _ : ℕ => stdGaussian E)) ν
  have hB := MeasureTheory.measurePreserving_prodAssoc ((3 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 3))
    (Measure.infinitePi fun _ : ℕ => stdGaussian E) ν
  have hS := MeasurePreserving.symm _ hA
  have hS2 := MeasurePreserving.symm _ hB
  have hF : Measurable fun a => f (MeasurableEquiv.prodAssoc.symm a) := hf.comp hS.measurable
  unfold psSeedLaw
  rw [← hS.lintegral_comp hf, psSeed_aux_lintegral_level P _ _ hF]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hFj : Measurable fun b : (Fin 3 × (ℕ → E)) × Z =>
      f (MeasurableEquiv.prodAssoc.symm (j, b)) :=
    hf.comp (hS.measurable.comp (measurable_const.prodMk measurable_id))
  have hG : Measurable fun x : Fin 3 × ((ℕ → E) × Z) =>
      f (MeasurableEquiv.prodAssoc.symm (j, MeasurableEquiv.prodAssoc.symm x)) :=
    hf.comp (hS.measurable.comp (measurable_const.prodMk hS2.measurable))
  rw [← hS2.lintegral_comp hFj, psSeed_aux_lintegral_shift _ _ hG]
  rfl

/-- The mean of a function with integrable sections under the seed and `ν`. -/
theorem psSeed_integralF : PSSeedIntegralSpecF := by
  intro E Z V _ _ _ _ _ _ _ _ _ P ν _ f _ hR hf hsec
  have hfin : ∫⁻ p, ‖f p‖ₑ ∂((psSeedLaw P).prod ν) < ∞ := by
    rw [psSeed_lintegralF E Z P ν (fun p => ‖f p‖ₑ) hf.eNorm]
    refine ENNReal.sum_lt_top.2 fun j hj => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    refine ENNReal.sum_lt_top.2 fun u _ => ENNReal.mul_lt_top ?_ (hsec j hj u).2
    exact ENNReal.inv_lt_top.2 (by norm_num)
  have hint : Integrable f ((psSeedLaw P).prod ν) := ⟨hf.aestronglyMeasurable, hfin⟩
  refine ⟨hint, ?_⟩
  have hA := MeasureTheory.measurePreserving_prodAssoc (psJLaw P)
    (((3 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 3)).prod
      (Measure.infinitePi fun _ : ℕ => stdGaussian E)) ν
  have hB := MeasureTheory.measurePreserving_prodAssoc ((3 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 3))
    (Measure.infinitePi fun _ : ℕ => stdGaussian E) ν
  have hS := MeasurePreserving.symm _ hA
  have hS2 := MeasurePreserving.symm _ hB
  have hI := (hS.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hint
  unfold psSeedLaw
  refine Eq.trans (hS.integral_comp' f).symm ?_
  refine Eq.trans (psSeed_aux_integral_level P hR _ _ hI) ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  have hsm : StronglyMeasurable fun x : Fin 3 × ((ℕ → E) × Z) =>
      f (MeasurableEquiv.prodAssoc.symm (j, MeasurableEquiv.prodAssoc.symm x)) :=
    hf.comp_measurable (g := fun x => MeasurableEquiv.prodAssoc.symm (j, MeasurableEquiv.prodAssoc.symm x))
      (hS.measurable.comp (measurable_const.prodMk hS2.measurable))
  refine Eq.trans (hS2.integral_comp' (fun b => f (MeasurableEquiv.prodAssoc.symm (j, b)))).symm ?_
  refine Eq.trans (psSeed_aux_integral_shift _ _
    (psSeed_aux_integrable_shift _ _ hsm (fun u => hsec j hj u))) ?_
  rfl

end BcoDim.Persp
