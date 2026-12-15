/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Seed

/-!
# Means under the seed of the interleaved schedule

The seed law is a product of the level law (a finite sum of point masses), the uniform shift on `Fin 3` and the
Gaussian directions, and the noise is one more product. The product is reassociated so that the level is integrated
first, by the point masses, then the shift, by a finite sum, and the directions and the noise stay one product, by
Fubini's theorem on each section. The integral formula follows from the lower integral formula applied to the norm,
which gives the integrability of the function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

/-- The weights of the level law are nonnegative in the regime `j₀ < j₁`. -/
theorem psSeed_aux_piJ_nonneg (P : PSParams) (hR : P.Regime) (j : ℕ) : 0 ≤ P.πJ j := by
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
    (show 1 ≤ P.j1 - P.j0 by have := hR.j_lt; omega)
  rw [pow_one] at h
  unfold PSParams.πJ
  exact div_nonneg (pow_nonneg (by norm_num) _) (by linarith)

/-- The lower integral against the level law is the weighted sum over the levels `j₀ < j ≤ j₁`. -/
theorem psSeed_aux_lintegral_level (P : PSParams) {β : Type*} [MeasurableSpace β] (κ : Measure β)
    [SFinite κ] (g : ℕ × β → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x ∂((psJLaw P).prod κ) =
      ∑ j ∈ Finset.Ioc P.j0 P.j1, ENNReal.ofReal (P.πJ j) * ∫⁻ y, g (j, y) ∂κ := by
  rw [psJLaw, lintegral_prod _ hg.aemeasurable, lintegral_finsetSum_measure]
  simp [lintegral_smul_measure, lintegral_dirac]

/-- The lower integral against the shift law `(1/3) · count` on `Fin 3`. -/
theorem psSeed_aux_lintegral_shift {β : Type*} [MeasurableSpace β] (κ : Measure β) [SFinite κ]
    (g : Fin 3 × β → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x ∂(((3 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 3)).prod κ) =
      ∑ u : Fin 3, (3 : ℝ≥0∞)⁻¹ * ∫⁻ y, g (u, y) ∂κ := by
  rw [lintegral_prod _ hg.aemeasurable, lintegral_smul_measure, smul_eq_mul, lintegral_fintype,
    Finset.mul_sum]
  simp

/-- Integrability over the shift product, from the integrability of the sections at each shift. -/
theorem psSeed_aux_integrable_shift {β : Type*} [MeasurableSpace β] (κ : Measure β) [SFinite κ]
    {V : Type*} [NormedAddCommGroup V] (g : Fin 3 × β → V) (hg : StronglyMeasurable g)
    (h : ∀ u : Fin 3, Integrable (fun y => g (u, y)) κ) :
    Integrable g (((3 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 3)).prod κ) := by
  refine (integrable_prod_iff hg.aestronglyMeasurable).2 ⟨ae_of_all _ h, ?_⟩
  exact (Integrable.of_finite (μ := Measure.count)).smul_measure
    (ENNReal.inv_ne_top.2 (by norm_num))

/-- The mean against the shift law `(1/3) · count` on `Fin 3`. -/
theorem psSeed_aux_integral_shift {β : Type*} [MeasurableSpace β] (κ : Measure β) [SFinite κ]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (g : Fin 3 × β → V)
    (hg : Integrable g (((3 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 3)).prod κ)) :
    ∫ x, g x ∂(((3 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 3)).prod κ) =
      ∑ u : Fin 3, (3 : ℝ)⁻¹ • ∫ y, g (u, y) ∂κ := by
  rw [integral_prod g hg, integral_smul_measure, integral_count, Finset.smul_sum]
  simp [ENNReal.toReal_inv]

/-- The mean against the level law, a sum over the levels `j₀ < j ≤ j₁` with the weights `π_j`. -/
theorem psSeed_aux_integral_level (P : PSParams) (hR : P.Regime) {β : Type*} [MeasurableSpace β]
    (κ : Measure β) [SFinite κ] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (g : ℕ × β → V) (hg : Integrable g ((psJLaw P).prod κ)) :
    ∫ x, g x ∂((psJLaw P).prod κ) =
      ∑ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j • ∫ y, g (j, y) ∂κ := by
  rw [integral_prod g hg, psJLaw, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (psSeed_aux_piJ_nonneg P hR j)]
  · intro j _
    exact Integrable.smul_measure (integrable_dirac (lt_top_iff_ne_top.2 eNorm_ne_top))
      ENNReal.ofReal_ne_top

/-- The lower integral of a function of the seed and the noise. -/
theorem psSeed_lintegral : PSSeedLintegralSpec := by
  intro E _ _ _ _ _ P N f hf
  have hA := MeasureTheory.measurePreserving_prodAssoc (psJLaw P)
    (((3 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 3)).prod
      (Measure.infinitePi fun _ : ℕ => stdGaussian E)) (noiseOf N)
  have hB := MeasureTheory.measurePreserving_prodAssoc ((3 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 3))
    (Measure.infinitePi fun _ : ℕ => stdGaussian E) (noiseOf N)
  have hS := MeasurePreserving.symm _ hA
  have hS2 := MeasurePreserving.symm _ hB
  have hF : Measurable fun a => f (MeasurableEquiv.prodAssoc.symm a) := hf.comp hS.measurable
  unfold psSeedLaw
  rw [← hS.lintegral_comp hf, psSeed_aux_lintegral_level P _ _ hF]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hFj : Measurable fun b : (Fin 3 × (ℕ → E)) × (ℕ → ℝ) =>
      f (MeasurableEquiv.prodAssoc.symm (j, b)) :=
    hf.comp (hS.measurable.comp (measurable_const.prodMk measurable_id))
  have hG : Measurable fun x : Fin 3 × ((ℕ → E) × (ℕ → ℝ)) =>
      f (MeasurableEquiv.prodAssoc.symm (j, MeasurableEquiv.prodAssoc.symm x)) :=
    hf.comp (hS.measurable.comp (measurable_const.prodMk hS2.measurable))
  rw [← hS2.lintegral_comp hFj, psSeed_aux_lintegral_shift _ _ hG]
  rfl

/-- The mean of a function with integrable sections under the seed and the noise. -/
theorem psSeed_integral : PSSeedIntegralSpec := by
  intro E V _ _ _ _ _ _ _ _ P N f _ hR hf hsec
  have hfin : ∫⁻ p, ‖f p‖ₑ ∂((psSeedLaw P).prod (noiseOf N)) < ∞ := by
    rw [psSeed_lintegral E P N (fun p => ‖f p‖ₑ) hf.eNorm]
    refine ENNReal.sum_lt_top.2 fun j hj => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    refine ENNReal.sum_lt_top.2 fun u _ => ENNReal.mul_lt_top ?_ (hsec j hj u).2
    exact ENNReal.inv_lt_top.2 (by norm_num)
  have hint : Integrable f ((psSeedLaw P).prod (noiseOf N)) := ⟨hf.aestronglyMeasurable, hfin⟩
  refine ⟨hint, ?_⟩
  have hA := MeasureTheory.measurePreserving_prodAssoc (psJLaw P)
    (((3 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 3)).prod
      (Measure.infinitePi fun _ : ℕ => stdGaussian E)) (noiseOf N)
  have hB := MeasureTheory.measurePreserving_prodAssoc ((3 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 3))
    (Measure.infinitePi fun _ : ℕ => stdGaussian E) (noiseOf N)
  have hS := MeasurePreserving.symm _ hA
  have hS2 := MeasurePreserving.symm _ hB
  have hI := (hS.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hint
  unfold psSeedLaw
  refine Eq.trans (hS.integral_comp' f).symm ?_
  refine Eq.trans (psSeed_aux_integral_level P hR _ _ hI) ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  have hsm : StronglyMeasurable fun x : Fin 3 × ((ℕ → E) × (ℕ → ℝ)) =>
      f (MeasurableEquiv.prodAssoc.symm (j, MeasurableEquiv.prodAssoc.symm x)) :=
    hf.comp_measurable (g := fun x => MeasurableEquiv.prodAssoc.symm (j, MeasurableEquiv.prodAssoc.symm x))
      (hS.measurable.comp (measurable_const.prodMk hS2.measurable))
  refine Eq.trans (hS2.integral_comp' (fun b => f (MeasurableEquiv.prodAssoc.symm (j, b)))).symm ?_
  refine Eq.trans (psSeed_aux_integral_shift _ _
    (psSeed_aux_integrable_shift _ _ hsm (fun u => hsec j hj u))) ?_
  rfl

end BcoDim.Persp
