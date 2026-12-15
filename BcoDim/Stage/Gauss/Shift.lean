/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Gauss.Transfer
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section

/-!
# Gaussian toolbox: the density, the Cameron-Martin shift, the scale comparison

* The density of `stdGaussian (EuclideanSpace ℝ ι)` with respect to Lebesgue measure, `stdDensity`, and the shift
  `stdGaussian_euc_map_add`: `(stdGaussian).map (· + v) = (stdGaussian).withDensity (exp (⟪v, x⟫ - ‖v‖²/2))`. These
  are copied from openai/math (https://github.com/openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
  lean/OAI/Probability/GaussianPropeller/Translation.lean: `map_density_comp`, `product_density`,
  `pi_gaussian_density`, `stdDensity`, `stdGaussian_density`, `stdDensity_pos`, `stdDensity_eq`, `stdDensity_add`,
  `stdGaussian_map_add`), same Lean and Mathlib pin.
* `stdGaussian_map_add`: the same on any finite-dimensional `E`, through `coordIso E`; its integral form
  `integral_add_std` (`E g(W + v) = E[exp(⟪v, W⟫ - ‖v‖²/2) g(W)]`) and the scaled form `integral_add_gaussianScaled`
  for `N(0, σ² I)`.
* `lintegral_smul_le`: for `g ≥ 0` and `0 < λ ≤ 1`, `λⁿ E g(λ W) ≤ E g(W)` (the density of `λ W` is at most `λ⁻ⁿ`
  times that of `W`); its scaled form compares `N(0, λ²σ² I)` with `N(0, σ² I)`.
  This is the Gaussian test law of Lemma 4.2 of the paper (the bound `Φ(c) ≤ f̂(c) + G/50`) without the KL divergence.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

section Density

/-! ### The density on `EuclideanSpace` (copied from openai/math, Translation.lean) -/

lemma map_density_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (g : X → Y) (hg : Measurable g) (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  apply Measure.ext_of_lintegral
  intro h hh
  rw [lintegral_map hh hg]
  change (∫⁻ a, (h ∘ g) a ∂μ.withDensity (f ∘ g)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hf.comp hg) (hh.comp hg),
    lintegral_withDensity_eq_lintegral_mul _ hf hh]
  exact (lintegral_map (hf.mul hh) hg).symm

lemma product_density {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (hf : ∀ i, Integrable (f i))
    (hn : ∀ i x, 0 ≤ f i x) :
    Measure.pi (fun i => volume.withDensity (fun x => ENNReal.ofReal (f i x))) =
      volume.withDensity (fun x : ι → ℝ => ENNReal.ofReal (∏ i, f i (x i))) := by
  classical
  have hii (i : ι) : IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (f i x))) := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal (hf i) (ae_of_all _ (hn i))]
    exact ENNReal.ofReal_ne_top
  apply Measure.pi_eq
  intro s hs
  have hp : Integrable (fun x : ι → ℝ => ∏ i, f i (x i)) volume :=
    Integrable.fintype_prod hf
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hp.restrict (ae_of_all _ (fun x =>
      Finset.prod_nonneg (fun i _ => hn i (x i))))]
  have heq : (univ.pi s).indicator (fun x : ι → ℝ => ∏ i, f i (x i)) =
      (fun x => ∏ i, (s i).indicator (f i) (x i)) := by
    funext x
    by_cases hx : x ∈ univ.pi s
    · simp only [Set.mem_univ_pi] at hx
      rw [Set.indicator_of_mem (show x ∈ univ.pi s by simpa only [Set.mem_univ_pi] using hx)]
      exact Finset.prod_congr rfl (fun i _ => (Set.indicator_of_mem (hx i) (f i)).symm)
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (f i))
  rw [← integral_indicator (MeasurableSet.univ_pi hs), heq,
    integral_fintype_prod_volume_eq_prod (fun i => (s i).indicator (f i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x =>
      Set.indicator_nonneg (fun x _ => hn i x) x))]
  apply Finset.prod_congr rfl
  intro i _
  rw [integral_indicator (hs i), withDensity_apply _ (hs i),
    ofReal_integral_eq_lintegral_ofReal (hf i).restrict (ae_of_all _ (hn i))]

lemma pi_gaussian_density {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Measure.pi (fun i => gaussianReal (a i) 1) =
      volume.withDensity (fun x : ι → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal (a i) 1 (x i))) := by
  simp_rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1 : NNReal) ≠ 0), gaussianPDF_def]
  exact product_density _ (fun i => integrable_gaussianPDFReal (a i) 1)
    (fun i => gaussianPDFReal_nonneg (a i) 1)

/-- The density of `stdGaussian (EuclideanSpace ℝ ι)`. -/
noncomputable def stdDensity {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i, gaussianPDFReal 0 1 (x i)

lemma measurable_stdDensity {ι : Type*} [Fintype ι] :
    Measurable (stdDensity : EuclideanSpace ℝ ι → ℝ) := by
  unfold stdDensity
  fun_prop

lemma stdGaussian_density {ι : Type*} [Fintype ι] :
    stdGaussian (EuclideanSpace ℝ ι) = volume.withDensity (fun x => ENNReal.ofReal (stdDensity x)) := by
  rw [← map_pi_eq_stdGaussian, pi_gaussian_density (fun _ => 0)]
  have hm := map_density_comp (volume : Measure (ι → ℝ)) (WithLp.toLp 2)
    (PiLp.volume_preserving_toLp ι).measurable
    (fun x => ENNReal.ofReal (stdDensity x))
    (measurable_stdDensity.ennreal_ofReal)
  rw [(PiLp.volume_preserving_toLp ι).map_eq] at hm
  exact hm

lemma stdDensity_pos {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : 0 < stdDensity x := by
  apply Finset.prod_pos
  intro i _
  exact gaussianPDFReal_pos _ _ _ (by norm_num)

lemma stdDensity_eq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    stdDensity x = (Real.sqrt (2 * Real.pi))⁻¹ ^ (Fintype.card ι) * Real.exp (-‖x‖ ^ 2 / 2) := by
  simp only [stdDensity, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  congr 2
  simp [EuclideanSpace.norm_sq_eq]

lemma stdDensity_add {ι : Type*} [Fintype ι] (x v : EuclideanSpace ℝ ι) :
    stdDensity (x + v) = stdDensity x * Real.exp (-⟪v, x⟫ - ‖v‖ ^ 2 / 2) := by
  rw [stdDensity_eq, stdDensity_eq, mul_assoc, ← Real.exp_add]
  congr 2
  rw [norm_add_sq_real, real_inner_comm x v]
  ring

lemma stdGaussian_euc_map_add {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => x + v) =
      (stdGaussian (EuclideanSpace ℝ ι)).withDensity
        (fun x => ENNReal.ofReal (Real.exp (⟪v, x⟫ - ‖v‖ ^ 2 / 2))) := by
  have hm := map_density_comp (volume : Measure (EuclideanSpace ℝ ι))
    (fun x => x + v) (by fun_prop)
    (fun x => ENNReal.ofReal (stdDensity (x - v))) (by
      exact measurable_stdDensity.comp (by fun_prop) |>.ennreal_ofReal)
  simp only [Function.comp_def, add_sub_cancel_right] at hm
  rw [(measurePreserving_add_right volume v).map_eq] at hm
  rw [stdGaussian_density, hm, ← withDensity_mul volume
    measurable_stdDensity.ennreal_ofReal (by fun_prop)]
  congr 1
  funext x
  rw [sub_eq_add_neg, stdDensity_add, inner_neg_left, norm_neg, neg_neg,
    ENNReal.ofReal_mul (le_of_lt (stdDensity_pos x))]
  rfl

/-- The image of a measure with density under a measurable equivalence (openai/math, same commit,
lean/OAI/Probability/PosteriorReplicas/Measures/DensityTools.lean, `map_withDensity_equiv`). -/
lemma map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun y => f (e.symm y)) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg e.measurable,
    lintegral_withDensity_eq_lintegral_mul _ hf (show Measurable (fun a => g (e a)) from hg.comp e.measurable),
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun y => f (e.symm y)) from hf.comp e.symm.measurable) hg]
  simp only [Pi.mul_apply]
  rw [lintegral_map (show Measurable (fun y => f (e.symm y) * g y) from
    (hf.comp e.symm.measurable).mul hg) e.measurable]
  simp

end Density

section Shift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Cameron-Martin shift** on `E`: the law of `W + v` has density `exp(⟪v, x⟫ - ‖v‖²/2)` under
`stdGaussian E`. -/
theorem stdGaussian_map_add (v : E) :
    (stdGaussian E).map (fun x => x + v) =
      (stdGaussian E).withDensity (fun x => ENNReal.ofReal (Real.exp (⟪v, x⟫ - ‖v‖ ^ 2 / 2))) := by
  set f := coordIso E
  have hE : stdGaussian E = (stdGaussian _).map f.symm := (stdGaussian_map f.symm).symm
  have hcomp : (fun x : E => x + v) ∘ f.symm = f.symm ∘ (fun y => y + f v) := by
    funext y; simp
  rw [hE, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_euc_map_add]
  rw [show (⇑f.symm : _ → E) = ⇑(f.symm.toHomeomorph.toMeasurableEquiv) from rfl,
    map_withDensity_equiv _ _ (by fun_prop)]
  congr 1
  funext x
  have e1 : f.symm.toHomeomorph.toMeasurableEquiv.symm x = f x := rfl
  rw [e1, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map]

theorem integral_add_std {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (v : E) (g : E → G) :
    ∫ x, g (x + v) ∂stdGaussian E =
      ∫ x, Real.exp (⟪v, x⟫ - ‖v‖ ^ 2 / 2) • g x ∂stdGaussian E := by
  have h1 : ∫ x, g (x + v) ∂stdGaussian E = ∫ y, g y ∂(stdGaussian E).map (fun x => x + v) :=
    ((Homeomorph.addRight v).measurableEmbedding.integral_map g).symm
  rw [h1, stdGaussian_map_add, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem lintegral_add_std (v : E) (g : E → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g (x + v) ∂stdGaussian E =
      ∫⁻ x, ENNReal.ofReal (Real.exp (⟪v, x⟫ - ‖v‖ ^ 2 / 2)) * g x ∂stdGaussian E := by
  have h1 : ∫⁻ x, g (x + v) ∂stdGaussian E = ∫⁻ y, g y ∂(stdGaussian E).map (fun x => x + v) :=
    ((Homeomorph.addRight v).measurableEmbedding.lintegral_map g).symm
  rw [h1, stdGaussian_map_add, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
  rfl

theorem integrable_add_std_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (v : E) {g : E → G} :
    Integrable (fun x => g (x + v)) (stdGaussian E) ↔
      Integrable (fun x => Real.exp (⟪v, x⟫ - ‖v‖ ^ 2 / 2) • g x) (stdGaussian E) := by
  have h1 := (Homeomorph.addRight v).measurableEmbedding.integrable_map_iff (g := g) (μ := stdGaussian E)
  change Integrable g ((stdGaussian E).map (fun x => x + v)) ↔ Integrable (fun x => g (x + v)) _ at h1
  rw [← h1, stdGaussian_map_add, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

end Shift

section Scaled

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open BcoDim.Count

/-- The shift for `N(0, σ² I)`: `E g(X + δ) = E[exp(⟪δ, X⟫/σ² - ‖δ‖²/(2σ²)) g(X)]`. -/
theorem integral_add_gaussianScaled {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {σ : ℝ}
    (hσ : σ ≠ 0) (δ : E) (g : E → G) :
    ∫ x, g (x + δ) ∂gaussianScaled σ =
      ∫ x, Real.exp (⟪δ, x⟫ / σ ^ 2 - ‖δ‖ ^ 2 / (2 * σ ^ 2)) • g x ∂gaussianScaled σ := by
  rw [integral_gaussianScaled hσ, integral_gaussianScaled hσ]
  have h := integral_add_std (σ⁻¹ • δ) (fun w => g (σ • w))
  have e1 : ∀ w : E, σ • (w + σ⁻¹ • δ) = σ • w + δ := fun w => by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hσ, one_smul]
  simp only [e1] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only
  congr 2
  rw [inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, inv_pow, sq_abs]
  simp only [conj_trivial]
  field_simp

end Scaled

section ScaleComparison

/-- On `EuclideanSpace`: for `g ≥ 0` measurable and `0 < λ ≤ 1`, `λⁿ ∫⁻ g(λ w) ≤ ∫⁻ g(w)` under the standard
Gaussian law. -/
theorem lintegral_smul_le_euc {ι : Type*} [Fintype ι] (g : EuclideanSpace ℝ ι → ℝ≥0∞) (hg : Measurable g)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ENNReal.ofReal (lam ^ Fintype.card ι) * ∫⁻ w, g (lam • w) ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      ∫⁻ w, g w ∂stdGaussian (EuclideanSpace ℝ ι) := by
  set c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ (Fintype.card ι)
  have hc : 0 ≤ c := by positivity
  have hdm : Measurable fun x : EuclideanSpace ℝ ι => ENNReal.ofReal (stdDensity x) :=
    measurable_stdDensity.ennreal_ofReal
  rw [stdGaussian_density]
  rw [lintegral_withDensity_eq_lintegral_mul _ hdm (show Measurable fun w => g (lam • w) from
      hg.comp (measurable_const_smul lam)),
    lintegral_withDensity_eq_lintegral_mul _ hdm hg]
  simp only [Pi.mul_apply]
  -- the integrand of the left side, as a function of `λ w`
  set F : EuclideanSpace ℝ ι → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (c * Real.exp (-‖u‖ ^ 2 / (2 * lam ^ 2))) * g u with hF
  have hFm : Measurable F := by fun_prop
  have hleft : ∀ w : EuclideanSpace ℝ ι, ENNReal.ofReal (stdDensity w) * g (lam • w) = F (lam • w) := by
    intro w
    simp only [F, stdDensity_eq, norm_smul, Real.norm_eq_abs, abs_of_pos h0, mul_pow]
    congr 4
    field_simp
  simp_rw [hleft]
  have hmap : ∫⁻ w, F (lam • w) ∂(volume : Measure (EuclideanSpace ℝ ι)) =
      ENNReal.ofReal (|(lam ^ Module.finrank ℝ (EuclideanSpace ℝ ι))⁻¹|) * ∫⁻ u, F u := by
    rw [← lintegral_map hFm (measurable_const_smul lam), Measure.map_addHaar_smul volume h0.ne',
      lintegral_smul_measure]
    rfl
  rw [hmap, finrank_euclideanSpace, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  refine lintegral_mono fun u => ?_
  simp only [F]
  gcongr
  rw [stdDensity_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc
  have hl2 : lam ^ 2 ≤ 1 := by nlinarith
  have : ‖u‖ ^ 2 / 2 ≤ ‖u‖ ^ 2 / (2 * lam ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  rw [neg_div, neg_div]
  linarith

/-- On `E`: for `g ≥ 0` measurable and `0 < λ ≤ 1`, `λⁿ ∫⁻ g(λ W) ≤ ∫⁻ g(W)`, `n = dim E`. -/
theorem lintegral_smul_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (g : E → ℝ≥0∞) (hg : Measurable g) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam ≤ 1) :
    ENNReal.ofReal (lam ^ Module.finrank ℝ E) * ∫⁻ w, g (lam • w) ∂stdGaussian E ≤ ∫⁻ w, g w ∂stdGaussian E := by
  set f := coordIso E
  have hl := lintegral_isom f.symm (fun y => g (lam • y))
  have hr := lintegral_isom f.symm g
  have e : ∀ y, g (lam • f.symm y) = (g ∘ f.symm) (lam • y) := fun y => by simp
  have hl' : ∫⁻ x, g (lam • x) ∂stdGaussian E = ∫⁻ y, (g ∘ f.symm) (lam • y) ∂stdGaussian _ := by
    rw [← lintegral_isom f.symm (fun x => g (lam • x))]
    simp
  have hr' : ∫⁻ x, g x ∂stdGaussian E = ∫⁻ y, (g ∘ f.symm) y ∂stdGaussian _ := by
    rw [← lintegral_isom f.symm g]
    rfl
  rw [hl', hr']
  have := lintegral_smul_le_euc (g ∘ f.symm) (hg.comp (by fun_prop)) h0 h1
  simpa using this

end ScaleComparison

end BcoDim.Stage
