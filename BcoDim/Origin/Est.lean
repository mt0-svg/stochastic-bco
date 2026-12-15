/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Origin.Spec.Gauss
public import BcoDim.Stage.Gauss.Transfer
public import BcoDim.Lib.Bandit.FixedReadLaw
public import BcoDim.Lib.Bandit.N3.Calculus
public import BcoDim.Lib.Bandit.N3.Class
public import BcoDim.Lib.Probability.Median.SpecProduct

/-!
# The estimate of Lemma "Two-point estimate" of version 1.2 of the paper as an oracle machine

`estRead fr s`: from the query `(i, x)` and two independent standard Gaussian directions `W₁, W₂`, the machine plays
`fr i (x + s W₁)` and `fr i (x + s W₂)` and returns `s⁻¹ (H₀ - H₁) W₁` from its two observations: a fixed schedule of
two reads (`fixedRead`). Under the noise laws `N` its output has the law of `estVal` under
`estLaw E (N 0) (N 1)` (`olawN_estRead`), so the moments of Lemma "Two-point estimate" of version 1.2 of the paper (`EstMeanSpec`, `EstDirSpec`) are
those of the oracle under every noise of the class N3 (`estRead_moments`), and its bill is that of two plays at the
smoothing's level (`ecostN_estRead_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage

namespace BcoDim.Origin

variable {X ι E : Type} [MeasurableSpace X] [MeasurableSpace ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The plays of an estimate at the query `(i, x)` from the directions `(W₁, W₂)`: `fr i (x + s W₁)`, then
`fr i (x + s W₂)`. -/
noncomputable def estPt (fr : ι → E → X) (s : ℝ) (t : ℕ) (q : (ι × E) × (E × E)) : X :=
  fr q.1.1 (q.1.2 + s • if t = 0 then q.2.1 else q.2.2)

theorem measurable_estPt {fr : ι → E → X} (hfr : Measurable fun p : ι × E => fr p.1 p.2) (s : ℝ) (t : ℕ) :
    Measurable (estPt fr s t) := by
  unfold estPt
  by_cases ht : t = 0
  · simp only [ht, ↓reduceIte]
    exact hfr.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add ((measurable_fst.comp measurable_snd).const_smul s)))
  · simp only [ht, ↓reduceIte]
    exact hfr.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add ((measurable_snd.comp measurable_snd).const_smul s)))

/-- The estimate from the two observations: `s⁻¹ (H 0 - H 1) W₁`. -/
noncomputable def estOut (s : ℝ) (q : (ι × E) × (E × E)) (H : ℕ → ℝ) : E :=
  (s⁻¹ * (H 0 - H 1)) • q.2.1

theorem measurable_estOut (s : ℝ) :
    Measurable fun p : ((ι × E) × (E × E)) × (ℕ → ℝ) => estOut s p.1 p.2 := by
  unfold estOut
  exact (measurable_const.mul (((measurable_pi_apply 0).comp measurable_snd).sub
    ((measurable_pi_apply 1).comp measurable_snd))).smul (measurable_fst.comp (measurable_snd.comp measurable_fst))

/-- The oracle of Lemma "Two-point estimate" of version 1.2 of the paper at the scale `s` in the frame `fr`: two plays, one estimate of the gradient of
the smoothing at the query. -/
noncomputable def estRead (fr : ι → E → X) (hfr : Measurable fun p : ι × E => fr p.1 p.2) (s : ℝ) :
    Machine X (ι × E) E :=
  fixedRead ((stdGaussian E).prod (stdGaussian E)) 2 (measurable_estPt hfr s) (measurable_estOut (ι := ι) s)

theorem estRead_bound (fr : ι → E → X) (hfr : Measurable fun p : ι × E => fr p.1 p.2) (s : ℝ) :
    (estRead fr hfr s).bound = 2 := rfl

theorem measurable_estVal {ψ : E → ℝ} (hψ : Measurable ψ) (s : ℝ) (x : E) : Measurable (estVal ψ s x) := by
  unfold estVal
  refine (measurable_const.mul (((hψ.comp (measurable_const.add
    ((measurable_fst.comp measurable_fst).const_smul s))).add (measurable_fst.comp measurable_snd)).sub
    ((hψ.comp (measurable_const.add ((measurable_snd.comp measurable_fst).const_smul s))).add
      (measurable_snd.comp measurable_snd)))).smul (measurable_fst.comp measurable_fst)

instance isProbabilityMeasure_estLaw (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] :
    IsProbabilityMeasure (estLaw E ν₀ ν₁) := by
  unfold estLaw
  infer_instance

/-- The law of the oracle's output: the law of `estVal` under `estLaw E (N 0) (N 1)`. -/
theorem olawN_estRead {fr : ι → E → X} (hfr : Measurable fun p : ι × E => fr p.1 p.2) (s : ℝ) {φ : X → ℝ}
    (hφ : Measurable φ) (N : NoiseSeq) (i : ι) (x : E) :
    (estRead fr hfr s).olawN N φ (i, x) = (estLaw E (N 0) (N 1)).map (estVal (fun y => φ (fr i y)) s x) := by
  have hpair : Measurable fun z : ℕ → ℝ => (z 0, z 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hψ : Measurable fun y => φ (fr i y) := hφ.comp (hfr.comp (measurable_const.prodMk measurable_id))
  have h1 := Measure.map_prod_map ((stdGaussian E).prod (stdGaussian E)) (noiseOf N) measurable_id hpair
  rw [Measure.map_id, map_pair_noiseOf] at h1
  unfold estLaw
  rw [h1, Measure.map_map (measurable_estVal hψ s x) (measurable_id.prodMap hpair), estRead,
    Machine.olawN_fixedRead]
  congr 1

/-- The oracle's moments under every noise of the class N3 (Lemma "Two-point estimate" of version 1.2 of the paper at the scale `s`): square integrable,
unbiased for the gradient of the smoothing, directional second moments about the mean at most `(2 + 10 s² L²)/s²`, and
second moment about the mean at most `dim E` times that. -/
theorem estRead_moments (hM : EstMeanSpec) (hD : EstDirSpec) (hT : BcoDim.Lib.TraceMomentSpec) {fr : ι → E → X}
    (hfr : Measurable fun p : ι × E => fr p.1 p.2) {s L : ℝ} (hL : 0 ≤ L) (hs : 0 < s) {φ : X → ℝ}
    (hφ : Measurable φ) {N : NoiseSeq} (hN : N ∈ noiseN3) (i : ι)
    (hlip : ∀ x y, |φ (fr i x) - φ (fr i y)| ≤ L * ‖x - y‖) (x : E) :
    MemLp id 2 ((estRead fr hfr s).olawN N φ (i, x)) ∧
      ∫ γ, γ ∂((estRead fr hfr s).olawN N φ (i, x)) = steinGrad (fun y => φ (fr i y)) s x ∧
      (∀ u : E, ∫ γ, ⟪u, γ - steinGrad (fun y => φ (fr i y)) s x⟫ ^ 2 ∂((estRead fr hfr s).olawN N φ (i, x)) ≤
        (2 + 10 * s ^ 2 * L ^ 2) / s ^ 2 * ‖u‖ ^ 2) ∧
      ∫ γ, ‖γ - steinGrad (fun y => φ (fr i y)) s x‖ ^ 2 ∂((estRead fr hfr s).olawN N φ (i, x)) ≤
        (Module.finrank ℝ E : ℝ) * ((2 + 10 * s ^ 2 * L ^ 2) / s ^ 2) := by
  set ψ : E → ℝ := fun y => φ (fr i y) with hψ_def
  have hψm : Measurable ψ := hφ.comp (hfr.comp (measurable_const.prodMk measurable_id))
  have hint : ∀ t, Integrable (fun z : ℝ => z ^ 2) (N t : Measure ℝ) := fun t => by
    simpa using ((hN t : HasSubgaussianMGF id 1 (N t : Measure ℝ)).memLp 2).integrable_sq
  have hmean : ∀ t, ∫ z, z ∂(N t : Measure ℝ) = 0 := fun t => integral_id_of_mem (hN t)
  have hsq : ∀ t, ∫ z, z ^ 2 ∂(N t : Measure ℝ) ≤ 1 := fun t => integral_sq_le_one_of_mem (hN t)
  obtain ⟨hmem, hint_eq⟩ := hM E ψ L s (N 0) (N 1) x hL hs hlip (hint 0) (hint 1)
  have hdir := hD E ψ L s (N 0) (N 1) x hL hs hlip (hint 0) (hint 1) (hmean 0) (hmean 1) (hsq 0) (hsq 1)
  have hm := measurable_estVal hψm s x
  rw [olawN_estRead hfr s hφ N i x]
  refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).2 hmem, ?_, fun u => ?_, ?_⟩
  · rw [integral_map (f := fun γ : E => γ) hm.aemeasurable aestronglyMeasurable_id]
    exact hint_eq
  · rw [integral_map hm.aemeasurable (by fun_prop)]
    exact hdir u
  · rw [integral_map hm.aemeasurable (by fun_prop)]
    exact hT _ _ _ (fun p => estVal ψ s x p - steinGrad ψ s x) _ (hmem.sub (memLp_const _)) hdir

/-- The oracle's bill: two plays at the smoothing's level, `2 G (F_s x - f⋆)`, when the bill of a play at `fr i y` is
at most `G (φ (fr i y) - f⋆)`. -/
theorem ecostN_estRead_le {fr : ι → E → X} (hfr : Measurable fun p : ι × E => fr p.1 p.2) {s L G fstar : ℝ}
    (hL : 0 ≤ L) (hG : 0 ≤ G) {φ : X → ℝ} {b : X → ℝ≥0∞} (hb : Measurable b) (N : NoiseSeq) (i : ι)
    (hlip : ∀ x y, |φ (fr i x) - φ (fr i y)| ≤ L * ‖x - y‖) (hlow : ∀ y, fstar ≤ φ (fr i y))
    (hbill : ∀ y, b (fr i y) ≤ ENNReal.ofReal (G * (φ (fr i y) - fstar))) (x : E) :
    (estRead fr hfr s).ecostN N φ b (i, x) ≤
      ENNReal.ofReal (2 * (G * (smoothed (fun y => φ (fr i y)) s x - fstar))) := by
  set ψ : E → ℝ := fun y => φ (fr i y) with hψ_def
  have hcont : Continuous ψ := continuous_of_lip hlip
  set f : E → ℝ≥0∞ := fun w => ENNReal.ofReal (G * (ψ (x + s • w) - fstar)) with hf_def
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((hcont.measurable.comp (measurable_const.add (measurable_id.const_smul s))).sub measurable_const))
  have hfst : ∫⁻ ω, f ω.1 ∂((stdGaussian E).prod (stdGaussian E)) = ∫⁻ w, f w ∂stdGaussian E := by
    rw [lintegral_prod (fun ω : E × E => f ω.1) (hfm.comp measurable_fst).aemeasurable]
    simp
  have hsnd : ∫⁻ ω, f ω.2 ∂((stdGaussian E).prod (stdGaussian E)) = ∫⁻ w, f w ∂stdGaussian E := by
    rw [lintegral_prod (fun ω : E × E => f ω.2) (hfm.comp measurable_snd).aemeasurable]
    simp
  have hI : Integrable (fun w => G * (ψ (x + s • w) - fstar)) (stdGaussian E) :=
    ((integrable_comp_affine hL hlip x s).sub (integrable_const fstar)).const_mul G
  have hnn : ∀ w : E, 0 ≤ G * (ψ (x + s • w) - fstar) := fun w => mul_nonneg hG (sub_nonneg.2 (hlow _))
  have heq : ∫ w, G * (ψ (x + s • w) - fstar) ∂stdGaussian E = G * (smoothed ψ s x - fstar) := by
    rw [integral_const_mul, integral_sub (integrable_comp_affine hL hlip x s) (integrable_const fstar)]
    simp only [smoothed, ψ, integral_const, probReal_univ, one_smul]
  have ha : 0 ≤ G * (smoothed ψ s x - fstar) := heq ▸ integral_nonneg hnn
  have hval : ∫⁻ w, f w ∂stdGaussian E = ENNReal.ofReal (G * (smoothed ψ s x - fstar)) := by
    rw [hf_def, ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hnn), heq]
  rw [estRead, Machine.fixedRead_ecostN _ _ _ _ hb (i, x)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, estPt, one_ne_zero, ↓reduceIte]
  calc ∫⁻ ω, (b (fr i (x + s • ω.1)) + b (fr i (x + s • ω.2))) ∂((stdGaussian E).prod (stdGaussian E))
      ≤ ∫⁻ ω, (f ω.1 + f ω.2) ∂((stdGaussian E).prod (stdGaussian E)) :=
        lintegral_mono fun ω => add_le_add (hbill _) (hbill _)
    _ = ∫⁻ ω, f ω.1 ∂((stdGaussian E).prod (stdGaussian E)) + ∫⁻ ω, f ω.2 ∂((stdGaussian E).prod (stdGaussian E)) :=
        lintegral_add_left (hfm.comp measurable_fst) _
    _ = ENNReal.ofReal (2 * (G * (smoothed ψ s x - fstar))) := by
        rw [hfst, hsnd, hval, ← ENNReal.ofReal_add ha ha, two_mul]

end BcoDim.Origin
