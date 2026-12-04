/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.SpecOracle
public import BcoDim.Lib.Bandit.FixedReadLaw
public import BcoDim.Lib.Bandit.N3.Calculus

/-!
# The law and the bill of the antithetic oracle

`antiRead` is a fixed schedule of two reads (`fixedRead`), so under the noise laws `N` its output at `(i, z)` has the
law of `antiVal` under `stdGaussian F ⊗ (N 0 ⊗ N 1)` (`olawN_antiRead`, from `olawN_fixedRead` and
`map_pair_noiseOf`), and its bill is that of its two plays, `fr i (y + sW)` and `fr i (y - sW)`, each of mean bill
`G_b (F_s(y) - f⋆)` (`ecostN_antiRead_le`, `W` and `-W` having the same law).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage

namespace BcoDim.Solve

variable {X ι E F : Type} [MeasurableSpace X] [MeasurableSpace ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem measurable_antiVal {φ : F → ℝ} (hφ : Measurable φ) (s : ℝ) (y : F) (c : ℝ) (T : F →L[ℝ] E) :
    Measurable (antiVal φ s y c T) := by
  unfold antiVal
  have h1 : Measurable fun p : F × (ℝ × ℝ) => φ (y + s • p.1) :=
    hφ.comp (measurable_const.add (measurable_fst.const_smul s))
  have h2 : Measurable fun p : F × (ℝ × ℝ) => φ (y - s • p.1) :=
    hφ.comp (measurable_const.sub (measurable_fst.const_smul s))
  have h3 : Measurable fun p : F × (ℝ × ℝ) => T p.1 := T.continuous.measurable.comp measurable_fst
  exact (measurable_const.mul ((h1.add (measurable_fst.comp measurable_snd)).sub
    (h2.add (measurable_snd.comp measurable_snd)))).smul h3

/-- The law of the oracle's output: the law of `antiVal` under `stdGaussian F ⊗ (N 0 ⊗ N 1)`. -/
theorem olawN_antiRead {fr : ι → F → X} (hfr : Measurable fun p : ι × F => fr p.1 p.2) {q : ι × E → F}
    (hq : Measurable q) (s : ℝ) {T : ι → F →L[ℝ] E} (hT : Measurable fun p : ι × F => T p.1 p.2) (c : ℝ)
    {φ : X → ℝ} (hφ : Measurable φ) (N : NoiseSeq) (i : ι) (z : E) :
    (antiRead fr hfr q hq s T hT c).olawN N φ (i, z) =
      ((stdGaussian F).prod ((N 0 : Measure ℝ).prod (N 1 : Measure ℝ))).map
        (antiVal (fun x => φ (fr i x)) s (q (i, z)) c (T i)) := by
  have hpair : Measurable fun z : ℕ → ℝ => (z 0, z 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hψ : Measurable fun y => φ (fr i y) := hφ.comp (hfr.comp (measurable_const.prodMk measurable_id))
  have h1 := Measure.map_prod_map (stdGaussian F) (noiseOf N) measurable_id hpair
  rw [Measure.map_id, map_pair_noiseOf] at h1
  rw [h1, Measure.map_map (measurable_antiVal hψ s (q (i, z)) c (T i)) (measurable_id.prodMap hpair), antiRead,
    Machine.olawN_fixedRead]
  congr 1
  funext p
  simp only [Function.comp_apply, Prod.map_apply', id_eq, antiOut, antiPt, fixedHist, antiVal,
    Nat.zero_lt_two, Nat.one_lt_two, one_ne_zero, ↓reduceIte, neg_smul, ← sub_eq_add_neg]

omit [FiniteDimensional ℝ E] in
/-- The oracle's bill: two plays at the smoothing's level, `2 G_b (F_s(q (i, z)) - f⋆)`, when the bill of a play at
`fr i x` is at most `G_b (φ (fr i x) - f⋆)`. -/
theorem ecostN_antiRead_le {fr : ι → F → X} (hfr : Measurable fun p : ι × F => fr p.1 p.2) {q : ι × E → F}
    (hq : Measurable q) (s : ℝ) {T : ι → F →L[ℝ] E} (hT : Measurable fun p : ι × F => T p.1 p.2) (c : ℝ)
    {Λ Gb fstar : ℝ} (hΛ : 0 ≤ Λ) (hGb : 0 ≤ Gb) {φ : X → ℝ} {b : X → ℝ≥0∞} (hb : Measurable b) (N : NoiseSeq)
    (i : ι) (hlip : ∀ x y, |φ (fr i x) - φ (fr i y)| ≤ Λ * ‖x - y‖) (hlow : ∀ x, fstar ≤ φ (fr i x))
    (hbill : ∀ x, b (fr i x) ≤ ENNReal.ofReal (Gb * (φ (fr i x) - fstar))) (z : E) :
    (antiRead fr hfr q hq s T hT c).ecostN N φ b (i, z) ≤
      ENNReal.ofReal (2 * Gb * (smoothed (fun x => φ (fr i x)) s (q (i, z)) - fstar)) := by
  set ψ : F → ℝ := fun y => φ (fr i y) with hψ_def
  have hlip' : ∀ x y, |ψ x - ψ y| ≤ Λ * ‖x - y‖ := hlip
  have hcont : Continuous ψ := continuous_of_lip hlip'
  set f : F → ℝ≥0∞ := fun w => ENNReal.ofReal (Gb * (ψ (q (i, z) + s • w) - fstar)) with hf_def
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((hcont.measurable.comp (measurable_const.add (measurable_id.const_smul s))).sub measurable_const))
  have hI : Integrable (fun w => Gb * (ψ (q (i, z) + s • w) - fstar)) (stdGaussian F) :=
    ((integrable_comp_affine hΛ hlip' (q (i, z)) s).sub (integrable_const fstar)).const_mul Gb
  have hnn : ∀ w : F, 0 ≤ Gb * (ψ (q (i, z) + s • w) - fstar) := fun w =>
    mul_nonneg hGb (sub_nonneg.2 (hlow _))
  have heq : ∫ w, Gb * (ψ (q (i, z) + s • w) - fstar) ∂stdGaussian F =
      Gb * (smoothed ψ s (q (i, z)) - fstar) := by
    rw [integral_const_mul, integral_sub (integrable_comp_affine hΛ hlip' (q (i, z)) s)
      (integrable_const fstar)]
    simp only [smoothed, integral_const, probReal_univ, one_smul]
  have ha : 0 ≤ Gb * (smoothed ψ s (q (i, z)) - fstar) := heq ▸ integral_nonneg hnn
  have hval : ∫⁻ w, f w ∂stdGaussian F = ENNReal.ofReal (Gb * (smoothed ψ s (q (i, z)) - fstar)) := by
    rw [hf_def, ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hnn), heq]
  have hneg : ∫⁻ w, f (-w) ∂stdGaussian F = ∫⁻ w, f w ∂stdGaussian F :=
    lintegral_isom (LinearIsometryEquiv.neg ℝ (E := F)) f
  have hpt : ∀ ω : F, q (i, z) + (-s) • ω = q (i, z) + s • (-ω) := fun ω => by
    rw [neg_smul, smul_neg]
  rw [antiRead, Machine.fixedRead_ecostN _ _ _ _ hb (i, z)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, antiPt, one_ne_zero, ↓reduceIte]
  calc ∫⁻ ω, (b (fr i (q (i, z) + s • ω)) + b (fr i (q (i, z) + (-s) • ω))) ∂stdGaussian F
      ≤ ∫⁻ ω, (f ω + f (-ω)) ∂stdGaussian F :=
        lintegral_mono fun ω => add_le_add (hbill _) (by rw [hpt]; exact hbill _)
    _ = ∫⁻ ω, f ω ∂stdGaussian F + ∫⁻ ω, f (-ω) ∂stdGaussian F := lintegral_add_left hfm _
    _ = ENNReal.ofReal (2 * Gb * (smoothed ψ s (q (i, z)) - fstar)) := by
        rw [hneg, hval, ← ENNReal.ofReal_add ha ha]
        congr 1
        ring

end BcoDim.Solve
