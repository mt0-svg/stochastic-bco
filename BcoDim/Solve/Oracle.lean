/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.OracleGauss
public import BcoDim.Solve.OracleLaw

/-!
# The oracle (O) of the solve

`oracleAnti_spec : OracleAntiSpec` (the oracle lemma). The output law is the image of
`P = stdGaussian F ⊗ (N 0 ⊗ N 1)` by `antiVal` (`olawN_antiRead`), whose value at `(W, (ζ₀, ζ₁))` is `c (D W + d) T W`
with the read difference `D W = φ_i(y + sW) - φ_i(y - sW)` and the noise difference `d = ζ₀ - ζ₁`. By Fubini over
the noises, with `E d = 0` and `E d² ≤ 2`: the mean is `c T E[D W • W] = 2 s c T ∇F_s(y)` (`integral_antiDiff_smul`)
and the second moment is `c² (E D² ‖T W‖² + E d² E ‖T W‖²)`, at most `c² (3 e (2 s Λ)² + 2) E ‖T W‖²`
(`integral_sq_mul_norm_clm_sq_le`, `D` centred and `2 s Λ`-Lipschitz). The bill is `ecostN_antiRead_le`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage

namespace BcoDim.Solve

/-- The noise difference `ζ₀ - ζ₁` of two centred laws of second moment at most one: integrable with its square,
centred, of second moment at most two. -/
private lemma noiseDiff_facts {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (h0 : MemLp id 2 ν₀) (h1 : MemLp id 2 ν₁) (hm0 : ∫ x, x ∂ν₀ = 0) (hm1 : ∫ x, x ∂ν₁ = 0)
    (hs0 : ∫ x, x ^ 2 ∂ν₀ ≤ 1) (hs1 : ∫ x, x ^ 2 ∂ν₁ ≤ 1) :
    Integrable (fun y : ℝ × ℝ => y.1 - y.2) (ν₀.prod ν₁) ∧
      Integrable (fun y : ℝ × ℝ => (y.1 - y.2) ^ 2) (ν₀.prod ν₁) ∧
      ∫ y, (y.1 - y.2) ∂(ν₀.prod ν₁) = 0 ∧ ∫ y, (y.1 - y.2) ^ 2 ∂(ν₀.prod ν₁) ≤ 2 := by
  have hi0 : Integrable (fun x : ℝ => x) ν₀ := h0.integrable one_le_two
  have hi1 : Integrable (fun x : ℝ => x) ν₁ := h1.integrable one_le_two
  have hq0 : Integrable (fun x : ℝ => x ^ 2) ν₀ := h0.integrable_sq
  have hq1 : Integrable (fun x : ℝ => x ^ 2) ν₁ := h1.integrable_sq
  have hA : Integrable (fun y : ℝ × ℝ => y.1) (ν₀.prod ν₁) := hi0.comp_fst ν₁
  have hB : Integrable (fun y : ℝ × ℝ => y.2) (ν₀.prod ν₁) := hi1.comp_snd ν₀
  have hA2 : Integrable (fun y : ℝ × ℝ => y.1 ^ 2) (ν₀.prod ν₁) := hq0.comp_fst ν₁
  have hB2 : Integrable (fun y : ℝ × ℝ => y.2 ^ 2) (ν₀.prod ν₁) := hq1.comp_snd ν₀
  have hAB : Integrable (fun y : ℝ × ℝ => y.1 * y.2) (ν₀.prod ν₁) := hi0.mul_prod hi1
  have e : (fun y : ℝ × ℝ => (y.1 - y.2) ^ 2) = fun y => y.1 ^ 2 + y.2 ^ 2 - 2 * (y.1 * y.2) := by
    funext y
    ring
  have hsq : Integrable (fun y : ℝ × ℝ => (y.1 - y.2) ^ 2) (ν₀.prod ν₁) := by
    rw [e]
    exact (hA2.add hB2).sub (hAB.const_mul 2)
  refine ⟨hA.sub hB, hsq, ?_, ?_⟩
  · rw [integral_sub hA hB, integral_fun_fst (fun x : ℝ => x), integral_fun_snd (fun x : ℝ => x), hm0, hm1]
    simp
  · have hS : Integrable (fun y : ℝ × ℝ => y.1 ^ 2 + y.2 ^ 2) (ν₀.prod ν₁) := hA2.add hB2
    have hC : Integrable (fun y : ℝ × ℝ => 2 * (y.1 * y.2)) (ν₀.prod ν₁) := hAB.const_mul 2
    rw [e, integral_sub hS hC, integral_add hA2 hB2, integral_const_mul,
      integral_fun_fst (fun x : ℝ => x ^ 2), integral_fun_snd (fun x : ℝ => x ^ 2),
      integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x), hm0]
    simp only [probReal_univ, one_smul, zero_mul, mul_zero, sub_zero]
    linarith

section Moments

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] in
/-- The value of the estimate from the read difference and the noise difference. -/
private lemma antiVal_eq (φ : F → ℝ) (s : ℝ) (y : F) (c : ℝ) (T : F →L[ℝ] E) (p : F × (ℝ × ℝ)) :
    antiVal φ s y c T p = (c * ((φ (y + s • p.1) - φ (y - s • p.1)) + (p.2.1 - p.2.2))) • T p.1 := by
  unfold antiVal
  congr 1
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] in
private lemma norm_antiVal_sq (φ : F → ℝ) (s : ℝ) (y : F) (c : ℝ) (T : F →L[ℝ] E) (p : F × (ℝ × ℝ)) :
    ‖antiVal φ s y c T p‖ ^ 2 = c ^ 2 * ((φ (y + s • p.1) - φ (y - s • p.1)) ^ 2 * ‖T p.1‖ ^ 2 +
      2 * ((φ (y + s • p.1) - φ (y - s • p.1)) ^ 1 * ‖T p.1‖ ^ 2 * (p.2.1 - p.2.2)) +
      ‖T p.1‖ ^ 2 * (p.2.1 - p.2.2) ^ 2) := by
  rw [antiVal_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The moments of the antithetic estimate under `stdGaussian F ⊗ (ν₀ ⊗ ν₁)` for centred noises of second moment at
most one: square integrable, of mean `2 s c T ∇F_s(y)`, of second moment at most
`c² (12 e s² Λ² + 2) E ‖T W‖²`. -/
theorem antiVal_moments {φ : F → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hφ : ∀ x y, |φ x - φ y| ≤ Λ * ‖x - y‖) (y : F)
    {s : ℝ} (hs : 0 < s) (c : ℝ) (T : F →L[ℝ] E) {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure ν₁] (h0 : MemLp id 2 ν₀) (h1 : MemLp id 2 ν₁) (hm0 : ∫ x, x ∂ν₀ = 0)
    (hm1 : ∫ x, x ∂ν₁ = 0) (hs0 : ∫ x, x ^ 2 ∂ν₀ ≤ 1) (hs1 : ∫ x, x ^ 2 ∂ν₁ ≤ 1) :
    MemLp (antiVal φ s y c T) 2 ((stdGaussian F).prod (ν₀.prod ν₁)) ∧
      ∫ p, antiVal φ s y c T p ∂((stdGaussian F).prod (ν₀.prod ν₁)) = (2 * s * c) • T (steinGrad φ s y) ∧
      ∫ p, ‖antiVal φ s y c T p‖ ^ 2 ∂((stdGaussian F).prod (ν₀.prod ν₁)) ≤
        c ^ 2 * (12 * Real.exp 1 * s ^ 2 * Λ ^ 2 + 2) * ∫ w, ‖T w‖ ^ 2 ∂stdGaussian F := by
  obtain ⟨hd, hd2, hdm, hds⟩ := noiseDiff_facts h0 h1 hm0 hm1 hs0 hs1
  set D : F → ℝ := fun w => φ (y + s • w) - φ (y - s • w) with hD_def
  have hK : 0 ≤ 2 * s * Λ := by positivity
  have hDlip : ∀ w w', |D w - D w'| ≤ 2 * s * Λ * ‖w - w'‖ := fun w w' => by
    have h := lip_antiDiff hφ y s w w'
    rwa [abs_of_pos hs] at h
  have hD0 : ∫ w, D w ∂stdGaussian F = 0 := integral_antiDiff φ y s
  have hφm : Measurable φ := (continuous_of_lip hφ).measurable
  have hm : Measurable (antiVal φ s y c T) := measurable_antiVal hφm s y c T
  have hT2 : Integrable (fun w => ‖T w‖ ^ 2) (stdGaussian F) := integrable_norm_clm_sq T
  have hDT : Integrable (fun w => D w ^ 2 * ‖T w‖ ^ 2) (stdGaussian F) :=
    integrable_lip_pow_mul_norm_clm_sq hK hDlip 2 T
  have hD1T : Integrable (fun w => D w ^ 1 * ‖T w‖ ^ 2) (stdGaussian F) :=
    integrable_lip_pow_mul_norm_clm_sq hK hDlip 1 T
  have I1 : Integrable (fun p : F × (ℝ × ℝ) => D p.1 ^ 2 * ‖T p.1‖ ^ 2)
      ((stdGaussian F).prod (ν₀.prod ν₁)) := hDT.comp_fst _
  have I2 : Integrable (fun p : F × (ℝ × ℝ) => D p.1 ^ 1 * ‖T p.1‖ ^ 2 * (p.2.1 - p.2.2))
      ((stdGaussian F).prod (ν₀.prod ν₁)) := hD1T.mul_prod hd
  have I3 : Integrable (fun p : F × (ℝ × ℝ) => ‖T p.1‖ ^ 2 * (p.2.1 - p.2.2) ^ 2)
      ((stdGaussian F).prod (ν₀.prod ν₁)) := hT2.mul_prod hd2
  have esq : (fun p => ‖antiVal φ s y c T p‖ ^ 2) = fun p : F × (ℝ × ℝ) =>
      c ^ 2 * (D p.1 ^ 2 * ‖T p.1‖ ^ 2 + 2 * (D p.1 ^ 1 * ‖T p.1‖ ^ 2 * (p.2.1 - p.2.2)) +
        ‖T p.1‖ ^ 2 * (p.2.1 - p.2.2) ^ 2) := funext fun p => norm_antiVal_sq φ s y c T p
  have hsqI : Integrable (fun p => ‖antiVal φ s y c T p‖ ^ 2) ((stdGaussian F).prod (ν₀.prod ν₁)) := by
    rw [esq]
    exact ((I1.add (I2.const_mul 2)).add I3).const_mul _
  have hmem : MemLp (antiVal φ s y c T) 2 ((stdGaussian F).prod (ν₀.prod ν₁)) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hsqI
  refine ⟨hmem, ?_, ?_⟩
  · -- the mean, by Fubini over the noises
    have hint : Integrable (antiVal φ s y c T) ((stdGaussian F).prod (ν₀.prod ν₁)) := hmem.integrable one_le_two
    rw [integral_prod _ hint]
    have hinner : ∀ w : F, ∫ z, antiVal φ s y c T (w, z) ∂(ν₀.prod ν₁) = T ((c * D w) • w) := by
      intro w
      have e : (fun z : ℝ × ℝ => antiVal φ s y c T (w, z)) =
          fun z => (c * (D w + (z.1 - z.2))) • T w := funext fun z => antiVal_eq φ s y c T (w, z)
      have hc : Integrable (fun z : ℝ × ℝ => c * (D w + (z.1 - z.2))) (ν₀.prod ν₁) :=
        ((integrable_const (D w)).add hd).const_mul c
      rw [e, integral_smul_const, integral_const_mul, integral_add (integrable_const _) hd, hdm,
        integral_const, probReal_univ, one_smul, add_zero, map_smul]
    simp only [hinner]
    have hs1' : Integrable (fun w : F => φ (y + s • w) • w) (stdGaussian F) := integrable_comp_affine_smul hΛ hφ y s
    have hs2' : Integrable (fun w : F => φ (y - s • w) • w) (stdGaussian F) := by
      have h := integrable_comp_affine_smul hΛ hφ y (-s)
      simpa only [neg_smul, ← sub_eq_add_neg] using h
    have hDw : Integrable (fun w : F => D w • w) (stdGaussian F) := by
      have e : (fun w : F => D w • w) = fun w => φ (y + s • w) • w - φ (y - s • w) • w :=
        funext fun w => sub_smul _ _ _
      rw [e]
      exact hs1'.sub hs2'
    have hcDw : Integrable (fun w : F => (c * D w) • w) (stdGaussian F) := by
      have e : (fun w : F => (c * D w) • w) = fun w => c • (D w • w) := funext fun w => mul_smul _ _ _
      rw [e]
      exact hDw.smul c
    rw [T.integral_comp_comm hcDw]
    have e : (fun w : F => (c * D w) • w) = fun w => c • (D w • w) := funext fun w => mul_smul _ _ _
    rw [e, integral_smul, integral_antiDiff_smul hΛ hφ y hs.ne', smul_smul, map_smul]
    congr 1
    ring
  · -- the second moment
    have I2' : Integrable (fun p : F × (ℝ × ℝ) => 2 * (D p.1 ^ 1 * ‖T p.1‖ ^ 2 * (p.2.1 - p.2.2)))
        ((stdGaussian F).prod (ν₀.prod ν₁)) := I2.const_mul 2
    have I12 : Integrable (fun p : F × (ℝ × ℝ) => D p.1 ^ 2 * ‖T p.1‖ ^ 2 +
        2 * (D p.1 ^ 1 * ‖T p.1‖ ^ 2 * (p.2.1 - p.2.2))) ((stdGaussian F).prod (ν₀.prod ν₁)) := I1.add I2'
    rw [esq, integral_const_mul, integral_add I12 I3, integral_add I1 I2',
      integral_const_mul, integral_fun_fst (fun w => D w ^ 2 * ‖T w‖ ^ 2),
      integral_prod_mul (fun w => D w ^ 1 * ‖T w‖ ^ 2) (fun z : ℝ × ℝ => z.1 - z.2),
      integral_prod_mul (fun w => ‖T w‖ ^ 2) (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2), hdm]
    simp only [probReal_univ, one_smul, mul_zero, add_zero]
    have hlipD := integral_sq_mul_norm_clm_sq_le hK hDlip hD0 T
    have hTn : 0 ≤ ∫ w, ‖T w‖ ^ 2 ∂stdGaussian F := integral_nonneg fun w => sq_nonneg _
    have h3 : (∫ w, ‖T w‖ ^ 2 ∂stdGaussian F) * ∫ z, (z.1 - z.2) ^ 2 ∂(ν₀.prod ν₁) ≤
        (∫ w, ‖T w‖ ^ 2 ∂stdGaussian F) * 2 := mul_le_mul_of_nonneg_left hds hTn
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    have hsum : ∫ w, D w ^ 2 * ‖T w‖ ^ 2 ∂stdGaussian F +
        (∫ w, ‖T w‖ ^ 2 ∂stdGaussian F) * ∫ z, (z.1 - z.2) ^ 2 ∂(ν₀.prod ν₁) ≤
        (12 * Real.exp 1 * s ^ 2 * Λ ^ 2 + 2) * ∫ w, ‖T w‖ ^ 2 ∂stdGaussian F := by
      have e : 3 * Real.exp 1 * (2 * s * Λ) ^ 2 = 12 * Real.exp 1 * s ^ 2 * Λ ^ 2 := by ring
      rw [e] at hlipD
      nlinarith
    calc c ^ 2 * (∫ w, D w ^ 2 * ‖T w‖ ^ 2 ∂stdGaussian F +
          (∫ w, ‖T w‖ ^ 2 ∂stdGaussian F) * ∫ z, (z.1 - z.2) ^ 2 ∂(ν₀.prod ν₁))
        ≤ c ^ 2 * ((12 * Real.exp 1 * s ^ 2 * Λ ^ 2 + 2) * ∫ w, ‖T w‖ ^ 2 ∂stdGaussian F) :=
          mul_le_mul_of_nonneg_left hsum hc2
      _ = _ := by ring

end Moments

section Read

variable {X ι E F : Type} [MeasurableSpace X] [MeasurableSpace ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The moments of the antithetic oracle at one input and one query under a noise of the class N3, for a loss
`Λ`-Lipschitz on the input's frame: square integrable, of mean `2 s c T_i ∇F_s(q (i, z))`, of second moment at most
`c² (12 e s² Λ² + 2) E ‖T_i W‖²`. No lower bound on the loss is used. -/
theorem antiRead_moments {fr : ι → F → X} (hfr : Measurable fun p : ι × F => fr p.1 p.2) {q : ι × E → F}
    (hq : Measurable q) {s : ℝ} (hs : 0 < s) {T : ι → F →L[ℝ] E} (hT : Measurable fun p : ι × F => T p.1 p.2)
    (c : ℝ) {φ : X → ℝ} (hφ : Measurable φ) {Λ : ℝ} (hΛ : 0 ≤ Λ) {N : NoiseSeq} (hN : N ∈ noiseN3) {i : ι}
    (hlip : ∀ x y, |φ (fr i x) - φ (fr i y)| ≤ Λ * ‖x - y‖) (z : E) :
    MemLp id 2 ((antiRead fr hfr q hq s T hT c).olawN N φ (i, z)) ∧
      ∫ γ, γ ∂((antiRead fr hfr q hq s T hT c).olawN N φ (i, z)) =
        (2 * s * c) • T i (steinGrad (fun x => φ (fr i x)) s (q (i, z))) ∧
      ∫ γ, ‖γ‖ ^ 2 ∂((antiRead fr hfr q hq s T hT c).olawN N φ (i, z)) ≤
        c ^ 2 * (12 * Real.exp 1 * s ^ 2 * Λ ^ 2 + 2) * ∫ w, ‖T i w‖ ^ 2 ∂stdGaussian F := by
  have hnoise : ∀ t, MemLp id 2 (N t : Measure ℝ) ∧ ∫ x, x ∂(N t : Measure ℝ) = 0 ∧
      ∫ x, x ^ 2 ∂(N t : Measure ℝ) ≤ 1 := fun t =>
    ⟨by simpa using (hN t : HasSubgaussianMGF id 1 (N t : Measure ℝ)).memLp 2, integral_id_of_mem (hN t),
      integral_sq_le_one_of_mem (hN t)⟩
  have hmom := antiVal_moments hΛ hlip (q (i, z)) hs c (T i) (hnoise 0).1 (hnoise 1).1 (hnoise 0).2.1
    (hnoise 1).2.1 (hnoise 0).2.2 (hnoise 1).2.2
  have hmeas : Measurable (antiVal (fun x => φ (fr i x)) s (q (i, z)) c (T i)) :=
    measurable_antiVal ((continuous_of_lip hlip).measurable) s _ c (T i)
  rw [olawN_antiRead hfr hq s hT c hφ N i z]
  refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id hmeas.aemeasurable).2 hmom.1, ?_, ?_⟩
  · rw [integral_map (f := fun γ : E => γ) hmeas.aemeasurable aestronglyMeasurable_id]
    exact hmom.2.1
  · rw [integral_map hmeas.aemeasurable (by fun_prop : AEStronglyMeasurable (fun γ : E => ‖γ‖ ^ 2) _)]
    exact hmom.2.2

end Read

/-- The oracle (O) of the solve (the oracle lemma): the antithetic pair satisfies `OracleSpecN`. -/
theorem oracleAnti_spec : OracleAntiSpec := by
  intro X ι E F _ _ _ _ _ _ _ _ _ _ _ _ fr hfr q hq T hT s c Λ Gb fstar ν₂ φ b adm β hs hΛ hGb hφ hb hlip hlow
    hbill hν hβ
  refine ⟨fun N hN i hi z => (antiRead_moments hfr hq hs hT c hφ hΛ hN (hlip i hi) z).1,
    fun N hN i hi z => (antiRead_moments hfr hq hs hT c hφ hΛ hN (hlip i hi) z).2.1,
    fun N hN i hi z => (antiRead_moments hfr hq hs hT c hφ hΛ hN (hlip i hi) z).2.2.trans (hν i hi),
    fun N hN i hi z => ?_⟩
  exact (ecostN_antiRead_le hfr hq s hT c hΛ hGb hb N i (hlip i hi) (hlow i hi) (hbill i hi) z).trans
    (ENNReal.ofReal_le_ofReal (hβ i hi z))

end BcoDim.Solve
