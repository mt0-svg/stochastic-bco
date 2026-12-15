/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Median.SpecProduct
import BcoDim.Lib.Probability.Median.MedianTrick
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The product test: proofs

The mean square error of the product `⟪g + ξ₁, g + ξ₂⟫` of two independent centred vectors
is at most `2 s ‖g‖² + s t`, and the median of `J` independent products is within
`2 (2 s ‖g‖² + s t)^{1/2}` of `‖g‖²` off an event of probability `exp (-J/8)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- A centred integrable vector paired with a fixed vector has mean zero. -/
private lemma integral_inner_left_eq_zero {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ξ : Ω → E} (hξ : Integrable ξ μ) (hc : μ[ξ] = 0) (u : E) :
    ∫ ω, ⟪u, ξ ω⟫ ∂μ = 0 := by
  rw [integral_inner hξ u, hc, inner_zero_right]

/-- Independence factors the integral of a product of functions of independent variables. -/
private lemma integral_mul_of_indepFun {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E]
    {X Y : Ω → E} (hXY : IndepFun X Y μ) (hX : Measurable X) (hY : Measurable Y)
    {F G : E → ℝ} (hF : Measurable F) (hG : Measurable G) :
    ∫ ω, F (X ω) * G (Y ω) ∂μ = (∫ ω, F (X ω) ∂μ) * ∫ ω, G (Y ω) ∂μ :=
  hXY.integral_comp_mul_comp hX.aemeasurable hY.aemeasurable hF.aestronglyMeasurable
    hG.aestronglyMeasurable

/-- A product of functions of independent integrable variables is integrable. -/
private lemma integrable_mul_of_indepFun {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E]
    {X Y : Ω → E} (hXY : IndepFun X Y μ)
    {F G : E → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hFX : Integrable (fun ω => F (X ω)) μ) (hGY : Integrable (fun ω => G (Y ω)) μ) :
    Integrable (fun ω => F (X ω) * G (Y ω)) μ :=
  (hXY.comp hF hG).integrable_mul hFX hGY

/-- The product of two inner products of one vector with two fixed vectors is integrable. -/
private lemma integrable_inner_mul_inner_right {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ξ : Ω → E} (hξ : MemLp ξ 2 μ) (u v : E) :
    Integrable (fun ω => ⟪ξ ω, u⟫ * ⟪ξ ω, v⟫) μ :=
  (hξ.inner_const u).integrable_mul (hξ.inner_const v)

/-- The product of two inner products of two fixed vectors with one vector is integrable. -/
private lemma integrable_inner_mul_inner_left {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ξ : Ω → E} (hξ : MemLp ξ 2 μ) (u v : E) :
    Integrable (fun ω => ⟪u, ξ ω⟫ * ⟪v, ξ ω⟫) μ :=
  (hξ.const_inner u).integrable_mul (hξ.const_inner v)

/-- The square of an inner product expands over an orthonormal basis. -/
private lemma inner_sq_eq_sum_sum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (x y : E) :
    ⟪x, y⟫ ^ 2 = ∑ k, ∑ l, (⟪x, b k⟫ * ⟪x, b l⟫) * (⟪b k, y⟫ * ⟪b l, y⟫) := by
  rw [← b.sum_inner_mul_inner x y, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring


/-- The mean square of the inner product of two independent vectors is at most `s t`: in an
orthonormal basis `b`, the square expands into products of functions of `ξ₁` and of `ξ₂`, and
the directional bound on `ξ₂` bounds the quadratic form in the second moments of `ξ₂`. -/
private lemma integral_sq_inner_le {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {ξ₁ ξ₂ : Ω → E} (hm₁ : Measurable ξ₁) (hm₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ μ) (hL₁ : MemLp ξ₁ 2 μ) (hL₂ : MemLp ξ₂ 2 μ) {s t : ℝ} (hs : 0 ≤ s)
    (hu₂ : ∀ u : E, ∫ ω, ⟪u, ξ₂ ω⟫ ^ 2 ∂μ ≤ s * ‖u‖ ^ 2) (ht : ∫ ω, ‖ξ₁ ω‖ ^ 2 ∂μ ≤ t) :
    ∫ ω, ⟪ξ₁ ω, ξ₂ ω⟫ ^ 2 ∂μ ≤ s * t := by
  have hF : ∀ k l : ι, Measurable (fun x : E => ⟪x, b k⟫ * ⟪x, b l⟫) := fun k l => by fun_prop
  have hG : ∀ k l : ι, Measurable (fun y : E => ⟪b k, y⟫ * ⟪b l, y⟫) := fun k l => by fun_prop
  have hterm : ∀ k l : ι, Integrable
      (fun ω => (⟪ξ₁ ω, b k⟫ * ⟪ξ₁ ω, b l⟫) * (⟪b k, ξ₂ ω⟫ * ⟪b l, ξ₂ ω⟫)) μ := fun k l =>
    integrable_mul_of_indepFun hind (hF k l) (hG k l)
      (integrable_inner_mul_inner_right hL₁ (b k) (b l))
      (integrable_inner_mul_inner_left hL₂ (b k) (b l))
  have hprod : ∀ k l : ι, ∫ ω, (⟪ξ₁ ω, b k⟫ * ⟪ξ₁ ω, b l⟫) * (⟪b k, ξ₂ ω⟫ * ⟪b l, ξ₂ ω⟫) ∂μ =
      (∫ ω, ⟪ξ₁ ω, b k⟫ * ⟪ξ₁ ω, b l⟫ ∂μ) * ∫ ω, ⟪b k, ξ₂ ω⟫ * ⟪b l, ξ₂ ω⟫ ∂μ :=
    fun k l => integral_mul_of_indepFun (F := fun x : E => ⟪x, b k⟫ * ⟪x, b l⟫)
      (G := fun y : E => ⟪b k, y⟫ * ⟪b l, y⟫) hind hm₁ hm₂ (hF k l) (hG k l)
  have hsq : ∀ ω, ⟪ξ₁ ω, ξ₂ ω⟫ ^ 2 = ∑ k, ∑ l,
      (⟪ξ₁ ω, b k⟫ * ⟪ξ₁ ω, b l⟫) * (⟪b k, ξ₂ ω⟫ * ⟪b l, ξ₂ ω⟫) :=
    fun ω => inner_sq_eq_sum_sum b (ξ₁ ω) (ξ₂ ω)
  have hq : ∀ x : E, ∑ k, ∑ l, (⟪x, b k⟫ * ⟪x, b l⟫) *
      ∫ ω, ⟪b k, ξ₂ ω⟫ * ⟪b l, ξ₂ ω⟫ ∂μ ≤ s * ‖x‖ ^ 2 := by
    intro x
    have heq : ∫ ω, ⟪x, ξ₂ ω⟫ ^ 2 ∂μ = ∑ k, ∑ l, (⟪x, b k⟫ * ⟪x, b l⟫) *
        ∫ ω, ⟪b k, ξ₂ ω⟫ * ⟪b l, ξ₂ ω⟫ ∂μ := by
      simp_rw [inner_sq_eq_sum_sum b x]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [integral_const_mul]
        · exact fun l _ => (integrable_inner_mul_inner_left hL₂ (b k) (b l)).const_mul _
      · exact fun k _ => integrable_finsetSum _ fun l _ =>
          (integrable_inner_mul_inner_left hL₂ (b k) (b l)).const_mul _
    rw [← heq]
    exact hu₂ x
  have hC : ∫ ω, ⟪ξ₁ ω, ξ₂ ω⟫ ^ 2 ∂μ = ∑ k, ∑ l, (∫ ω, ⟪ξ₁ ω, b k⟫ * ⟪ξ₁ ω, b l⟫ ∂μ) *
      ∫ ω, ⟪b k, ξ₂ ω⟫ * ⟪b l, ξ₂ ω⟫ ∂μ := by
    simp_rw [hsq]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun l _ => hprod k l
      · exact fun l _ => hterm k l
    · exact fun k _ => integrable_finsetSum _ fun l _ => hterm k l
  have hmain : ∑ k, ∑ l, (∫ ω, ⟪ξ₁ ω, b k⟫ * ⟪ξ₁ ω, b l⟫ ∂μ) *
      ∫ ω, ⟪b k, ξ₂ ω⟫ * ⟪b l, ξ₂ ω⟫ ∂μ =
      ∫ ω, ∑ k, ∑ l, (⟪ξ₁ ω, b k⟫ * ⟪ξ₁ ω, b l⟫) *
        ∫ ω, ⟪b k, ξ₂ ω⟫ * ⟪b l, ξ₂ ω⟫ ∂μ ∂μ := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [integral_mul_const]
      · exact fun l _ => (integrable_inner_mul_inner_right hL₁ (b k) (b l)).mul_const _
    · exact fun k _ => integrable_finsetSum _ fun l _ =>
        (integrable_inner_mul_inner_right hL₁ (b k) (b l)).mul_const _
  have hQi : Integrable (fun ω => ∑ k, ∑ l, (⟪ξ₁ ω, b k⟫ * ⟪ξ₁ ω, b l⟫) *
      ∫ ω, ⟪b k, ξ₂ ω⟫ * ⟪b l, ξ₂ ω⟫ ∂μ) μ :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      (integrable_inner_mul_inner_right hL₁ (b k) (b l)).mul_const _
  have hsqi : Integrable (fun ω => ‖ξ₁ ω‖ ^ 2) μ := hL₁.norm.integrable_sq
  rw [hC, hmain]
  calc ∫ ω, ∑ k, ∑ l, (⟪ξ₁ ω, b k⟫ * ⟪ξ₁ ω, b l⟫) *
          ∫ ω, ⟪b k, ξ₂ ω⟫ * ⟪b l, ξ₂ ω⟫ ∂μ ∂μ
        ≤ ∫ ω, s * ‖ξ₁ ω‖ ^ 2 ∂μ := integral_mono hQi (hsqi.const_mul s) (fun ω => hq (ξ₁ ω))
    _ = s * ∫ ω, ‖ξ₁ ω‖ ^ 2 ∂μ := integral_const_mul s _
    _ ≤ s * t := mul_le_mul_of_nonneg_left ht hs

/-- A centred integrable vector paired on the right with a fixed vector has mean zero. -/
private lemma integral_inner_right_eq_zero {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ξ : Ω → E} (hξ : Integrable ξ μ) (hc : μ[ξ] = 0) (u : E) :
    ∫ ω, ⟪ξ ω, u⟫ ∂μ = 0 := by
  simp_rw [real_inner_comm u]
  exact integral_inner_left_eq_zero hξ hc u

/-- The square of a sum of three square integrable functions, the cross terms having mean zero. -/
private lemma integral_sq_sum_three {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A B C : Ω → ℝ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hC : MemLp C 2 μ) (hAB : ∫ ω, A ω * B ω ∂μ = 0) (hAC : ∫ ω, A ω * C ω ∂μ = 0)
    (hBC : ∫ ω, B ω * C ω ∂μ = 0) :
    Integrable (fun ω => (A ω + B ω + C ω) ^ 2) μ ∧
      ∫ ω, (A ω + B ω + C ω) ^ 2 ∂μ = ∫ ω, A ω ^ 2 ∂μ + ∫ ω, B ω ^ 2 ∂μ + ∫ ω, C ω ^ 2 ∂μ := by
  have hA2 : Integrable (fun ω => A ω ^ 2) μ := hA.integrable_sq
  have hB2 : Integrable (fun ω => B ω ^ 2) μ := hB.integrable_sq
  have hC2 : Integrable (fun ω => C ω ^ 2) μ := hC.integrable_sq
  have hAB' : Integrable (fun ω => A ω * B ω) μ := hA.integrable_mul hB
  have hAC' : Integrable (fun ω => A ω * C ω) μ := hA.integrable_mul hC
  have hBC' : Integrable (fun ω => B ω * C ω) μ := hB.integrable_mul hC
  have hexp : (fun ω => (A ω + B ω + C ω) ^ 2) = fun ω =>
      A ω ^ 2 + B ω ^ 2 + C ω ^ 2 + 2 * (A ω * B ω) + 2 * (A ω * C ω) + 2 * (B ω * C ω) := by
    funext ω
    ring
  have hA2B2 : Integrable (fun ω => A ω ^ 2 + B ω ^ 2) μ := hA2.add hB2
  have hi1 : Integrable (fun ω => A ω ^ 2 + B ω ^ 2 + C ω ^ 2) μ := hA2B2.add hC2
  have hi2 : Integrable (fun ω => A ω ^ 2 + B ω ^ 2 + C ω ^ 2 + 2 * (A ω * B ω)) μ :=
    hi1.add (hAB'.const_mul 2)
  have hi3 : Integrable (fun ω => A ω ^ 2 + B ω ^ 2 + C ω ^ 2 + 2 * (A ω * B ω) +
      2 * (A ω * C ω)) μ := hi2.add (hAC'.const_mul 2)
  have hint : Integrable (fun ω => (A ω + B ω + C ω) ^ 2) μ := by
    rw [hexp]
    exact hi3.add (hBC'.const_mul 2)
  refine ⟨hint, ?_⟩
  rw [hexp, integral_add hi3 (hBC'.const_mul 2), integral_add hi2 (hAC'.const_mul 2),
    integral_add hi1 (hAB'.const_mul 2), integral_add hA2B2 hC2, integral_add hA2 hB2,
    integral_const_mul, integral_const_mul, integral_const_mul, hAB, hAC, hBC]
  ring

/-- The square of the inner product of two square integrable independent vectors is integrable. -/
private lemma integrable_inner_sq {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ξ₁ ξ₂ : Ω → E}
    (hm₁ : Measurable ξ₁) (hm₂ : Measurable ξ₂) (hind : IndepFun ξ₁ ξ₂ μ)
    (hL₁ : MemLp ξ₁ 2 μ) (hL₂ : MemLp ξ₂ 2 μ) :
    Integrable (fun ω => ⟪ξ₁ ω, ξ₂ ω⟫ ^ 2) μ := by
  have hdom : Integrable (fun ω => ‖ξ₁ ω‖ ^ 2 * ‖ξ₂ ω‖ ^ 2) μ :=
    integrable_mul_of_indepFun hind (F := fun x : E => ‖x‖ ^ 2) (G := fun y : E => ‖y‖ ^ 2)
      (by fun_prop) (by fun_prop) hL₁.norm.integrable_sq hL₂.norm.integrable_sq
  refine hdom.mono ((hm₁.inner hm₂).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have h := abs_real_inner_le_norm (ξ₁ ω) (ξ₂ ω)
  have h2 : ⟪ξ₁ ω, ξ₂ ω⟫ ^ 2 ≤ ‖ξ₁ ω‖ ^ 2 * ‖ξ₂ ω‖ ^ 2 := by
    calc ⟪ξ₁ ω, ξ₂ ω⟫ ^ 2 = |⟪ξ₁ ω, ξ₂ ω⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖ξ₁ ω‖ * ‖ξ₂ ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = ‖ξ₁ ω‖ ^ 2 * ‖ξ₂ ω‖ ^ 2 := mul_pow _ _ _
  rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact h2

/-- The variance of the product `⟪g + ξ₁, g + ξ₂⟫`, with the cross terms of mean zero. -/
private lemma integral_sq_inner_add_sub_core {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {ξ₁ ξ₂ : Ω → E} (g : E) {s t : ℝ} (hs : 0 ≤ s)
    (hm₁ : Measurable ξ₁) (hm₂ : Measurable ξ₂) (hind : IndepFun ξ₁ ξ₂ μ)
    (hL₁ : MemLp ξ₁ 2 μ) (hL₂ : MemLp ξ₂ 2 μ) (hc₁ : μ[ξ₁] = 0) (hc₂ : μ[ξ₂] = 0)
    (hu₁ : ∀ u : E, ∫ ω, ⟪u, ξ₁ ω⟫ ^ 2 ∂μ ≤ s * ‖u‖ ^ 2)
    (hu₂ : ∀ u : E, ∫ ω, ⟪u, ξ₂ ω⟫ ^ 2 ∂μ ≤ s * ‖u‖ ^ 2) (ht : ∫ ω, ‖ξ₁ ω‖ ^ 2 ∂μ ≤ t) :
    Integrable (fun ω => (⟪g + ξ₁ ω, g + ξ₂ ω⟫ - ‖g‖ ^ 2) ^ 2) μ ∧
      ∫ ω, (⟪g + ξ₁ ω, g + ξ₂ ω⟫ - ‖g‖ ^ 2) ^ 2 ∂μ ≤ 2 * s * ‖g‖ ^ 2 + s * t := by
  have hpt : ∀ ω, ⟪g + ξ₁ ω, g + ξ₂ ω⟫ - ‖g‖ ^ 2 = ⟪g, ξ₂ ω⟫ + ⟪ξ₁ ω, g⟫ + ⟪ξ₁ ω, ξ₂ ω⟫ := by
    intro ω
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq]
    ring
  have hfun : (fun ω => (⟪g + ξ₁ ω, g + ξ₂ ω⟫ - ‖g‖ ^ 2) ^ 2) =
      fun ω => (⟪g, ξ₂ ω⟫ + ⟪ξ₁ ω, g⟫ + ⟪ξ₁ ω, ξ₂ ω⟫) ^ 2 := by
    funext ω
    rw [hpt ω]
  have hA : MemLp (fun ω => ⟪g, ξ₂ ω⟫) 2 μ := hL₂.const_inner g
  have hB : MemLp (fun ω => ⟪ξ₁ ω, g⟫) 2 μ := hL₁.inner_const g
  have hC : MemLp (fun ω => ⟪ξ₁ ω, ξ₂ ω⟫) 2 μ :=
    (memLp_two_iff_integrable_sq (hm₁.inner hm₂).aestronglyMeasurable).2
      (integrable_inner_sq hm₁ hm₂ hind hL₁ hL₂)
  -- the cross term `⟪g, ξ₂⟫ ⟪ξ₁, g⟫`: independence of the two factors
  have hAB : ∫ ω, ⟪g, ξ₂ ω⟫ * ⟪ξ₁ ω, g⟫ ∂μ = 0 := by
    rw [integral_mul_of_indepFun hind.symm hm₂ hm₁ (by fun_prop : Measurable fun y : E => ⟪g, y⟫)
      (by fun_prop : Measurable fun x : E => ⟪x, g⟫),
      integral_inner_left_eq_zero (hL₂.integrable one_le_two) hc₂ g, zero_mul]
  -- the cross terms with `⟪ξ₁, ξ₂⟫`: expanded in the basis `b`
  have hpAC : ∀ ω, ⟪g, ξ₂ ω⟫ * ⟪ξ₁ ω, ξ₂ ω⟫ = ∑ k, ⟪ξ₁ ω, b k⟫ * (⟪g, ξ₂ ω⟫ * ⟪b k, ξ₂ ω⟫) := by
    intro ω
    rw [← b.sum_inner_mul_inner (ξ₁ ω) (ξ₂ ω), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hpBC : ∀ ω, ⟪ξ₁ ω, g⟫ * ⟪ξ₁ ω, ξ₂ ω⟫ = ∑ k, (⟪ξ₁ ω, g⟫ * ⟪ξ₁ ω, b k⟫) * ⟪b k, ξ₂ ω⟫ := by
    intro ω
    rw [← b.sum_inner_mul_inner (ξ₁ ω) (ξ₂ ω), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hAC : ∫ ω, ⟪g, ξ₂ ω⟫ * ⟪ξ₁ ω, ξ₂ ω⟫ ∂μ = 0 := by
    have hterm : ∀ k, Integrable (fun ω => ⟪ξ₁ ω, b k⟫ * (⟪g, ξ₂ ω⟫ * ⟪b k, ξ₂ ω⟫)) μ :=
      fun k => integrable_mul_of_indepFun hind (F := fun x : E => ⟪x, b k⟫)
        (G := fun y : E => ⟪g, y⟫ * ⟪b k, y⟫) (by fun_prop) (by fun_prop)
        ((hL₁.inner_const (b k)).integrable one_le_two)
        (integrable_inner_mul_inner_left hL₂ g (b k))
    simp_rw [hpAC]
    rw [integral_finsetSum _ fun k _ => hterm k]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_mul_of_indepFun hind hm₁ hm₂ (by fun_prop : Measurable fun x : E => ⟪x, b k⟫)
      (by fun_prop : Measurable fun y : E => ⟪g, y⟫ * ⟪b k, y⟫),
      integral_inner_right_eq_zero (hL₁.integrable one_le_two) hc₁ (b k), zero_mul]
  have hBC : ∫ ω, ⟪ξ₁ ω, g⟫ * ⟪ξ₁ ω, ξ₂ ω⟫ ∂μ = 0 := by
    have hterm : ∀ k, Integrable (fun ω => (⟪ξ₁ ω, g⟫ * ⟪ξ₁ ω, b k⟫) * ⟪b k, ξ₂ ω⟫) μ :=
      fun k => integrable_mul_of_indepFun hind (F := fun x : E => ⟪x, g⟫ * ⟪x, b k⟫)
        (G := fun y : E => ⟪b k, y⟫) (by fun_prop) (by fun_prop)
        (integrable_inner_mul_inner_right hL₁ g (b k))
        ((hL₂.const_inner (b k)).integrable one_le_two)
    simp_rw [hpBC]
    rw [integral_finsetSum _ fun k _ => hterm k]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_mul_of_indepFun hind hm₁ hm₂
      (by fun_prop : Measurable fun x : E => ⟪x, g⟫ * ⟪x, b k⟫)
      (by fun_prop : Measurable fun y : E => ⟪b k, y⟫),
      integral_inner_left_eq_zero (hL₂.integrable one_le_two) hc₂ (b k), mul_zero]
  obtain ⟨hint, heq⟩ := integral_sq_sum_three (fun ω => ⟪g, ξ₂ ω⟫) (fun ω => ⟪ξ₁ ω, g⟫)
    (fun ω => ⟪ξ₁ ω, ξ₂ ω⟫) hA hB hC hAB hAC hBC
  rw [hfun]
  refine ⟨hint, ?_⟩
  rw [heq]
  have hA2 : ∫ ω, ⟪g, ξ₂ ω⟫ ^ 2 ∂μ ≤ s * ‖g‖ ^ 2 := hu₂ g
  have hB2 : ∫ ω, ⟪ξ₁ ω, g⟫ ^ 2 ∂μ ≤ s * ‖g‖ ^ 2 := by
    simp_rw [real_inner_comm g]
    exact hu₁ g
  have hC2 : ∫ ω, ⟪ξ₁ ω, ξ₂ ω⟫ ^ 2 ∂μ ≤ s * t :=
    integral_sq_inner_le b hm₁ hm₂ hind hL₁ hL₂ hs hu₂ ht
  have hst : s * t ≤ s * t := le_rfl
  linarith

/-- The variance of the product `⟪g + ξ₁, g + ξ₂⟫` is at most `2 s ‖g‖² + s t`. -/
theorem integral_sq_inner_add_sub_le : ProductVarianceSpec := by
  intro Ω _ μ _ E _ _ _ _ _ ξ₁ ξ₂ g s t hs hm₁ hm₂ hind hL₁ hL₂ hc₁ hc₂ hu₁ hu₂ ht
  exact integral_sq_inner_add_sub_core (stdOrthonormalBasis ℝ E) g hs hm₁ hm₂ hind hL₁ hL₂ hc₁
    hc₂ hu₁ hu₂ ht

/-- Markov's inequality on the square: a variable with mean square at most `V` leaves the interval
of radius `2 √V` with probability at most `1/4`. -/
private lemma measureReal_abs_gt_le_quarter {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {V : ℝ} (hV : 0 < V)
    (hint : Integrable (fun ω => f ω ^ 2) μ) (hmom : ∫ ω, f ω ^ 2 ∂μ ≤ V) :
    μ.real {ω | 2 * Real.sqrt V < |f ω|} ≤ 1 / 4 := by
  have hε0 : 0 ≤ 2 * Real.sqrt V := by positivity
  have hεsq : (2 * Real.sqrt V) ^ 2 = 4 * V := by
    rw [mul_pow, Real.sq_sqrt hV.le]
    norm_num
  have hnn : 0 ≤ᵐ[μ] fun ω => f ω ^ 2 := ae_of_all _ fun ω => sq_nonneg _
  have hM : 4 * V * μ.real {ω | 4 * V ≤ f ω ^ 2} ≤ ∫ ω, f ω ^ 2 ∂μ :=
    mul_meas_ge_le_integral_of_nonneg hnn hint (4 * V)
  have hsub : {ω | 2 * Real.sqrt V < |f ω|} ⊆ {ω | 4 * V ≤ f ω ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h : (2 * Real.sqrt V) ^ 2 ≤ f ω ^ 2 := by
      rw [← sq_abs (f ω)]
      exact pow_le_pow_left₀ hε0 hω.le 2
    rw [hεsq] at h
    exact h
  have h1 : μ.real {ω | 2 * Real.sqrt V < |f ω|} ≤ μ.real {ω | 4 * V ≤ f ω ^ 2} :=
    measureReal_mono hsub
  have h3 : V * (4 * μ.real {ω | 4 * V ≤ f ω ^ 2}) ≤ V * 1 := by
    calc V * (4 * μ.real {ω | 4 * V ≤ f ω ^ 2}) = 4 * V * μ.real {ω | 4 * V ≤ f ω ^ 2} := by
          ring
      _ ≤ ∫ ω, f ω ^ 2 ∂μ := hM
      _ ≤ V := hmom
      _ = V * 1 := (mul_one V).symm
  have h4 := le_of_mul_le_mul_left h3 hV
  linarith

/-- The product test: the median of `J` independent products `⟪g + ξ₁ⱼ, g + ξ₂ⱼ⟫` is within
`2 √(2 s ‖g‖² + s t)` of `‖g‖²` off an event of probability `exp (-J/8)`. -/
theorem measureReal_med_inner_dev_gt_le_exp : ProductTestSpec := by
  intro Ω _ μ _ E _ _ _ _ _ J ξ₁ ξ₂ g s t hs ht hm₁ hm₂ hiid hind hL₁ hL₂ hc₁ hc₂ hu₁ hu₂ hT
  have hV : 0 < 2 * s * ‖g‖ ^ 2 + s * t := by
    have h1 : 0 ≤ 2 * s * ‖g‖ ^ 2 := by positivity
    have h2 : 0 < s * t := mul_pos hs ht
    linarith
  have hvar : ∀ j, Integrable (fun ω => (⟪g + ξ₁ j ω, g + ξ₂ j ω⟫ - ‖g‖ ^ 2) ^ 2) μ ∧
      ∫ ω, (⟪g + ξ₁ j ω, g + ξ₂ j ω⟫ - ‖g‖ ^ 2) ^ 2 ∂μ ≤ 2 * s * ‖g‖ ^ 2 + s * t :=
    fun j => integral_sq_inner_add_sub_core (stdOrthonormalBasis ℝ E) g hs.le (hm₁ j) (hm₂ j)
      (hind j) (hL₁ j) (hL₂ j) (hc₁ j) (hc₂ j) (hu₁ j) (hu₂ j) (hT j)
  have hprob : ∀ j, μ.real {ω | 2 * Real.sqrt (2 * s * ‖g‖ ^ 2 + s * t) <
      |⟪g + ξ₁ j ω, g + ξ₂ j ω⟫ - ‖g‖ ^ 2|} ≤ 1 / 4 := fun j =>
    measureReal_abs_gt_le_quarter (f := fun ω => ⟪g + ξ₁ j ω, g + ξ₂ j ω⟫ - ‖g‖ ^ 2) hV
      (hvar j).1 (hvar j).2
  have hφ : Measurable (fun p : E × E => ⟪g + p.1, g + p.2⟫) := by fun_prop
  have hXm : ∀ j, Measurable (fun ω => ⟪g + ξ₁ j ω, g + ξ₂ j ω⟫) := fun j =>
    hφ.comp ((hm₁ j).prodMk (hm₂ j))
  have hXind : iIndepFun (fun j ω => ⟪g + ξ₁ j ω, g + ξ₂ j ω⟫) μ :=
    hiid.comp (fun (_ : Fin J) (p : E × E) => ⟪g + p.1, g + p.2⟫) (fun _ => hφ)
  exact measureReal_med_dev_gt_le_exp Ω μ J (fun j ω => ⟪g + ξ₁ j ω, g + ξ₂ j ω⟫) (‖g‖ ^ 2)
    (2 * Real.sqrt (2 * s * ‖g‖ ^ 2 + s * t)) hXm hXind hprob

end BcoDim.Lib
