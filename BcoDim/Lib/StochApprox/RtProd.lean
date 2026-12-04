/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecRtProd
public import Mathlib.Tactic.Lemma

/-!
# The level as the first coordinate of a product space: proofs

The law `rtMeasure L` of the level is the weighted sum of the Dirac masses `rtLaw L l δ_l`, so the product with a
probability `μ` is the weighted sum of the images of `μ` under `ω ↦ (l, ω)`. From this decomposition the tail
`Pr (Λ ≥ l) = 2^{-l}` (a geometric sum, by splitting at `l`), the integral of a function of `(Λ, ω)` as the
`rtLaw`-weighted sum of the slice integrals, and the image of the product by a measurable map follow.

Junk values: the weights of the levels above `L` are zero, and the sums run over `0, ..., L` only.
-/

public section

open MeasureTheory

namespace BcoDim.Lib

private lemma rtLaw_nonneg_rtProd (L k : ℕ) : 0 ≤ rtLaw L k := by
  unfold rtLaw
  split_ifs <;> positivity

private lemma rtLaw_pos_rtProd (L k : ℕ) (hk : k ≤ L) : 0 < rtLaw L k := by
  unfold rtLaw
  split_ifs with h1 h2
  · positivity
  · positivity
  · omega

private lemma geom_half_rtProd (l d : ℕ) :
    ∑ j ∈ Finset.range d, (2 : ℝ)⁻¹ ^ (l + j + 1) = (2 : ℝ)⁻¹ ^ l - (2 : ℝ)⁻¹ ^ (l + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma tail_sum_shift_rtProd (l d : ℕ) :
    ∑ k ∈ Finset.range (l + d + 1), (if l ≤ k then rtLaw (l + d) k else 0) = (2 : ℝ)⁻¹ ^ l := by
  have hfilt : ∑ k ∈ Finset.range (l + d + 1), (if l ≤ k then rtLaw (l + d) k else 0)
      = ∑ k ∈ Finset.Ico l (l + d + 1), rtLaw (l + d) k := by
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have h1 : ∀ j ∈ Finset.range d, rtLaw (l + d) (l + j) = (2 : ℝ)⁻¹ ^ (l + j + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    unfold rtLaw
    split_ifs with h1 h2 <;> first | rfl | omega
  have h2 : rtLaw (l + d) (l + d) = (2 : ℝ)⁻¹ ^ (l + d) := by
    unfold rtLaw
    split_ifs with h1 h2 <;> first | rfl | omega
  rw [hfilt, Finset.sum_Ico_eq_sum_range, show l + d + 1 - l = d + 1 by omega,
    Finset.sum_range_succ, Finset.sum_congr rfl h1, geom_half_rtProd, h2]
  ring

private lemma tail_sum_rtProd (L l : ℕ) (hl : l ≤ L) :
    ∑ k ∈ Finset.range (L + 1), (if l ≤ k then rtLaw L k else 0) = (2 : ℝ)⁻¹ ^ l := by
  obtain ⟨d, rfl⟩ : ∃ d, L = l + d := ⟨L - l, by omega⟩
  exact tail_sum_shift_rtProd l d

/-- The tail of the level: `∑_{l ≤ k ≤ L} rtLaw L k = 2^{-l}` for `l ≤ L`. -/
theorem sum_rtLaw_tail : RtTailSpec := by
  intro L l hl
  exact tail_sum_rtProd L l hl

private lemma rtMeasure_prod_decomp (L : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (rtMeasure L).prod μ =
      ∑ k ∈ Finset.range (L + 1), ENNReal.ofReal (rtLaw L k) • μ.map (fun ω => (k, ω)) := by
  have key : ∀ s : Finset ℕ, (∑ l ∈ s, ENNReal.ofReal (rtLaw L l) • Measure.dirac l).prod μ
      = ∑ l ∈ s, ENNReal.ofReal (rtLaw L l) • μ.map (fun ω => (l, ω)) := by
    intro s
    induction s using Finset.cons_induction_on with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Measure.add_prod, ih, Measure.prod_smul_left,
        Measure.dirac_prod]
  unfold rtMeasure
  exact key _

private lemma aesm_piece_rtProd (L k : ℕ) (hk : k ≤ L) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type} [NormedAddCommGroup E] (F : ℕ × Ω → E)
    (hF : AEStronglyMeasurable F
      (∑ j ∈ Finset.range (L + 1), ENNReal.ofReal (rtLaw L j) • μ.map (fun ω => (j, ω)))) :
    AEStronglyMeasurable F (μ.map (fun ω => (k, ω))) := by
  have hle : ENNReal.ofReal (rtLaw L k) • μ.map (fun ω => (k, ω)) ≤
      ∑ j ∈ Finset.range (L + 1), ENNReal.ofReal (rtLaw L j) • μ.map (fun ω => (j, ω)) :=
    Finset.single_le_sum (f := fun j => ENNReal.ofReal (rtLaw L j) • μ.map (fun ω => (j, ω)))
      (fun j _ => Measure.zero_le _) (Finset.mem_range.2 (by omega))
  have hpos : ENNReal.ofReal (rtLaw L k) ≠ 0 := (ENNReal.ofReal_pos.2 (rtLaw_pos_rtProd L k hk)).ne'
  exact (hF.mono_measure hle).mono_ac (Measure.absolutelyContinuous_smul hpos)

private lemma rtProd_integral (L : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (F : ℕ × Ω → E)
    (hF : AEStronglyMeasurable F ((rtMeasure L).prod μ))
    (hslice : ∀ k, k ≤ L → Integrable (fun ω => F (k, ω)) μ) :
    Integrable F ((rtMeasure L).prod μ) ∧
      ∫ p, F p ∂((rtMeasure L).prod μ) = ∑ k ∈ Finset.range (L + 1), rtLaw L k • ∫ ω, F (k, ω) ∂μ := by
  rw [rtMeasure_prod_decomp] at hF ⊢
  have hint : ∀ k ∈ Finset.range (L + 1),
      Integrable F (ENNReal.ofReal (rtLaw L k) • μ.map (fun ω => (k, ω))) := by
    intro k hk
    rw [Finset.mem_range] at hk
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact (integrable_map_measure (aesm_piece_rtProd L k (by omega) Ω μ F hF)
      (measurable_prodMk_left (x := k)).aemeasurable).2 (hslice k (by omega))
  refine ⟨integrable_finsetSum_measure.2 hint, ?_⟩
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [integral_smul_measure, ENNReal.toReal_ofReal (rtLaw_nonneg_rtProd L k),
    integral_map (measurable_prodMk_left (x := k)).aemeasurable (aesm_piece_rtProd L k (by omega) Ω μ F hF)]

private lemma rtProd_map (L : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : Type) [MeasurableSpace β]
    (F : ℕ × Ω → β) (hF : Measurable F) :
    ((rtMeasure L).prod μ).map F =
      ∑ k ∈ Finset.range (L + 1), ENNReal.ofReal (rtLaw L k) • μ.map (fun ω => F (k, ω)) := by
  rw [rtMeasure_prod_decomp, Measure.map_finset_sum hF.aemeasurable]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.map_smul _ hF.aemeasurable, Measure.map_map hF (measurable_prodMk_left (x := k))]
  rfl

private lemma tail_nonneg_rtProd (L l k : ℕ) : 0 ≤ (if l ≤ k then rtLaw L k else 0) := by
  split_ifs
  · exact rtLaw_nonneg_rtProd L k
  · exact le_rfl

private lemma rtProd_tail_apply (L l : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    ((rtMeasure L).prod μ) {p | l ≤ p.1} =
      ∑ k ∈ Finset.range (L + 1), ENNReal.ofReal (if l ≤ k then rtLaw L k else 0) := by
  have hs : MeasurableSet {p : ℕ × Ω | l ≤ p.1} := measurableSet_le measurable_const measurable_fst
  rw [rtMeasure_prod_decomp, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_apply, Measure.map_apply (measurable_prodMk_left (x := k)) hs, smul_eq_mul]
  by_cases h : l ≤ k <;> simp [h]

private lemma rtProd_tail (L l : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hl : l ≤ L) : ((rtMeasure L).prod μ).real {p | l ≤ p.1} = (2 : ℝ)⁻¹ ^ l := by
  rw [measureReal_def, rtProd_tail_apply, ENNReal.toReal_sum (fun k _ => ENNReal.ofReal_ne_top),
    ← tail_sum_rtProd L l hl]
  exact Finset.sum_congr rfl fun k _ => ENNReal.toReal_ofReal (tail_nonneg_rtProd L l k)

/-- The level as the first coordinate of the product `rtMeasure L ⊗ μ`: its tail, the integrals, the images. -/
theorem rtMeasure_prod : RtProdSpec := by
  intro L Ω _ μ _
  refine ⟨fun l hl => rtProd_tail L l Ω μ hl, fun E _ _ _ F hF hslice => rtProd_integral L Ω μ E F hF hslice,
    fun β _ F hF => rtProd_map L Ω μ β F hF⟩

end BcoDim.Lib
