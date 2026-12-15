/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Median.Spec
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic

/-!
# Chebyshev for a mean and the median tail

The mean of `N` independent variables of mean `a` and variance at most `v` is within
`2 (v/N)^{1/2}` of `a` with probability at least `3/4` (Chebyshev's inequality). The median of
`J` independent estimates, each within `ε` of `a` with probability at least `3/4`, is within `ε`
of `a` off an event of probability `exp (-J/8)`: if the median is far from `a`, then at least half
of the estimates are far from `a` (the median lies in every interval holding more than half of the
values), and that count is bounded by `MedianCountSpec`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib

namespace MedianOfMeansAux

/-- The mean of `N` variables of mean `a` is `a`. -/
private lemma integral_mean_eq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {X : Fin N → Ω → ℝ} {a : ℝ} (hL2 : ∀ i, MemLp (X i) 2 μ)
    (hN : 0 < N) (hmean : ∀ i, μ[X i] = a) :
    μ[fun ω => (∑ i, X i ω) / N] = a := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [integral_div, integral_finsetSum _ fun i _ => (hL2 i).integrable (by norm_num)]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The variance of the mean of `N` independent variables of variance at most `v` is at most
`v/N`. -/
private lemma variance_mean_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {X : Fin N → Ω → ℝ} {v : ℝ} (hind : iIndepFun X μ)
    (hL2 : ∀ i, MemLp (X i) 2 μ) (hvar : ∀ i, variance (X i) μ ≤ v) :
    variance (fun ω => (∑ i, X i ω) / N) μ ≤ v / N := by
  have hfun : (fun ω => (∑ i, X i ω) / N) = fun ω => (1 / (N : ℝ)) * (∑ i, X i) ω := by
    funext ω
    rw [Finset.sum_apply]
    ring
  have hsum : variance (∑ i, X i) μ = ∑ i, variance (X i) μ :=
    IndepFun.variance_sum (fun i _ => hL2 i) (fun i _ j _ hij => hind.indepFun hij)
  have hbound : ∑ i, variance (X i) μ ≤ N * v := by
    calc ∑ i, variance (X i) μ ≤ ∑ _i : Fin N, v := Finset.sum_le_sum fun i _ => hvar i
      _ = N * v := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hfun, variance_const_mul, hsum]
  have hsq : ((1 : ℝ) / N) ^ 2 * (N * v) = v / N := by
    by_cases hN : (N : ℝ) = 0
    · rw [hN]; simp
    · field_simp
  calc ((1 : ℝ) / N) ^ 2 * ∑ i, variance (X i) μ
      ≤ ((1 : ℝ) / N) ^ 2 * (N * v) := mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ = v / N := hsq

/-- The preimages of a measurable set under independent variables are independent events. -/
private lemma iIndepSet_preimage {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J : ℕ}
    {X : Fin J → Ω → ℝ} (hind : iIndepFun X μ) {B : Set ℝ} (hB : MeasurableSet B) :
    iIndepSet (fun j => X j ⁻¹' B) μ := by
  rw [iIndepSet_iff_iIndep]
  have h := (iIndepFun_iff_iIndep (fun _ : Fin J => (inferInstance : MeasurableSpace ℝ)) X μ).1 hind
  refine iIndep_of_iIndep_of_le h fun j => MeasurableSpace.generateFrom_le ?_
  intro t ht
  rw [Set.mem_singleton_iff] at ht
  rw [ht]
  exact MeasurableSpace.measurableSet_comap.2 ⟨B, hB, rfl⟩

end MedianOfMeansAux

open MedianOfMeansAux

/-- Chebyshev for a mean: the mean of `N` independent variables of mean `a` and variance at most
`v` is within `2 (v/N)^{1/2}` of `a` with probability at least `3/4`. -/
theorem measureReal_mean_dev_gt_le_quarter : MeanChebyshevSpec := by
  intro Ω _ μ _ N X a v hN hv hind hL2 hmean hvar
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hmeanS := integral_mean_eq hL2 hN hmean
  have hvarS := variance_mean_le hind hL2 hvar
  have hSL2 : MemLp (fun ω => (∑ i, X i ω) / N) 2 μ := by
    have hfun : (fun ω => (∑ i, X i ω) / N) = fun ω => (1 / (N : ℝ)) * ∑ i, X i ω := by
      funext ω
      ring
    rw [hfun]
    exact (memLp_finsetSum Finset.univ fun i _ => hL2 i).const_mul _
  have hc : 0 < 2 * Real.sqrt (v / N) :=
    mul_pos two_pos (Real.sqrt_pos.mpr (div_pos hv hNpos))
  have hch := meas_ge_le_variance_div_sq hSL2 hc
  have hsq : (2 * Real.sqrt (v / N)) ^ 2 = 4 * (v / N) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hv.le hNpos.le)]
    norm_num
  have hq : variance (fun ω => (∑ i, X i ω) / N) μ / (2 * Real.sqrt (v / N)) ^ 2 ≤ 1 / 4 := by
    rw [hsq, div_le_iff₀ (mul_pos (by norm_num) (div_pos hv hNpos))]
    linarith
  rw [hmeanS] at hch
  have hbound : μ {ω | 2 * Real.sqrt (v / N) ≤ |(∑ i, X i ω) / N - a|} ≤ ENNReal.ofReal (1 / 4) :=
    hch.trans (ENNReal.ofReal_le_ofReal hq)
  have hsub : {ω | 2 * Real.sqrt (v / N) < |(∑ i, X i ω) / N - a|} ⊆
      {ω | 2 * Real.sqrt (v / N) ≤ |(∑ i, X i ω) / N - a|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact le_of_lt hω
  calc μ.real {ω | 2 * Real.sqrt (v / N) < |(∑ i, X i ω) / N - a|}
      ≤ μ.real {ω | 2 * Real.sqrt (v / N) ≤ |(∑ i, X i ω) / N - a|} := measureReal_mono hsub
    _ ≤ 1 / 4 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hbound

open Classical in
/-- The median trick: the median of `J` independent variables, each within `ε` of `a` with
probability at least `3/4`, is within `ε` of `a` off an event of probability `exp (-J/8)`,
given the median property, the interval property of the median and the count bound. -/
theorem medianTailSpec_of (h1 : MedIsMedianSpec) (h3 : MedianMemSpec) (h4 : MedianCountSpec) :
    MedianTailSpec := by
  intro Ω _ μ _ J X a ε hX hind hp
  have hB : MeasurableSet {y : ℝ | ε < |y - a|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const a))
  have hE : ∀ j, MeasurableSet (X j ⁻¹' {y : ℝ | ε < |y - a|}) := fun j => hX j hB
  have hEind : iIndepSet (fun j => X j ⁻¹' {y : ℝ | ε < |y - a|}) μ :=
    iIndepSet_preimage hind hB
  have hcount := h4 Ω μ J (fun j => X j ⁻¹' {y : ℝ | ε < |y - a|}) hE hEind hp
  have hsub : {ω | ε < |med (fun j => X j ω) - a|} ⊆
      {ω | (J : ℝ) / 2 ≤
        ((Finset.univ.filter (fun j => ω ∈ X j ⁻¹' {y : ℝ | ε < |y - a|})).card : ℝ)} := by
    intro ω hω
    have hω' : ε < |med (fun j => X j ω) - a| := hω
    by_contra hcon
    simp only [Set.mem_ofPred_eq, not_le] at hcon
    have hsplit : (Finset.univ.filter (fun j => ω ∈ X j ⁻¹' {y : ℝ | ε < |y - a|})).card +
        (Finset.univ.filter (fun j => ¬ (ω ∈ X j ⁻¹' {y : ℝ | ε < |y - a|}))).card = J := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hsplitR : ((Finset.univ.filter (fun j => ω ∈ X j ⁻¹' {y : ℝ | ε < |y - a|})).card : ℝ) +
        ((Finset.univ.filter (fun j => ¬ (ω ∈ X j ⁻¹' {y : ℝ | ε < |y - a|}))).card : ℝ) =
          (J : ℝ) := by
      exact_mod_cast hsplit
    have hsub2 : Finset.univ.filter (fun j => ¬ (ω ∈ X j ⁻¹' {y : ℝ | ε < |y - a|})) ⊆
        Finset.univ.filter (fun j => a - ε ≤ X j ω ∧ X j ω ≤ a + ε) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      obtain ⟨-, hj⟩ := hj
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_lt] at hj
      obtain ⟨hlo, hhi⟩ := abs_le.mp hj
      exact ⟨Finset.mem_univ _, by linarith, by linarith⟩
    have hcardR : ((Finset.univ.filter (fun j => ¬ (ω ∈ X j ⁻¹' {y : ℝ | ε < |y - a|}))).card : ℝ) ≤
        ((Finset.univ.filter (fun j => a - ε ≤ X j ω ∧ X j ω ≤ a + ε)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub2
    have hgood : (J : ℝ) / 2 <
        ((Finset.univ.filter (fun j => a - ε ≤ X j ω ∧ X j ω ≤ a + ε)).card : ℝ) := by
      linarith
    obtain ⟨hl, hu⟩ :=
      h3 J (fun j => X j ω) (med (fun j => X j ω)) (a - ε) (a + ε)
        (h1 J (fun j => X j ω)) hgood
    have hm : |med (fun j => X j ω) - a| ≤ ε :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  exact (measureReal_mono hsub).trans hcount

end BcoDim.Lib
