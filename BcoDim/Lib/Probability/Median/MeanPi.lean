/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Median.SpecMeanPi
import BcoDim.Lib.Probability.Pi.Blocks
import BcoDim.Lib.Probability.Median.MedianOfMeans
import BcoDim.Lib.Probability.Median.MedianTrick
import BcoDim.Lib.Probability.Median.CoordMedian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Medians of means on a finite product: proofs

The groups `j` of a finite product `Measure.pi μ` read disjoint blocks of coordinates, so their means are
independent. Each mean is within `2 (v/N)^{1/2}` of its mean with probability at least `3/4` (Chebyshev), and the
median trick gives `MedianOfMeansPiSpec`. For `CoordMedianPiSpec`, each coordinate `⟪v i, f⟫` is a real function of
the same kind, with variance at most `c`; the coordinate medians and the orthogonality of the directions give the
vector of the statement.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- A coordinate of `Measure.pi μ` is in `L²` when `h` is in `L²` under its law `μ p`. -/
private lemma meanPi_memLp_coord {ι Ξ : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ξ]
    (μ : ι → Measure Ξ) [∀ p, IsProbabilityMeasure (μ p)] (p : ι) (h : Ξ → ℝ) (hL : MemLp h 2 (μ p)) :
    MemLp (fun ω : ι → Ξ => h (ω p)) 2 (Measure.pi μ) :=
  hL.comp_measurePreserving (measurePreserving_eval μ p)

/-- The integral of a coordinate of `Measure.pi μ` is the integral under the law `μ p` of the coordinate. -/
private lemma meanPi_integral_coord {ι Ξ : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ξ]
    (μ : ι → Measure Ξ) [∀ p, IsProbabilityMeasure (μ p)] (p : ι) (h : Ξ → ℝ) (hh : Measurable h) :
    ∫ ω, h (ω p) ∂(Measure.pi μ) = ∫ x, h x ∂(μ p) := by
  rw [← (measurePreserving_eval μ p).map_eq]
  exact (integral_map (measurable_pi_apply p).aemeasurable hh.aestronglyMeasurable).symm

/-- The variance of a coordinate of `Measure.pi μ` is the variance under the law `μ p`. -/
private lemma meanPi_variance_coord {ι Ξ : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ξ]
    (μ : ι → Measure Ξ) [∀ p, IsProbabilityMeasure (μ p)] (p : ι) (h : Ξ → ℝ) (hh : Measurable h) :
    variance (fun ω : ι → Ξ => h (ω p)) (Measure.pi μ) = variance h (μ p) :=
  (measurePreserving_eval μ p).variance_fun_comp hh.aemeasurable

/-- The group means of a real function of the coordinates of `Measure.pi μ`, one group `j` per mean, are
independent: group `j` reads the block of coordinates `(j, k)`. -/
private lemma meanPi_iIndepFun_groups (J N : ℕ) {Ξ : Type} [MeasurableSpace Ξ]
    (μ : Fin J × Fin N → Measure Ξ) [∀ p, IsProbabilityMeasure (μ p)] (h : Ξ → ℝ) (hh : Measurable h) :
    iIndepFun (fun (j : Fin J) (ω : Fin J × Fin N → Ξ) => (∑ k, h (ω (j, k))) / N) (Measure.pi μ) := by
  refine BcoDim.Lib.iIndepFun_of_blocks (Fin J × Fin N) Ξ μ (Fin J) Prod.fst ℝ _ ?_ ?_
  · intro j
    exact (Finset.measurable_sum _ fun k _ => hh.comp (measurable_pi_apply (j, k))).div_const _
  · intro j ω ω' hω
    congr 1
    exact Finset.sum_congr rfl fun k _ => congrArg h (hω (j, k) rfl)

/-- The summands of one group `j` are independent: the summand `k` reads the coordinate `(j, k)`, of block `k`. -/
private lemma meanPi_iIndepFun_coords (J N : ℕ) {Ξ : Type} [MeasurableSpace Ξ]
    (μ : Fin J × Fin N → Measure Ξ) [∀ p, IsProbabilityMeasure (μ p)] (h : Ξ → ℝ) (hh : Measurable h)
    (j : Fin J) :
    iIndepFun (fun (k : Fin N) (ω : Fin J × Fin N → Ξ) => h (ω (j, k))) (Measure.pi μ) := by
  refine BcoDim.Lib.iIndepFun_of_blocks (Fin J × Fin N) Ξ μ (Fin N) Prod.snd ℝ _ ?_ ?_
  · intro k
    exact hh.comp (measurable_pi_apply (j, k))
  · intro k ω ω' hω
    exact congrArg h (hω (j, k) rfl)

/-- Chebyshev for one group: the mean of the `N` coordinates of group `j` is within `2 (v/N)^{1/2}` of `a` off an
event of probability at most `1/4`. -/
private lemma meanPi_group_dev_le (J N : ℕ) {Ξ : Type} [MeasurableSpace Ξ]
    (μ : Fin J × Fin N → Measure Ξ) [∀ p, IsProbabilityMeasure (μ p)] (h : Ξ → ℝ) (hh : Measurable h)
    (a v : ℝ) (hN : 0 < N) (hv : 0 < v) (hL : ∀ p, MemLp h 2 (μ p))
    (hmean : ∀ p, ∫ x, h x ∂(μ p) = a) (hvar : ∀ p, variance h (μ p) ≤ v) (j : Fin J) :
    (Measure.pi μ).real {ω | 2 * Real.sqrt (v / N) < |(∑ k, h (ω (j, k))) / N - a|} ≤ 1 / 4 :=
  BcoDim.Lib.measureReal_mean_dev_gt_le_quarter (Fin J × Fin N → Ξ) (Measure.pi μ) N
    (fun k ω => h (ω (j, k))) a v hN hv (meanPi_iIndepFun_coords J N μ h hh j)
    (fun k => meanPi_memLp_coord μ (j, k) h (hL _))
    (fun k => (meanPi_integral_coord μ (j, k) h hh).trans (hmean _))
    (fun k => (meanPi_variance_coord μ (j, k) h hh).trans_le (hvar _))

/-- The median of the `J` group means of a real function on a finite product: off `exp (-J/8)` within
`2 (v/N)^{1/2}` of `a`. -/
private lemma meanPi_med_dev_le (J N : ℕ) {Ξ : Type} [MeasurableSpace Ξ]
    (μ : Fin J × Fin N → Measure Ξ) [∀ p, IsProbabilityMeasure (μ p)] (h : Ξ → ℝ) (hh : Measurable h)
    (a v : ℝ) (hN : 0 < N) (hv : 0 < v) (hL : ∀ p, MemLp h 2 (μ p))
    (hmean : ∀ p, ∫ x, h x ∂(μ p) = a) (hvar : ∀ p, variance h (μ p) ≤ v) :
    (Measure.pi μ).real {ω | 2 * Real.sqrt (v / N) < |med (fun j => (∑ k, h (ω (j, k))) / N) - a|} ≤
      Real.exp (-(J : ℝ) / 8) :=
  BcoDim.Lib.measureReal_med_dev_gt_le_exp (Fin J × Fin N → Ξ) (Measure.pi μ) J
    (fun j ω => (∑ k, h (ω (j, k))) / N) a (2 * Real.sqrt (v / N))
    (fun j => (Finset.measurable_sum _ fun k _ => hh.comp (measurable_pi_apply (j, k))).div_const _)
    (meanPi_iIndepFun_groups J N μ h hh)
    (fun j => meanPi_group_dev_le J N μ h hh a v hN hv hL hmean hvar j)

/-- The median of means of a real function on a finite product: off `exp (-J/8)` within `2 (v/N)^{1/2}` of the
common mean `a`. -/
theorem measureReal_med_mean_pi_dev_gt_le_exp : MedianOfMeansPiSpec := by
  intro Ξ _ J N μ _ f a v hN hv hf hL hmean hvar
  exact meanPi_med_dev_le J N μ f hf a v hN hv hL hmean hvar

/-- For pairwise orthogonal vectors of norm at most one, `‖∑ dᵢ vᵢ‖ ≤ (∑ dᵢ²)^{1/2}`. -/
private lemma meanPi_norm_sum_smul_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℕ}
    (v : Fin r → E) (d : Fin r → ℝ) (hort : Pairwise fun i k => ⟪v i, v k⟫ = 0)
    (hnorm : ∀ i, ‖v i‖ ≤ 1) :
    ‖∑ i, d i • v i‖ ≤ Real.sqrt (∑ i, d i ^ 2) := by
  have hsq : ‖∑ i, d i • v i‖ ^ 2 = ∑ i, ∑ k, d i * (d k * ⟪v i, v k⟫) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
  have hdiag : ∀ i, ∑ k, d i * (d k * ⟪v i, v k⟫) = d i ^ 2 * ‖v i‖ ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq]
      ring
    · intro k _ hki
      simp [show ⟪v i, v k⟫ = 0 from hort (Ne.symm hki)]
    · intro h
      exact absurd (Finset.mem_univ i) h
  calc ‖∑ i, d i • v i‖ = Real.sqrt (‖∑ i, d i • v i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (∑ i, d i ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      calc ‖∑ i, d i • v i‖ ^ 2 = ∑ i, d i ^ 2 * ‖v i‖ ^ 2 := by
            rw [hsq]
            exact Finset.sum_congr rfl fun i _ => hdiag i
        _ ≤ ∑ i, d i ^ 2 :=
            Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (sq_nonneg _)
              (pow_le_one₀ (norm_nonneg _) (hnorm i))

/-- The event of `CoordMedianPiSpec` lies in the event of `CoordMedianSpec`: a combination `∑ mᵢ vᵢ - ∑ aᵢ vᵢ`
of norm above `2 (r c/N)^{1/2}` has coefficients of Euclidean norm above `2 (c/N)^{1/2} r^{1/2}`. -/
private lemma meanPi_event_sub {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℕ}
    (v : Fin r → E) (g : E) (c : ℝ) (N : ℕ) (hort : Pairwise fun i k => ⟪v i, v k⟫ = 0)
    (hnorm : ∀ i, ‖v i‖ ≤ 1) (m : Fin r → ℝ)
    (h : 2 * Real.sqrt (r * c / N) < ‖∑ i, m i • v i - ∑ i, ⟪v i, g⟫ • v i‖) :
    2 * Real.sqrt (c / N) * Real.sqrt r < Real.sqrt (∑ i, (m i - ⟪v i, g⟫) ^ 2) := by
  have hS : ∑ i, m i • v i - ∑ i, ⟪v i, g⟫ • v i = ∑ i, (m i - ⟪v i, g⟫) • v i := by
    simp only [sub_smul, Finset.sum_sub_distrib]
  have hrad : 2 * Real.sqrt (r * c / N) = 2 * Real.sqrt (c / N) * Real.sqrt r := by
    rw [mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg r)]
    ring
  rw [hS, hrad] at h
  exact h.trans_le (meanPi_norm_sum_smul_le v _ hort hnorm)

/-- Medians of group means along pairwise orthogonal directions of norm at most one: the vector of the medians is
within `2 (r c/N)^{1/2}` of `∑ ⟪v i, g⟫ v i` off an event of probability `r exp (-J/8)`. -/
theorem measureReal_coord_med_pi_dev_gt_le : CoordMedianPiSpec := by
  intro Ξ _ E _ _ _ _ _ J N r μ _ f g c v hN hc hf hL hmean hvar hort hnorm
  have hmeas : ∀ i : Fin r, Measurable (fun x => ⟪v i, f x⟫) := fun i => hf.const_inner
  have hLi : ∀ (i : Fin r) (p : Fin J × Fin N), MemLp (fun x => ⟪v i, f x⟫) 2 (μ p) :=
    fun i p => (hL p).const_inner (v i)
  have hint : ∀ (i : Fin r) (p : Fin J × Fin N), ∫ x, ⟪v i, f x⟫ ∂(μ p) = ⟪v i, g⟫ := by
    intro i p
    rw [integral_inner ((hL p).integrable (by norm_num)) (v i), hmean p]
  have hvarI : ∀ (i : Fin r) (p : Fin J × Fin N), variance (fun x => ⟪v i, f x⟫) (μ p) ≤ c := by
    intro i p
    have hsub : ∀ x, (⟪v i, f x⟫ - ⟪v i, g⟫) ^ 2 = ⟪v i, f x - g⟫ ^ 2 := fun x => by
      rw [inner_sub_right]
    have h3 : ‖v i‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hnorm i)
    rw [variance_eq_integral (hmeas i).aemeasurable, hint i p]
    simp only [hsub]
    exact (hvar p (v i)).trans (mul_le_of_le_one_right hc.le h3)
  have hgrp : ∀ (i : Fin r) (j : Fin J), (Measure.pi μ).real
      {ω | 2 * Real.sqrt (c / N) < |(∑ k, ⟪v i, f (ω (j, k))⟫) / N - ⟪v i, g⟫|} ≤ 1 / 4 :=
    fun i j => meanPi_group_dev_le J N μ (fun x => ⟪v i, f x⟫) (hmeas i) ⟪v i, g⟫ c hN hc (hLi i)
      (hint i) (hvarI i) j
  have hcore := BcoDim.Lib.measureReal_sqrt_sum_med_dev_gt_le (Fin J × Fin N → Ξ) (Measure.pi μ) r J
    (fun i j ω => (∑ k, ⟪v i, f (ω (j, k))⟫) / N) (fun i => ⟪v i, g⟫) (2 * Real.sqrt (c / N))
    (by positivity)
    (fun i j => (Finset.measurable_sum _ fun k _ => (hmeas i).comp (measurable_pi_apply (j, k))).div_const _)
    (fun i => meanPi_iIndepFun_groups J N μ (fun x => ⟪v i, f x⟫) (hmeas i))
    (fun i j => hgrp i j)
  refine le_trans (measureReal_mono ?_) hcore
  intro ω hω
  exact meanPi_event_sub v g c N hort hnorm _ hω

end BcoDim.Lib
