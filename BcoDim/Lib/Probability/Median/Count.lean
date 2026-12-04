/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Median.Spec
public import Mathlib.Probability.Moments.SubGaussian
public import Aesop.Main
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.Style

/-!
# The count of failures of the median trick

If `J` independent events each have probability at most `1/4`, then at least half of them occur
with probability at most `exp (-J/8)`. The centred indicators are sub-Gaussian with parameter `1/4`
(Hoeffding's lemma), so Hoeffding's inequality for their sum, at deviation `J/4`, gives the bound.
-/

public section

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib

namespace CountAux

open Classical in
/-- The count of the events containing `ω` is the sum of their indicators. -/
private lemma card_filter_eq_sum_indicator {Ω : Type} {J : ℕ} (E : Fin J → Set Ω) (ω : Ω) :
    ((Finset.univ.filter (fun j => ω ∈ E j)).card : ℝ) =
      ∑ j, (E j).indicator (fun _ => (1 : ℝ)) ω := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : ω ∈ E j <;> simp [h]

/-- The mean of the indicator of a measurable event is its probability. -/
private lemma integral_indicator_one_eq_measureReal {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Set Ω} (hE : MeasurableSet E) :
    μ[E.indicator (fun _ => (1 : ℝ))] = μ.real E := by
  rw [integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one]

/-- Hoeffding's lemma for the indicator of a measurable event, centred at its probability:
sub-Gaussian with parameter `1/4`. -/
private lemma hasSubgaussianMGF_centred_indicator {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) :
    HasSubgaussianMGF (fun ω => E.indicator (fun _ => (1 : ℝ)) ω - μ.real E) (1 / 4) μ := by
  have hm : AEMeasurable (E.indicator (fun _ => (1 : ℝ))) μ :=
    (measurable_const.indicator hE).aemeasurable
  have hb : ∀ᵐ ω ∂μ, E.indicator (fun _ => (1 : ℝ)) ω ∈ Set.Icc (0 : ℝ) 1 :=
    ae_of_all _ fun ω => by
      by_cases hω : ω ∈ E <;> simp [hω]
  have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) hm hb
  rw [integral_indicator_one_eq_measureReal μ hE] at h
  convert h using 2
  norm_num

end CountAux

open CountAux

open Classical in
/-- At least half of `J` independent events of probability at most `1/4` occur with probability
at most `exp (-J/8)`. -/
theorem measureReal_half_le_card_le_exp : MedianCountSpec := by
  intro Ω _ μ _ J E hE hind hp
  have hI : iIndepFun (fun j => (E j).indicator (fun _ => (1 : ℝ))) μ :=
    hind.iIndepFun_indicator
  have hZ : iIndepFun
      (fun j ω => (E j).indicator (fun _ => (1 : ℝ)) ω - μ.real (E j)) μ :=
    hI.comp (fun (j : Fin J) (x : ℝ) => x - μ.real (E j))
      (fun j => measurable_id.sub_const _)
  have hsub : ∀ j ∈ (Finset.univ : Finset (Fin J)),
      HasSubgaussianMGF
        (fun ω => (E j).indicator (fun _ => (1 : ℝ)) ω - μ.real (E j)) (1 / 4 : NNReal) μ :=
    fun j _ => hasSubgaussianMGF_centred_indicator μ (hE j)
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (c := fun _ => (1 / 4 : NNReal)) hZ
    hsub (ε := (J : ℝ) / 4) (by positivity)
  have hsum_p : ∑ j, μ.real (E j) ≤ (J : ℝ) / 4 := by
    calc ∑ j, μ.real (E j) ≤ ∑ _j : Fin J, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun j _ => hp j
      _ = (J : ℝ) / 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hsub_event : {ω | (J : ℝ) / 2 ≤ ((Finset.univ.filter (fun j => ω ∈ E j)).card : ℝ)} ⊆
      {ω | (J : ℝ) / 4 ≤ ∑ i, ((E i).indicator (fun _ => (1 : ℝ)) ω - μ.real (E i))} := by
    intro ω hω
    have hω' : (J : ℝ) / 2 ≤ ∑ j, (E j).indicator (fun _ => (1 : ℝ)) ω := by
      rw [← card_filter_eq_sum_indicator]
      exact hω
    show (J : ℝ) / 4 ≤ ∑ i, ((E i).indicator (fun _ => (1 : ℝ)) ω - μ.real (E i))
    rw [Finset.sum_sub_distrib]
    linarith
  refine (measureReal_mono hsub_event).trans (hH.trans_eq ?_)
  congr 1
  have hsc : (((∑ _i : Fin J, (1 / 4 : NNReal)) : NNReal) : ℝ) = (J : ℝ) / 4 := by
    rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hsc]
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  · have hJ' : (J : ℝ) ≠ 0 := by positivity
    field_simp
    ring

end BcoDim.Lib
