/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Read.Spec
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.Basic

/-!
# The tails of two independent subgaussian noises

`noiseTail_spec : NoiseTailSpec`: under `ν ⊗ ν'`, `z₁ - z₂` is `2`-subgaussian and `(z₁ + z₂)/2` is
`1/2`-subgaussian (independent coordinates), so their two-sided Chernoff tails are at most `2 e^{-t}` at the levels
`2 t^{1/2}` and `t^{1/2}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

open BcoDim.Lib.Bandit

namespace BcoDim.Persp.ReadAux

theorem noiseTail_fst {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : HasSubgaussianMGF id 1 μ₁) : HasSubgaussianMGF (fun z : ℝ × ℝ => z.1) 1 (μ₁.prod μ₂) := by
  have hmap : (μ₁.prod μ₂).map Prod.fst = μ₁ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h : HasSubgaussianMGF id 1 ((μ₁.prod μ₂).map Prod.fst) := by
    rw [hmap]
    exact h₁
  exact HasSubgaussianMGF.of_map (X := id) (Y := Prod.fst) measurable_fst.aemeasurable h

theorem noiseTail_snd {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₂ : HasSubgaussianMGF id 1 μ₂) : HasSubgaussianMGF (fun z : ℝ × ℝ => z.2) 1 (μ₁.prod μ₂) := by
  have hmap : (μ₁.prod μ₂).map Prod.snd = μ₂ := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have h : HasSubgaussianMGF id 1 ((μ₁.prod μ₂).map Prod.snd) := by
    rw [hmap]
    exact h₂
  exact HasSubgaussianMGF.of_map (X := id) (Y := Prod.snd) measurable_snd.aemeasurable h

theorem noiseTail_sub {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : HasSubgaussianMGF id 1 μ₁) (h₂ : HasSubgaussianMGF id 1 μ₂) :
    HasSubgaussianMGF (fun z : ℝ × ℝ => z.1 + -z.2) 2 (μ₁.prod μ₂) := by
  have hX := noiseTail_fst (μ₂ := μ₂) h₁
  have hY := (noiseTail_snd (μ₁ := μ₁) h₂).neg
  have hind : IndepFun (fun z : ℝ × ℝ => z.1) (fun z : ℝ × ℝ => -z.2) (μ₁.prod μ₂) :=
    indepFun_prod (X := id) (Y := fun x : ℝ => -x) measurable_id (by fun_prop)
  have h := HasSubgaussianMGF.add_of_indepFun hX hY hind
  rw [show (2 : ℝ≥0) = 1 + 1 by norm_num]
  exact h

theorem noiseTail_add {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : HasSubgaussianMGF id 1 μ₁) (h₂ : HasSubgaussianMGF id 1 μ₂) :
    HasSubgaussianMGF (fun z : ℝ × ℝ => z.1 + z.2) 2 (μ₁.prod μ₂) := by
  have hX := noiseTail_fst (μ₂ := μ₂) h₁
  have hY := noiseTail_snd (μ₁ := μ₁) h₂
  have hind : IndepFun (fun z : ℝ × ℝ => z.1) (fun z : ℝ × ℝ => z.2) (μ₁.prod μ₂) :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have h := HasSubgaussianMGF.add_of_indepFun hX hY hind
  rw [show (2 : ℝ≥0) = 1 + 1 by norm_num]
  exact h

theorem noiseTail_abs_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ |X ω|} ≤ 2 * Real.exp (-r ^ 2 / (2 * c)) := by
  have h1 := h.measure_ge_le hr
  have h2 := h.neg.measure_ge_le hr
  have hsub : {ω | r ≤ |X ω|} ⊆ {ω | r ≤ X ω} ∪ {ω | r ≤ (-X) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply] at hω ⊢
    rcases abs_choice (X ω) with he | he <;> rw [he] at hω
    · exact Or.inl hω
    · exact Or.inr hω
  calc _ ≤ μ.real ({ω | r ≤ X ω} ∪ {ω | r ≤ (-X) ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | r ≤ X ω} + μ.real {ω | r ≤ (-X) ω} := measureReal_union_le _ _
    _ ≤ _ := by linarith

theorem noiseTail_spec : NoiseTailSpec := by
  intro ν ν' t hν hν' ht
  have hν₀ : HasSubgaussianMGF id 1 (ν : Measure ℝ) := hν
  have hν₁ : HasSubgaussianMGF id 1 (ν' : Measure ℝ) := hν'
  have hD := noiseTail_sub hν₀ hν₁
  have hS := noiseTail_add hν₀ hν₁
  have key1 := noiseTail_abs_tail hD (r := 2 * √t) (by positivity)
  have key2 := noiseTail_abs_tail hS (r := 2 * √t) (by positivity)
  have e : -(2 * √t) ^ 2 / (2 * ((2 : ℝ≥0) : ℝ)) = -t := by
    rw [mul_pow, Real.sq_sqrt ht]
    norm_num
    ring
  rw [e] at key1 key2
  constructor
  · have hset : {z : ℝ × ℝ | 2 * √t ≤ |z.1 - z.2|} = {z : ℝ × ℝ | 2 * √t ≤ |z.1 + -z.2|} := by
      simp only [sub_eq_add_neg]
    rw [hset]
    exact key1
  · have hset : {z : ℝ × ℝ | √t ≤ |(z.1 + z.2) / 2|} = {z : ℝ × ℝ | 2 * √t ≤ |z.1 + z.2|} := by
      ext z
      simp only [Set.mem_ofPred_eq, abs_div, abs_two]
      constructor <;> intro h <;> linarith
    rw [hset]
    exact key2

end BcoDim.Persp.ReadAux
