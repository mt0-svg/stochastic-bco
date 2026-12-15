/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Read.Good
public import BcoDim.Persp.Read.Param
public import BcoDim.Persp.Read.ChiTail
public import BcoDim.Persp.Read.DirTail
public import BcoDim.Persp.Read.NoiseTail

/-!
# The screen fails with probability at most `δ_tr`

`screen_spec : ScreenSpec` (Lemma "One read" (c), Lemma F.6 of the paper). The screen is cut out by closed
conditions on continuous functions of the step's input, so it is measurable. Off the screen one of five tails occurs
(`screen_good`): `|W|² ≥ d + 2(dt)^{1/2} + 2t` (probability at most `e^{-t}`, `chiTail_spec`), `|⟪W, u⟫| ≥ (2t)^{1/2}`
along the unit vector of `s` or of `w` (at most `2 e^{-t}` each, `dirTail_spec`), `|ζ₊ - ζ₋| ≥ 2 t^{1/2}` or
`|ζ₊ + ζ₋|/2 ≥ t^{1/2}` (at most `2 e^{-t}` each, `noiseTail_spec`); the union is at most `9 e^{-t} = 9 δ_tr/17`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp.ReadAux

theorem screen_real_fst {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [SFinite μ] [IsProbabilityMeasure ν] (s : Set α) : (μ.prod ν).real {p | p.1 ∈ s} = μ.real s := by
  have e : {p : α × β | p.1 ∈ s} = s ×ˢ Set.univ := by ext p; simp
  rw [e, measureReal_prod_prod, probReal_univ, mul_one]

theorem screen_real_snd {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [SFinite ν] (t : Set β) : (μ.prod ν).real {p | p.2 ∈ t} = ν.real t := by
  have e : {p : α × β | p.2 ∈ t} = Set.univ ×ˢ t := by ext p; simp
  rw [e, measureReal_prod_prod, probReal_univ, one_mul]

theorem screen_unit_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
  rcases eq_or_ne v 0 with h | h
  · simp [h]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- Lemma "One read" (c) from the three tails. -/
theorem screen_of_tails (hchi : ChiTailSpec) (hdir : DirTailSpec) (hnoise : NoiseTailSpec) : ScreenSpec := by
  intro E F _ _ _ _ _ _ _ P φ b fs i w ν ν' hP hd hH hw hν hν'
  have ht := param_t_nonneg P hP
  have hφL : ∀ x x', |φ x - φ x'| ≤ (5 / 2 * ‖i.2.1‖) * ‖x - x'‖ := fun x x' =>
    (hH.lip x x').trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (i.2.1.le_opNorm _) (by norm_num))
  have hφc : Continuous φ := Stage.continuous_of_lip hφL
  set y : E := P.R • w with hy
  set fref := i.2.2.1 with hfref
  set s := i.2.2.2.2 with hs
  have hobsc : Continuous fun ξ : E × ℝ × ℝ => obsP φ y ξ := by unfold obsP; fun_prop
  have hobsc' : Continuous fun ξ : E × ℝ × ℝ => obsM φ y ξ := by unfold obsM; fun_prop
  refine ⟨?_, ?_⟩
  · unfold psScreenObs
    simp only [Set.ofPred_and]
    refine (measurableSet_le (by fun_prop) measurable_const).inter
      ((measurableSet_le (by fun_prop) measurable_const).inter
      ((measurableSet_le (by fun_prop) measurable_const).inter
      ((measurableSet_le (continuous_abs.comp (hobsc.sub hobsc')).measurable measurable_const).inter
      (measurableSet_le (continuous_abs.comp (((hobsc.add hobsc').div_const 2).sub continuous_const)).measurable
        measurable_const))))
  · set thr : ℝ := (P.d : ℝ) + 2 * √((P.d : ℝ) * P.t) + 2 * P.t with hthr
    set S1 : Set E := {W : E | thr ≤ ‖W‖ ^ 2} with hS1
    set S2 : Set E := {W : E | √(2 * P.t) ≤ |⟪W, ‖s‖⁻¹ • s⟫|} with hS2
    set S3 : Set E := {W : E | √(2 * P.t) ≤ |⟪W, ‖w‖⁻¹ • w⟫|} with hS3
    set S4 : Set (ℝ × ℝ) := {z : ℝ × ℝ | 2 * √P.t ≤ |z.1 - z.2|} with hS4
    set S5 : Set (ℝ × ℝ) := {z : ℝ × ℝ | √P.t ≤ |(z.1 + z.2) / 2|} with hS5
    have hsub : {ξ : E × ℝ × ℝ | ¬ psScreenObs P fref s w ξ.1 (obsP φ y ξ) (obsM φ y ξ)} ⊆
        {ξ : E × ℝ × ℝ | ξ.1 ∈ S1} ∪ {ξ | ξ.1 ∈ S2} ∪ {ξ | ξ.1 ∈ S3} ∪ {ξ | ξ.2 ∈ S4} ∪ {ξ | ξ.2 ∈ S5} := by
      intro ξ hξ
      by_contra hn
      simp only [Set.mem_union, not_or] at hn
      obtain ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩ := hn
      have n1' : ¬ thr ≤ ‖ξ.1‖ ^ 2 := n1
      have n2' : ¬ √(2 * P.t) ≤ |⟪ξ.1, ‖s‖⁻¹ • s⟫| := n2
      have n3' : ¬ √(2 * P.t) ≤ |⟪ξ.1, ‖w‖⁻¹ • w⟫| := n3
      have n4' : ¬ 2 * √P.t ≤ |ξ.2.1 - ξ.2.2| := n4
      have n5' : ¬ √P.t ≤ |(ξ.2.1 + ξ.2.2) / 2| := n5
      exact hξ (screen_good P φ b fs i w hP hH hw ht ξ.1 ξ.2.1 ξ.2.2 (not_le.1 n1') (not_le.1 n2')
        (not_le.1 n3') (not_le.1 n4') (not_le.1 n5'))
    have hpos : 0 < Module.finrank ℝ E := by have := hP.d_ge; omega
    have h1 : (stdGaussian E).real S1 ≤ Real.exp (-P.t) := by
      have h := hchi E P.t ht hpos
      rw [hd] at h
      exact h
    have h2 : (stdGaussian E).real S2 ≤ 2 * Real.exp (-P.t) := hdir E _ P.t (screen_unit_le s) ht
    have h3 : (stdGaussian E).real S3 ≤ 2 * Real.exp (-P.t) := hdir E _ P.t (screen_unit_le w) ht
    have h4 : ((ν : Measure ℝ).prod (ν' : Measure ℝ)).real S4 ≤ 2 * Real.exp (-P.t) :=
      (hnoise ν ν' P.t hν hν' ht).1
    have h5 : ((ν : Measure ℝ).prod (ν' : Measure ℝ)).real S5 ≤ 2 * Real.exp (-P.t) :=
      (hnoise ν ν' P.t hν hν' ht).2
    have hexp := param_exp_neg_t P hP
    have hδ := param_δtr_pos P hP
    unfold psStepLaw
    set γ := stdGaussian E
    set ρ := (ν : Measure ℝ).prod (ν' : Measure ℝ)
    calc (γ.prod ρ).real {ξ : E × ℝ × ℝ | ¬ psScreenObs P fref s w ξ.1 (obsP φ y ξ) (obsM φ y ξ)}
        ≤ (γ.prod ρ).real ({ξ : E × ℝ × ℝ | ξ.1 ∈ S1} ∪ {ξ | ξ.1 ∈ S2} ∪ {ξ | ξ.1 ∈ S3} ∪ {ξ | ξ.2 ∈ S4} ∪
            {ξ | ξ.2 ∈ S5}) := measureReal_mono hsub
      _ ≤ (γ.prod ρ).real {ξ : E × ℝ × ℝ | ξ.1 ∈ S1} + (γ.prod ρ).real {ξ : E × ℝ × ℝ | ξ.1 ∈ S2} +
            (γ.prod ρ).real {ξ : E × ℝ × ℝ | ξ.1 ∈ S3} + (γ.prod ρ).real {ξ : E × ℝ × ℝ | ξ.2 ∈ S4} +
            (γ.prod ρ).real {ξ : E × ℝ × ℝ | ξ.2 ∈ S5} := by
          refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measureReal_union_le _ _
      _ = γ.real S1 + γ.real S2 + γ.real S3 + ρ.real S4 + ρ.real S5 := by
          rw [screen_real_fst, screen_real_fst, screen_real_fst, screen_real_snd, screen_real_snd]
      _ ≤ 9 * Real.exp (-P.t) := by linarith
      _ ≤ P.δtr := by rw [hexp]; linarith

/-- Lemma "One read" (c). -/
theorem screen_spec : ScreenSpec := screen_of_tails chiTail_spec dirTail_spec noiseTail_spec

end BcoDim.Persp.ReadAux
