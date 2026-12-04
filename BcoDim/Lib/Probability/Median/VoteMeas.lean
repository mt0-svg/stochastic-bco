/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Median.SpecVoteMeas
public import Mathlib.Tactic.Lemma

/-!
# The vote's rule is measurable

`voteRule R ξ` is `ξ i` for the least index `i` of the filter set `S ξ` (the indices `i` with more than
`m / 2` points `ξ j` within `R` of `ξ i`), and `0` when `S ξ` is empty. That `i` is the unique index with
`i ∈ S ξ` and no smaller index in `S ξ`, so the rule is a finite sum of `ξ i` times the indicators of the
events "`i ∈ S ξ` and no `j < i` lies in `S ξ`". Each event is measurable, because the conditions
`‖ξ j - ξ i‖ ≤ R` are, on a second countable normed group with its Borel σ-algebra.
-/

public section

open MeasureTheory

namespace BcoDim.Lib

/-- The least element of a finite set of indices picks the one term of the sum over the indices `i` with
`i ∈ S` and no smaller index in `S`. -/
private lemma ite_min_eq_sum_indicator {E : Type*} [AddCommMonoid E] {m : ℕ}
    (S : (Fin m → E) → Finset (Fin m)) (ξ : Fin m → E) :
    (if h : (S ξ).Nonempty then ξ ((S ξ).min' h) else 0) =
      ∑ i : Fin m, {ν : Fin m → E | i ∈ S ν ∧ ∀ j, j < i → j ∉ S ν}.indicator (fun ν => ν i) ξ := by
  by_cases h : (S ξ).Nonempty
  · rw [dite_eq_left h, Finset.sum_eq_single ((S ξ).min' h)]
    · have hmem : ξ ∈ {ν : Fin m → E | (S ξ).min' h ∈ S ν ∧ ∀ j, j < (S ξ).min' h → j ∉ S ν} :=
        ⟨Finset.min'_mem _ h, fun j hj hjS => absurd (Finset.min'_le _ j hjS) (not_le.2 hj)⟩
      rw [Set.indicator_of_mem hmem]
    · intro i _ hne
      rw [Set.indicator_of_notMem]
      rintro ⟨hiS, hmin⟩
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact absurd (Finset.min'_le _ i hiS) (not_le.2 hlt)
      · exact hmin _ hlt (Finset.min'_mem _ h)
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · rw [dite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [Set.indicator_of_notMem]
    rintro ⟨hiS, _⟩
    exact h ⟨i, hiS⟩

/-- A finite sum of indicators of measurable sets, the sets given by the membership of the indices in a
family of finite sets, is measurable. -/
private lemma measurable_sum_indicator_pick {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {m : ℕ} (S : (Fin m → E) → Finset (Fin m))
    (hS : ∀ i : Fin m, MeasurableSet {ν : Fin m → E | i ∈ S ν}) :
    Measurable (fun ξ : Fin m → E =>
      ∑ i : Fin m, {ν : Fin m → E | i ∈ S ν ∧ ∀ j, j < i → j ∉ S ν}.indicator (fun ν => ν i) ξ) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.indicator (measurable_pi_apply i) ?_
  have hrest : MeasurableSet {ν : Fin m → E | ∀ j, j < i → j ∉ S ν} := by
    have hdecomp : {ν : Fin m → E | ∀ j, j < i → j ∉ S ν} =
        ⋂ j : Fin m, {ν : Fin m → E | j < i → j ∉ S ν} := by
      ext ν
      simp
    rw [hdecomp]
    refine MeasurableSet.iInter fun j => ?_
    by_cases hji : j < i
    · have hset : {ν : Fin m → E | j < i → j ∉ S ν} = {ν : Fin m → E | j ∈ S ν}ᶜ := by
        ext ν
        simp [hji]
      rw [hset]
      exact (hS j).compl
    · have hset : {ν : Fin m → E | j < i → j ∉ S ν} = Set.univ := by
        ext ν
        simp [hji]
      rw [hset]
      exact MeasurableSet.univ
  exact (hS i).inter hrest

/-- The number of points within `R` of `ξ i` is a measurable function of the family. -/
private lemma measurable_card_within {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {m : ℕ} (R : ℝ) (i : Fin m) :
    Measurable (fun ν : Fin m → E => ((Finset.univ.filter (fun j => ‖ν j - ν i‖ ≤ R)).card : ℝ)) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.measurable_sum _ fun j _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (((measurable_pi_apply j).sub (measurable_pi_apply i)).norm) measurable_const

/-- The membership of `i` in the filter set is a measurable event of the family. -/
private lemma measurableSet_mem_filter {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {m : ℕ} (R : ℝ) (i : Fin m) :
    MeasurableSet {ν : Fin m → E | i ∈ Finset.univ.filter (fun k =>
      (m : ℝ) / 2 < ((Finset.univ.filter (fun j => ‖ν j - ν k‖ ≤ R)).card : ℝ))} := by
  have hset : {ν : Fin m → E | i ∈ Finset.univ.filter (fun k =>
      (m : ℝ) / 2 < ((Finset.univ.filter (fun j => ‖ν j - ν k‖ ≤ R)).card : ℝ))} =
      {ν : Fin m → E | (m : ℝ) / 2 < ((Finset.univ.filter (fun j => ‖ν j - ν i‖ ≤ R)).card : ℝ)} := by
    ext ν
    simp
  rw [hset]
  exact measurableSet_lt measurable_const (measurable_card_within R i)

/-- The vote's rule is a measurable function of the family. -/
theorem measurable_voteRule : MeasurableVoteRuleSpec := by
  intro E _ _ _ _ m R
  have h := measurable_sum_indicator_pick (E := E)
    (fun ν => Finset.univ.filter (fun i => (m : ℝ) / 2 <
      ((Finset.univ.filter (fun j => ‖ν j - ν i‖ ≤ R)).card : ℝ)))
    (fun i => measurableSet_mem_filter R i)
  have hfun : voteRule (E := E) (m := m) R = fun ξ : Fin m → E =>
      ∑ i : Fin m, {ν : Fin m → E | i ∈ Finset.univ.filter (fun k => (m : ℝ) / 2 <
        ((Finset.univ.filter (fun j => ‖ν j - ν k‖ ≤ R)).card : ℝ)) ∧
          ∀ j, j < i → j ∉ Finset.univ.filter (fun k => (m : ℝ) / 2 <
            ((Finset.univ.filter (fun j' => ‖ν j' - ν k‖ ≤ R)).card : ℝ))}.indicator
          (fun ν => ν i) ξ := by
    funext ξ
    exact ite_min_eq_sum_indicator (fun ν => Finset.univ.filter (fun i => (m : ℝ) / 2 <
      ((Finset.univ.filter (fun j => ‖ν j - ν i‖ ≤ R)).card : ℝ))) ξ
  rw [hfun]
  exact h

end BcoDim.Lib
