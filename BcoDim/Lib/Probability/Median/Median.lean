/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Median.Spec
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# The lower median: a median, its order, its measurability

`med x` is the least `m` with at least half of the values at most `m`, for `J ≥ 1`. It is a
median (`IsMedian`), it lies in every interval that holds more than half of the values
(`MedianMemSpec`), and it is measurable as a function of the family (`MedMeasurableSpec`).
The characterisation `BcoDim.Lib.MedianAux.med_le_iff` is stated once here and used by the
measurability proof.
-/

public section

namespace BcoDim.Lib

namespace MedianAux

open Classical in
/-- The set of levels `m` with at least half of the values at most `m`; `med x` is its infimum. -/
private def levelSet {J : ℕ} (x : Fin J → ℝ) : Set ℝ :=
  {m : ℝ | (J : ℝ) / 2 ≤ ((Finset.univ.filter (fun j => x j ≤ m)).card : ℝ)}

/-- Two disjoint sets of indices hold at most `J` indices. -/
private lemma card_add_card_le {J : ℕ} (s t : Finset (Fin J)) (h : Disjoint s t) :
    (s.card : ℝ) + (t.card : ℝ) ≤ (J : ℝ) := by
  have h1 : s.card + t.card ≤ J := by
    rw [← Finset.card_union_of_disjoint h]
    simpa using Finset.card_le_univ (s ∪ t)
  exact_mod_cast h1

open Classical in
/-- For `J ≥ 1`, the level set has a least element. -/
private lemma exists_isLeast_levelSet {J : ℕ} (hJ : 0 < J) (x : Fin J → ℝ) :
    ∃ m : ℝ, IsLeast (levelSet x) m := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ x hne
  have hk₀S : x k₀ ∈ levelSet x := by
    have h : Finset.univ.filter (fun j => x j ≤ x k₀) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hk₀ j (Finset.mem_univ j)
    show (J : ℝ) / 2 ≤ ((Finset.univ.filter (fun j => x j ≤ x k₀)).card : ℝ)
    rw [h, Finset.card_univ, Fintype.card_fin]
    linarith
  have hTne : (Finset.univ.filter (fun i => x i ∈ levelSet x)).Nonempty :=
    ⟨k₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk₀S⟩⟩
  obtain ⟨i₁, hi₁T, hi₁⟩ := Finset.exists_mem_eq_inf' hTne x
  have hi₁S : x i₁ ∈ levelSet x := (Finset.mem_filter.1 hi₁T).2
  refine ⟨x i₁, hi₁S, fun m hm => ?_⟩
  have hm' : (J : ℝ) / 2 ≤ ((Finset.univ.filter (fun j => x j ≤ m)).card : ℝ) := hm
  have hFpos : 0 < (Finset.univ.filter (fun j => x j ≤ m)).card := by
    have : (0 : ℝ) < ((Finset.univ.filter (fun j => x j ≤ m)).card : ℝ) :=
      lt_of_lt_of_le (half_pos hJR) hm'
    exact_mod_cast this
  obtain ⟨k, hkF, hkmax⟩ := Finset.exists_max_image _ x (Finset.card_pos.1 hFpos)
  have hkm : x k ≤ m := (Finset.mem_filter.1 hkF).2
  have heq : Finset.univ.filter (fun j => x j ≤ x k) = Finset.univ.filter (fun j => x j ≤ m) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact le_trans h hkm
    · intro h
      exact hkmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
  have hkS : x k ∈ levelSet x := by
    show (J : ℝ) / 2 ≤ ((Finset.univ.filter (fun j => x j ≤ x k)).card : ℝ)
    rw [heq]
    exact hm'
  have hkT : k ∈ Finset.univ.filter (fun i => x i ∈ levelSet x) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hkS⟩
  have h1 : x i₁ ≤ x k := by
    rw [← hi₁]
    exact Finset.inf'_le (f := x) hkT
  exact le_trans h1 hkm

open Classical in
/-- At a least level `m` of the level set, `m` is a median. -/
private lemma isMedian_of_isLeast {J : ℕ} (hJ : 0 < J) (x : Fin J → ℝ) {m : ℝ}
    (hm : IsLeast (levelSet x) m) : IsMedian x m := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  unfold IsMedian
  refine ⟨hm.1, ?_⟩
  -- fewer than half of the values lie strictly below `m`
  have hlt : ((Finset.univ.filter (fun j => x j < m)).card : ℝ) < (J : ℝ) / 2 := by
    by_contra hcon
    push Not at hcon
    have hLpos : 0 < (Finset.univ.filter (fun j => x j < m)).card := by
      have : (0 : ℝ) < ((Finset.univ.filter (fun j => x j < m)).card : ℝ) :=
        lt_of_lt_of_le (half_pos hJR) hcon
      exact_mod_cast this
    obtain ⟨k, hkL, hkmax⟩ := Finset.exists_max_image _ x (Finset.card_pos.1 hLpos)
    have hkm : x k < m := (Finset.mem_filter.1 hkL).2
    have heq : Finset.univ.filter (fun j => x j ≤ x k) = Finset.univ.filter (fun j => x j < m) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact lt_of_le_of_lt h hkm
      · intro h
        exact hkmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
    have hkS : x k ∈ levelSet x := by
      show (J : ℝ) / 2 ≤ ((Finset.univ.filter (fun j => x j ≤ x k)).card : ℝ)
      rw [heq]
      exact hcon
    have h2 : m ≤ x k := hm.2 hkS
    linarith
  have hsplit : (Finset.univ.filter (fun j => x j < m)).card +
      (Finset.univ.filter (fun j => m ≤ x j)).card = J := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin J)))
      (fun j => x j < m)
    simpa [not_lt] using h
  have hsplitR : ((Finset.univ.filter (fun j => x j < m)).card : ℝ) +
      ((Finset.univ.filter (fun j => m ≤ x j)).card : ℝ) = (J : ℝ) := by
    exact_mod_cast hsplit
  linarith

open Classical in
/-- The lower median is the least level. -/
private lemma med_eq_of_isLeast {J : ℕ} {x : Fin J → ℝ} {m : ℝ} (hm : IsLeast (levelSet x) m) :
    med x = m :=
  hm.csInf_eq

open Classical in
/-- For `J ≥ 1`, the lower median is at most `c` exactly when at least half of the values are at
most `c`. -/
theorem med_le_iff {J : ℕ} (hJ : 0 < J) (x : Fin J → ℝ) (c : ℝ) :
    med x ≤ c ↔ (J : ℝ) / 2 ≤ ((Finset.univ.filter (fun j => x j ≤ c)).card : ℝ) := by
  obtain ⟨m, hm⟩ := exists_isLeast_levelSet hJ x
  rw [med_eq_of_isLeast hm]
  constructor
  · intro h
    have hm1 : (J : ℝ) / 2 ≤ ((Finset.univ.filter (fun j => x j ≤ m)).card : ℝ) := hm.1
    have hsub : Finset.univ.filter (fun j => x j ≤ m) ⊆ Finset.univ.filter (fun j => x j ≤ c) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact le_trans hj h
    exact le_trans hm1 (by exact_mod_cast Finset.card_le_card hsub)
  · intro h
    exact hm.2 h

open Classical in
/-- For `J ≥ 1`, the lower median is measurable: its sublevel sets are measurable. -/
private lemma measurable_med_pos {J : ℕ} (hJ : 0 < J) :
    Measurable (med : (Fin J → ℝ) → ℝ) := by
  refine measurable_of_Iic fun c => ?_
  have hset : (med : (Fin J → ℝ) → ℝ) ⁻¹' Set.Iic c =
      {x : Fin J → ℝ | (J : ℝ) / 2 ≤ ∑ j, (if x j ≤ c then (1 : ℝ) else 0)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    rw [med_le_iff hJ x c, Finset.sum_boole]
  rw [hset]
  refine measurableSet_le measurable_const ?_
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite (measurableSet_le (measurable_pi_apply j) measurable_const)
      measurable_const measurable_const

end MedianAux

/-- `med` is a median. -/
theorem isMedian_med : MedIsMedianSpec := by
  intro J x
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    unfold IsMedian
    simp
  · obtain ⟨m, hm⟩ := MedianAux.exists_isLeast_levelSet hJ x
    rw [MedianAux.med_eq_of_isLeast hm]
    exact MedianAux.isMedian_of_isLeast hJ x hm

open Classical in
/-- A median lies in every interval that holds more than half of the values. -/
theorem le_and_le_of_isMedian : MedianMemSpec := by
  intro J x m a b hm hab
  unfold IsMedian at hm
  obtain ⟨hlo, hhi⟩ := hm
  constructor
  · by_contra hlt
    push Not at hlt
    have hdisj : Disjoint (Finset.univ.filter (fun j => x j ≤ m))
        (Finset.univ.filter (fun j => a ≤ x j ∧ x j ≤ b)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      linarith [hj2.1]
    have := MedianAux.card_add_card_le _ _ hdisj
    linarith
  · by_contra hgt
    push Not at hgt
    have hdisj : Disjoint (Finset.univ.filter (fun j => m ≤ x j))
        (Finset.univ.filter (fun j => a ≤ x j ∧ x j ≤ b)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      linarith [hj2.2]
    have := MedianAux.card_add_card_le _ _ hdisj
    linarith

/-- `med` is measurable, for every number of values. -/
theorem measurable_med : MedMeasurableSpec := by
  intro J
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    have h0 : ∀ x : Fin 0 → ℝ, med x = 0 := by
      intro x
      have hu : MedianAux.levelSet x = Set.univ := by
        ext m
        simp [MedianAux.levelSet]
      show sInf (MedianAux.levelSet x) = 0
      rw [hu, Real.sInf_univ]
    have hfun : (med : (Fin 0 → ℝ) → ℝ) = fun _ => 0 := funext h0
    rw [hfun]
    exact measurable_const
  · exact MedianAux.measurable_med_pos hJ

end BcoDim.Lib
