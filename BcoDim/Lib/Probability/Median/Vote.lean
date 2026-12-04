/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Median.Spec
public import Mathlib.Tactic.Lemma

/-!
# The vote, deterministic part

If more than half of `m` points lie within `r` of `Y`, some point has more than half of the
points within `2r` of it, and every point with that property lies within `3r` of `Y`.
-/

public section

namespace BcoDim.Lib

namespace VoteAux

/-- Two disjoint sets of indices hold at most `m` indices. -/
private lemma card_add_card_le {m : ℕ} (s t : Finset (Fin m)) (h : Disjoint s t) :
    (s.card : ℝ) + (t.card : ℝ) ≤ (m : ℝ) := by
  have h1 : s.card + t.card ≤ m := by
    rw [← Finset.card_union_of_disjoint h]
    simpa using Finset.card_le_univ (s ∪ t)
  exact_mod_cast h1

end VoteAux

open Classical in
/-- The vote, deterministic part. -/
theorem exists_majority_ball_and_norm_sub_le : VoteSpec := by
  intro E _inst m ξ Y r hr hA
  have hmR : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
  have hApos : 0 < (Finset.univ.filter (fun j => ‖ξ j - Y‖ ≤ r)).card := by
    have : (0 : ℝ) < ((Finset.univ.filter (fun j => ‖ξ j - Y‖ ≤ r)).card : ℝ) :=
      lt_of_le_of_lt hmR hA
    exact_mod_cast this
  obtain ⟨i, hiA⟩ := Finset.card_pos.1 hApos
  have hiA' : ‖ξ i - Y‖ ≤ r := (Finset.mem_filter.1 hiA).2
  -- every point of the majority ball is within `2r` of `ξ i`
  have hsub : Finset.univ.filter (fun j => ‖ξ j - Y‖ ≤ r) ⊆
      Finset.univ.filter (fun j => ‖ξ j - ξ i‖ ≤ 2 * r) := by
    intro j hj
    have hj' : ‖ξ j - Y‖ ≤ r := (Finset.mem_filter.1 hj).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ j, ?_⟩
    have htri := norm_sub_le_norm_sub_add_norm_sub (ξ j) Y (ξ i)
    rw [norm_sub_rev Y (ξ i)] at htri
    linarith
  have hBcard : (m : ℝ) / 2 < ((Finset.univ.filter (fun j => ‖ξ j - ξ i‖ ≤ 2 * r)).card : ℝ) :=
    lt_of_lt_of_le hA (by exact_mod_cast Finset.card_le_card hsub)
  refine ⟨⟨i, hBcard⟩, ?_⟩
  intro i' hi'
  -- the majority ball and the `2r`-ball of `ξ i'` meet
  have hnd : ¬ Disjoint (Finset.univ.filter (fun j => ‖ξ j - Y‖ ≤ r))
      (Finset.univ.filter (fun j => ‖ξ j - ξ i'‖ ≤ 2 * r)) := by
    intro hd
    have := VoteAux.card_add_card_le _ _ hd
    linarith
  obtain ⟨j, hjA, hjB⟩ := Finset.not_disjoint_iff.1 hnd
  have hjA' : ‖ξ j - Y‖ ≤ r := (Finset.mem_filter.1 hjA).2
  have hjB' : ‖ξ j - ξ i'‖ ≤ 2 * r := (Finset.mem_filter.1 hjB).2
  have htri := norm_sub_le_norm_sub_add_norm_sub (ξ i') (ξ j) Y
  rw [norm_sub_rev (ξ i') (ξ j)] at htri
  linarith
