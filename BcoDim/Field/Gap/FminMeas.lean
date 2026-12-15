/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Statement
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Set.Countable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Measurability of the minimum of a family of functions over the ball

For a family `g θ` of functions on `ℝ^D`, indexed by a measurable space `Θ`, which is measurable in `θ` at every
point of the ball and continuous on the ball for every `θ`, the minimum `fmin D (g θ)` over the ball is a measurable
function of `θ`.

The ball is compact and nonempty (`isCompact_ball`, `zero_mem_ball`). It has a countable subset `S` of the ball,
dense in it (`exists_countable_dense_ball`). For a function continuous on the ball, the infimum over the ball equals
the infimum over `S` (`fmin_eq_iInf`), a countable infimum of measurable functions.
-/

namespace BcoDim.Field

open MeasureTheory Metric Set

/-- A point of the ball has every coordinate in `[-1, 1]`. -/
lemma coord_bounds_of_mem_ball {D : ℕ} {x : Fin D → ℝ} (hx : x ∈ ball D) (i : Fin D) :
    -1 ≤ x i ∧ x i ≤ 1 := by
  have hx' : x ⬝ᵥ x ≤ 1 := hx
  have h1 : x i * x i ≤ x ⬝ᵥ x := by
    unfold dotProduct
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i)
  have h2 : x i * x i ≤ 1 := h1.trans hx'
  constructor <;> nlinarith

/-- The zero vector lies in the ball. -/
lemma zero_mem_ball (D : ℕ) : (0 : Fin D → ℝ) ∈ ball D := by
  show (0 : Fin D → ℝ) ⬝ᵥ 0 ≤ 1
  simp

/-- The Euclidean unit ball is compact: closed, and bounded in the sup norm by `1`. -/
lemma isCompact_ball (D : ℕ) : IsCompact (ball D) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hcont : Continuous fun x : Fin D → ℝ => x ⬝ᵥ x := by
      unfold dotProduct
      fun_prop
    exact isClosed_le hcont continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin D → ℝ)) (r := 1)).subset ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    exact coord_bounds_of_mem_ball hx i

/-- The ball has a countable subset of the ball which is dense in it. -/
lemma exists_countable_dense_ball (D : ℕ) : ∃ S : Set (Fin D → ℝ), S ⊆ ball D ∧ S.Countable ∧
    ∀ x ∈ ball D, ∀ δ > 0, ∃ s ∈ S, dist s x < δ := by
  obtain ⟨t, htc, htS, hcl⟩ := TopologicalSpace.exists_countable_dense_subset (ball D)
  refine ⟨t, htS, htc, fun x hx δ hδ => ?_⟩
  obtain ⟨s, hs, hd⟩ := Metric.mem_closure_iff.1 (hcl hx) δ hδ
  exact ⟨s, hs, by rw [dist_comm]; exact hd⟩

/-- The minimum of a function continuous on the ball is the infimum over a dense subset of the ball. -/
lemma fmin_eq_iInf {D : ℕ} (f : (Fin D → ℝ) → ℝ) (hf : ContinuousOn f (ball D))
    (S : Set (Fin D → ℝ)) (hS : S ⊆ ball D)
    (hdense : ∀ x ∈ ball D, ∀ δ > 0, ∃ s ∈ S, dist s x < δ) :
    fmin D f = ⨅ s : S, f s := by
  have hIc : IsCompact (f '' ball D) := (isCompact_ball D).image_of_continuousOn hf
  have hIb : BddBelow (f '' ball D) := hIc.bddBelow
  have hIne : (f '' ball D).Nonempty := ⟨f 0, 0, zero_mem_ball D, rfl⟩
  obtain ⟨s0, hs0, -⟩ := hdense 0 (zero_mem_ball D) 1 one_pos
  have : Nonempty S := ⟨⟨s0, hs0⟩⟩
  have hbdd : BddBelow (range fun s : S => f s) := by
    obtain ⟨m, hm⟩ := hIb
    exact ⟨m, by rintro _ ⟨s, rfl⟩; exact hm ⟨s, hS s.2, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun s : S => csInf_le hIb ⟨s, hS s.2, rfl⟩
  · refine le_csInf hIne ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hcon⟩ := Metric.continuousOn_iff.1 hf x hx ε hε
    obtain ⟨s, hsS, hsd⟩ := hdense x hx δ hδ
    have hclose : dist (f s) (f x) < ε := hcon s (hS hsS) hsd
    rw [Real.dist_eq] at hclose
    have hle : f s - f x < ε := (abs_lt.1 hclose).2
    have hinf : (⨅ s : S, f s) ≤ f s := ciInf_le hbdd (⟨s, hsS⟩ : S)
    linarith

/-- The minimum over the ball of a family of functions, measurable in the parameter at every point of the ball
and continuous on the ball for every parameter, is measurable in the parameter. -/
theorem measurable_fmin {D : ℕ} {Θ : Type*} [MeasurableSpace Θ] (g : Θ → (Fin D → ℝ) → ℝ)
    (hmeas : ∀ x ∈ ball D, Measurable fun θ => g θ x) (hcont : ∀ θ, ContinuousOn (g θ) (ball D)) :
    Measurable fun θ => fmin D (g θ) := by
  obtain ⟨S, hS, hSc, hdense⟩ := exists_countable_dense_ball D
  have : Countable S := hSc.to_subtype
  have heq : (fun θ => fmin D (g θ)) = fun θ => ⨅ s : S, g θ s :=
    funext fun θ => fmin_eq_iInf (g θ) (hcont θ) S hS hdense
  rw [heq]
  exact Measurable.iInf fun s : S => hmeas s (hS s.2)

end BcoDim.Field
