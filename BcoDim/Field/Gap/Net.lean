/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Statement
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# A finite net of the Euclidean unit ball

For every mesh `ε > 0` the ball `B^D` has a finite subset `N` of points of the ball such that every point of the ball
lies within Euclidean distance `ε` of a point of `N`, with `#N ≤ (2 √D / ε + 2)^D`.

The cells of side `δ = ε / √D` cut the cube `[-1, 1]^D` in `(⌈2/δ⌉₊ + 1)^D` boxes, indexed by `netCell δ`. Two points of
one cell differ by less than `δ` in every coordinate, so their squared distance is at most `D δ² = ε²`. One point of
the ball is chosen in each cell that meets the ball.
-/

namespace BcoDim.Field

open Finset Real

/-- The cell index of a point `x` at mesh `δ`: `⌊(x i + 1) / δ⌋₊` in each coordinate `i`. -/
noncomputable def netCell {D : ℕ} (δ : ℝ) (x : Fin D → ℝ) : Fin D → ℕ :=
  fun i => ⌊(x i + 1) / δ⌋₊

/-- A point of the ball has every coordinate in `[-1, 1]`. -/
lemma netCoord_bounds {D : ℕ} {x : Fin D → ℝ} (hx : x ∈ ball D) (i : Fin D) : -1 ≤ x i ∧ x i ≤ 1 := by
  have hx' : x ⬝ᵥ x ≤ 1 := hx
  have h1 : x i * x i ≤ x ⬝ᵥ x := by
    unfold dotProduct
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i)
  have h2 : x i * x i ≤ 1 := h1.trans hx'
  constructor <;> nlinarith

/-- Two real numbers with the same floor cell at mesh `δ` differ by less than `δ`, so their squares differ by at
most `δ²`. -/
lemma netCoord_sq_le {δ : ℝ} (hδ : 0 < δ) {a b : ℝ} (ha : 0 ≤ a + 1) (hb : 0 ≤ b + 1)
    (h : ⌊(a + 1) / δ⌋₊ = ⌊(b + 1) / δ⌋₊) : (a - b) * (a - b) ≤ δ ^ 2 := by
  have hδ' : δ ≠ 0 := hδ.ne'
  have h1 : ((⌊(a + 1) / δ⌋₊ : ℕ) : ℝ) ≤ (a + 1) / δ := Nat.floor_le (div_nonneg ha hδ.le)
  have h2 : (a + 1) / δ < ⌊(a + 1) / δ⌋₊ + 1 := Nat.lt_floor_add_one _
  have h3 : ((⌊(b + 1) / δ⌋₊ : ℕ) : ℝ) ≤ (b + 1) / δ := Nat.floor_le (div_nonneg hb hδ.le)
  have h4 : (b + 1) / δ < ⌊(b + 1) / δ⌋₊ + 1 := Nat.lt_floor_add_one _
  rw [h] at h1 h2
  have hab : a - b = δ * ((a + 1) / δ - (b + 1) / δ) := by
    field_simp
    ring
  have ht1 : -1 < (a + 1) / δ - (b + 1) / δ := by linarith
  have ht2 : (a + 1) / δ - (b + 1) / δ < 1 := by linarith
  have ht : ((a + 1) / δ - (b + 1) / δ) ^ 2 ≤ 1 := by nlinarith
  calc (a - b) * (a - b) = δ ^ 2 * ((a + 1) / δ - (b + 1) / δ) ^ 2 := by rw [hab]; ring
    _ ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left ht (sq_nonneg δ)
    _ = δ ^ 2 := mul_one _

/-- Two points of the ball in one cell have squared distance at most `D δ²`. -/
lemma netCell_dot_le {D : ℕ} {δ : ℝ} (hδ : 0 < δ) {x y : Fin D → ℝ} (hx : x ∈ ball D) (hy : y ∈ ball D)
    (h : netCell δ x = netCell δ y) : (x - y) ⬝ᵥ (x - y) ≤ (D : ℝ) * δ ^ 2 := by
  have hc : ∀ i : Fin D, (x i - y i) * (x i - y i) ≤ δ ^ 2 := fun i =>
    netCoord_sq_le hδ (a := x i) (b := y i) (by linarith [(netCoord_bounds hx i).1])
      (by linarith [(netCoord_bounds hy i).1]) (congrFun h i)
  simp only [dotProduct, Pi.sub_apply]
  calc ∑ i : Fin D, (x i - y i) * (x i - y i) ≤ ∑ _i : Fin D, δ ^ 2 :=
        Finset.sum_le_sum (fun i _ => hc i)
    _ = (D : ℝ) * δ ^ 2 := by simp

/-- The cell index of a point of the ball lies below `⌈2/δ⌉₊ + 1` in each coordinate. -/
lemma netCell_le {D : ℕ} {δ : ℝ} (hδ : 0 < δ) {x : Fin D → ℝ} (hx : x ∈ ball D) (i : Fin D) :
    netCell δ x i ≤ ⌈2 / δ⌉₊ := by
  obtain ⟨h1, h2⟩ := netCoord_bounds hx i
  have hle : (x i + 1) / δ ≤ 2 / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
  have hfl : ⌊(x i + 1) / δ⌋₊ ≤ ⌊2 / δ⌋₊ := Nat.floor_mono hle
  exact hfl.trans (Nat.floor_le_ceil _)

/-- The cell index of a point of the ball is one of the indices of the box `(⌈2/δ⌉₊ + 1)^D`. -/
lemma netCell_mem {D : ℕ} {δ : ℝ} (hδ : 0 < δ) {x : Fin D → ℝ} (hx : x ∈ ball D) :
    netCell δ x ∈ Fintype.piFinset fun _ : Fin D => Finset.range (⌈2 / δ⌉₊ + 1) :=
  Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (netCell_le hδ hx i))

/-- The square of `δ = ε / √D` times `D` is `ε²`. -/
lemma net_mul_sq {D : ℕ} (hD : 1 ≤ D) (ε : ℝ) : (D : ℝ) * (ε / √(D : ℝ)) ^ 2 = ε ^ 2 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  rw [div_pow, Real.sq_sqrt hD'.le]
  field_simp

/-- A finite net of the ball of mesh `ε`, of cardinality at most `(2 √D / ε + 2)^D`. -/
theorem exists_net_ball (D : ℕ) (hD : 1 ≤ D) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : Finset (Fin D → ℝ), (∀ y ∈ N, y ∈ ball D) ∧
      (∀ x ∈ ball D, ∃ y ∈ N, √((x - y) ⬝ᵥ (x - y)) ≤ ε) ∧
      (N.card : ℝ) ≤ (2 * √(D : ℝ) / ε + 2) ^ D := by
  classical
  have hD' : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / √(D : ℝ) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact div_pos hε (Real.sqrt_pos.mpr hD')
  have hsq : (D : ℝ) * δ ^ 2 = ε ^ 2 := by
    rw [hδdef]
    exact net_mul_sq hD ε
  have h2d : 2 / δ = 2 * √(D : ℝ) / ε := by
    rw [hδdef, div_div_eq_mul_div]
  let K : Finset (Fin D → ℕ) := Fintype.piFinset fun _ : Fin D => Finset.range (⌈2 / δ⌉₊ + 1)
  let G : Finset (Fin D → ℕ) := K.filter fun k => ∃ x ∈ ball D, netCell δ x = k
  let g : (Fin D → ℕ) → (Fin D → ℝ) := fun k =>
    Classical.epsilon fun y => y ∈ ball D ∧ netCell δ y = k
  have hg : ∀ k ∈ G, g k ∈ ball D ∧ netCell δ (g k) = k := fun k hk =>
    Classical.epsilon_spec (Finset.mem_filter.mp hk).2
  refine ⟨G.image g, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    exact (hg k hk).1
  · intro x hx
    have hxG : netCell δ x ∈ G := Finset.mem_filter.mpr ⟨netCell_mem hδ hx, x, hx, rfl⟩
    refine ⟨g (netCell δ x), Finset.mem_image_of_mem g hxG, ?_⟩
    obtain ⟨hgb, hgc⟩ := hg _ hxG
    have hle := netCell_dot_le hδ hx hgb (hgc.symm)
    calc √((x - g (netCell δ x)) ⬝ᵥ (x - g (netCell δ x))) ≤ √(ε ^ 2) :=
          Real.sqrt_le_sqrt (hle.trans hsq.le)
      _ = ε := Real.sqrt_sq hε.le
  · have hcard : (G.image g).card ≤ (⌈2 / δ⌉₊ + 1) ^ D := by
      calc (G.image g).card ≤ G.card := Finset.card_image_le
        _ ≤ K.card := Finset.card_filter_le _ _
        _ = (⌈2 / δ⌉₊ + 1) ^ D := by simp [K]
    have hcardR : ((G.image g).card : ℝ) ≤ ((⌈2 / δ⌉₊ : ℝ) + 1) ^ D := by
      exact_mod_cast hcard
    have h0 : (0 : ℝ) ≤ 2 / δ := div_nonneg (by norm_num) hδ.le
    have hM : (⌈2 / δ⌉₊ : ℝ) + 1 ≤ 2 * √(D : ℝ) / ε + 2 := by
      rw [← h2d]
      linarith [Nat.ceil_lt_add_one h0]
    have hM0 : (0 : ℝ) ≤ (⌈2 / δ⌉₊ : ℝ) + 1 := by positivity
    exact hcardR.trans (pow_le_pow_left₀ hM0 hM D)

end BcoDim.Field
