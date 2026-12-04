/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.SpecPartialMin
public import BcoDim.Lib.Convex.Prox
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic.Linter.Style

/-!
# The weighted partial minimum over a subspace, and the proximal radius

Proofs of the statements of `BcoDim.Lib.Convex.SpecPartialMin`: the radius bounds at a proximal point,
the subgradient inequality at a constrained proximal point of a convex function, the partial
minimum (attained, proximal, with its subgradient), its convexity, and the existence and
uniqueness of the joint minimiser on `Sᗮ × S`.
-/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The radius bound from a minimiser `v` of `‖· - b‖²/2 + φ` with `φ ≥ m`. -/
private lemma prox_radius_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (b v v' : E) (m : ℝ) (hm : ∀ z, m ≤ φ z)
    (hmin : ∀ z, (1 / 2) * ‖v - b‖ ^ 2 + φ v ≤ (1 / 2) * ‖z - b‖ ^ 2 + φ z) :
    ‖b - v‖ ^ 2 ≤ ‖v' - b‖ ^ 2 + 2 * (φ v' - m) := by
  have h1 := hmin v'
  have h2 := hm v
  rw [norm_sub_rev b v]
  linarith

/-- The core of the radius lemma of the solve: at a minimiser `v` of `‖· - b‖²/2 + φ` with `φ ≥ m`, any
point `v'` gives `‖b - v‖² ≤ ‖v' - b‖² + 2 (φ v' - m)`, `‖v‖ ≤ ‖b‖ + ‖b - v‖` and
`φ v ≤ ‖v' - b‖²/2 + φ v'`. -/
theorem prox_radius_le : ProxRadiusSpec := by
  intro E _ _ φ b v v' m hm hmin
  refine ⟨prox_radius_sq φ b v v' m hm hmin, ?_, ?_⟩
  · have h := norm_sub_le b (b - v)
    rw [sub_sub_cancel] at h
    exact h
  · have h1 := hmin v'
    have h2 : 0 ≤ ‖v - b‖ ^ 2 := by positivity
    linarith

/-- The segment inequality: for `t ∈ (0, 1]` the point `x' + t (y - x')` is a competitor, and
convexity gives `φ x' + ⟪a - x', y - x'⟫ - φ y ≤ (t/2) ‖y - x'‖²`. -/
private lemma subgrad_gap_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (φ : E → ℝ) (a x' y : E) (hφ : ConvexOn ℝ C φ) (hx' : x' ∈ C) (hy : y ∈ C)
    (hmin : ∀ x ∈ C, (1 / 2) * ‖x' - a‖ ^ 2 + φ x' ≤ (1 / 2) * ‖x - a‖ ^ 2 + φ x)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    φ x' + ⟪a - x', y - x'⟫ - φ y ≤ t / 2 * ‖y - x'‖ ^ 2 := by
  have hxtC : (1 - t) • x' + t • y ∈ C :=
    hφ.1 hx' hy (by linarith : (0 : ℝ) ≤ 1 - t) ht.le (by ring)
  have hconv : φ ((1 - t) • x' + t • y) ≤ (1 - t) * φ x' + t * φ y := by
    have h := hφ.2 hx' hy (by linarith : (0 : ℝ) ≤ 1 - t) ht.le (by ring)
    simpa [smul_eq_mul] using h
  have hmin' := hmin _ hxtC
  have e : (1 - t) • x' + t • y - a = (x' - a) + t • (y - x') := by module
  have hq : ‖(1 - t) • x' + t • y - a‖ ^ 2
      = ‖x' - a‖ ^ 2 + 2 * ⟪x' - a, t • (y - x')⟫ + ‖t • (y - x')‖ ^ 2 := by
    rw [e, norm_add_sq_real]
  rw [hq, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hmin'
  have hi : ⟪a - x', y - x'⟫ = -⟪x' - a, y - x'⟫ := by
    rw [← inner_neg_left, neg_sub]
  have h3 : φ x' ≤ t * ⟪x' - a, y - x'⟫ + t ^ 2 / 2 * ‖y - x'‖ ^ 2
      + φ ((1 - t) • x' + t • y) := by
    linarith
  have h5 : t * φ x' ≤ t * ⟪x' - a, y - x'⟫ + t ^ 2 / 2 * ‖y - x'‖ ^ 2 + t * φ y := by
    linarith
  have h6 : t * (φ x' - ⟪x' - a, y - x'⟫ - φ y - t / 2 * ‖y - x'‖ ^ 2) ≤ 0 := by
    linarith
  have h7 : φ x' - ⟪x' - a, y - x'⟫ - φ y - t / 2 * ‖y - x'‖ ^ 2 ≤ 0 := by
    by_contra hc
    have hc' := not_le.1 hc
    have := mul_pos ht hc'
    linarith
  rw [hi]
  linarith

/-- The radius lemma of the solve and the proximal point over a convex set: the proximal point `x'` of `φ`
on `C` has the subgradient inequality at `a - x'` on `C`. -/
theorem subgradient_of_isMinOn_prox : ProxSubgradientSpec := by
  intro E _ _ C φ a x' hφ hx' hmin y hy
  by_contra hcon
  have hcon' := not_le.1 hcon
  have hgpos : 0 < φ x' + ⟪a - x', y - x'⟫ - φ y := by linarith
  have hD0 : 0 ≤ ‖y - x'‖ ^ 2 := by positivity
  have hD1 : 0 < ‖y - x'‖ ^ 2 + 1 := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min 1 ((φ x' + ⟪a - x', y - x'⟫ - φ y) / (‖y - x'‖ ^ 2 + 1)) :=
    ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min one_pos (div_pos hgpos hD1)
  have ht1 : t ≤ 1 := by
    rw [ht]
    exact min_le_left _ _
  have htk : t * (‖y - x'‖ ^ 2 + 1) ≤ φ x' + ⟪a - x', y - x'⟫ - φ y := by
    have h : t ≤ (φ x' + ⟪a - x', y - x'⟫ - φ y) / (‖y - x'‖ ^ 2 + 1) := by
      rw [ht]
      exact min_le_right _ _
    exact (le_div_iff₀ hD1).1 h
  have hgap := subgrad_gap_le C φ a x' y hφ hx' hy hmin t ht0 ht1
  nlinarith [mul_nonneg ht0.le hD0]

/-- A quantity bounded by `t K` for every `t ∈ (0, 1]` is at most `0`. -/
private lemma le_zero_of_forall_mul_le {G K : ℝ} (hK : 0 ≤ K)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → G ≤ t * K) : G ≤ 0 := by
  by_contra hG
  have hG' : 0 < G := not_le.1 hG
  have hK1 : 0 < K + 1 := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min 1 (G / (K + 1)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min one_pos (div_pos hG' hK1)
  have ht1 : t ≤ 1 := by
    rw [ht]
    exact min_le_left _ _
  have htk : t ≤ G / (K + 1) := by
    rw [ht]
    exact min_le_right _ _
  have h2 : t * (K + 1) ≤ G := (le_div_iff₀ hK1).1 htk
  have h3 := h t ht0 ht1
  linarith

/-- The segment inequality on the pair: for `x ∈ Sᗮ`, `w ∈ S` and `t ∈ (0, 1]`, the point
`(x' + t (x - x'), w' + t (w - w'))` is a competitor of the joint minimiser `(x', w')`. -/
private lemma pair_gap_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (ψ : E → ℝ) (ε : ℝ) (w₀ a x' w' x w : E) (hψ : ConvexOn ℝ Set.univ ψ)
    (hx' : x' ∈ Sᗮ) (hx : x ∈ Sᗮ) (hw' : w' ∈ S) (hw : w ∈ S)
    (hmin : ∀ x ∈ Sᗮ, ∀ w ∈ S, jointObj ψ ε w₀ a x' w' ≤ jointObj ψ ε w₀ a x w)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    ψ (x' + w') + ⟪a - x', x - x'⟫ - ε * ⟪w' - w₀, w - w'⟫ - ψ (x + w) ≤
      t * (‖x - x'‖ ^ 2 / 2 + ε * (‖w - w'‖ ^ 2 / 2)) := by
  have hXt : x' + t • (x - x') ∈ Sᗮ :=
    Submodule.add_mem _ hx' (Submodule.smul_mem _ t (Submodule.sub_mem _ hx hx'))
  have hWt : w' + t • (w - w') ∈ S :=
    S.add_mem hw' (S.smul_mem t (S.sub_mem hw hw'))
  have hJ := hmin _ hXt _ hWt
  have hc : ψ (x' + t • (x - x') + (w' + t • (w - w'))) ≤
      (1 - t) * ψ (x' + w') + t * ψ (x + w) := by
    have e : x' + t • (x - x') + (w' + t • (w - w')) = (1 - t) • (x' + w') + t • (x + w) := by
      module
    rw [e]
    have h := hψ.2 (Set.mem_univ (x' + w')) (Set.mem_univ (x + w))
      (by linarith : (0 : ℝ) ≤ 1 - t) ht.le (by ring)
    simpa [smul_eq_mul] using h
  have e1 : x' + t • (x - x') - a = (x' - a) + t • (x - x') := by abel
  have e2 : w' + t • (w - w') - w₀ = (w' - w₀) + t • (w - w') := by abel
  have n1 : ‖x' + t • (x - x') - a‖ ^ 2
      = ‖x' - a‖ ^ 2 + 2 * t * ⟪x' - a, x - x'⟫ + t ^ 2 * ‖x - x'‖ ^ 2 := by
    rw [e1, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    ring
  have n2 : ‖w' + t • (w - w') - w₀‖ ^ 2
      = ‖w' - w₀‖ ^ 2 + 2 * t * ⟪w' - w₀, w - w'⟫ + t ^ 2 * ‖w - w'‖ ^ 2 := by
    rw [e2, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    ring
  unfold jointObj at hJ
  rw [n1, n2] at hJ
  have hi : ⟪a - x', x - x'⟫ = -⟪x' - a, x - x'⟫ := by
    rw [← inner_neg_left, neg_sub]
  rw [hi]
  have h5 : t * (ψ (x' + w') - ⟪x' - a, x - x'⟫ - ε * ⟪w' - w₀, w - w'⟫ - ψ (x + w)) ≤
      t * (t * (‖x - x'‖ ^ 2 / 2 + ε * (‖w - w'‖ ^ 2 / 2))) := by
    linarith
  have h6 := le_of_mul_le_mul_left h5 ht
  linarith

/-- The subgradient inequality of `ψ` at `x' + w'` with slope `(a - x') - ε (w' - w₀)`, on the
points `x + w` with `x ∈ Sᗮ`, `w ∈ S`. -/
private lemma subgrad_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (ψ : E → ℝ) (ε : ℝ) (w₀ a x' w' x w : E) (hψ : ConvexOn ℝ Set.univ ψ)
    (hε : 0 ≤ ε) (hx' : x' ∈ Sᗮ) (hx : x ∈ Sᗮ) (hw' : w' ∈ S) (hw : w ∈ S)
    (hmin : ∀ x ∈ Sᗮ, ∀ w ∈ S, jointObj ψ ε w₀ a x' w' ≤ jointObj ψ ε w₀ a x w) :
    ψ (x' + w') + ⟪a - x', x - x'⟫ - ε * ⟪w' - w₀, w - w'⟫ ≤ ψ (x + w) := by
  have hK : 0 ≤ ‖x - x'‖ ^ 2 / 2 + ε * (‖w - w'‖ ^ 2 / 2) :=
    add_nonneg (by positivity) (mul_nonneg hε (by positivity))
  have h : ψ (x' + w') + ⟪a - x', x - x'⟫ - ε * ⟪w' - w₀, w - w'⟫ - ψ (x + w) ≤ 0 :=
    le_zero_of_forall_mul_le hK
      (fun t ht ht1 => pair_gap_le S ψ ε w₀ a x' w' x w hψ hx' hx hw' hw hmin t ht ht1)
  linarith

/-- `ε/2 ‖w - w₀‖² - ε ⟪w' - w₀, w - w'⟫ = ε/2 ‖w - w'‖² + ε/2 ‖w' - w₀‖²`. -/
private lemma sq_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε : ℝ) (w w' w₀ : E) :
    ε / 2 * ‖w - w₀‖ ^ 2 - ε * ⟪w' - w₀, w - w'⟫
      = ε / 2 * ‖w - w'‖ ^ 2 + ε / 2 * ‖w' - w₀‖ ^ 2 := by
  have e : w - w₀ = (w - w') + (w' - w₀) := by abel
  have hc : ⟪w' - w₀, w - w'⟫ = ⟪w - w', w' - w₀⟫ := real_inner_comm _ _
  rw [e, norm_add_sq_real, hc]
  ring

/-- The inner product of `(p - ε q)` with a sum, split into its two parts. -/
private lemma inner_grad_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q u v : E) (ε : ℝ) :
    ⟪p - ε • q, u + v⟫ = ⟪p, u⟫ + ⟪p, v⟫ - ε * (⟪q, u⟫ + ⟪q, v⟫) := by
  simp only [inner_add_right, inner_sub_left, real_inner_smul_left]
  ring

/-- The partial minimum over `S` is bounded below by the lower bound of `ψ`. -/
private lemma partialMin_bdd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (ψ : E → ℝ) (ε m : ℝ) (w₀ x : E) (hε : 0 < ε) (hm : ∀ z, m ≤ ψ z) :
    BddBelow (Set.range fun w : S => ψ (x + w) + ε / 2 * ‖(w : E) - w₀‖ ^ 2) := by
  refine ⟨m, ?_⟩
  rintro _ ⟨w, rfl⟩
  dsimp only
  have h1 := hm (x + w)
  have h2 : 0 ≤ ε / 2 * ‖(w : E) - w₀‖ ^ 2 := mul_nonneg (by linarith) (by positivity)
  linarith

/-- The partial minimum is at most its value at any point of `S`. -/
private lemma partialMin_le_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (ψ : E → ℝ) (ε m : ℝ) (w₀ x w : E) (hw : w ∈ S) (hε : 0 < ε)
    (hm : ∀ z, m ≤ ψ z) :
    partialMin S ψ ε w₀ x ≤ ψ (x + w) + ε / 2 * ‖w - w₀‖ ^ 2 := by
  unfold partialMin
  exact ciInf_le (partialMin_bdd S ψ ε m w₀ x hε hm) (⟨w, hw⟩ : S)

/-- A lower bound on every value over `S` is a lower bound of the partial minimum. -/
private lemma le_partialMin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (ψ : E → ℝ) (ε : ℝ) (w₀ x w₁ : E) (hw₁ : w₁ ∈ S) (c : ℝ)
    (h : ∀ w ∈ S, c ≤ ψ (x + w) + ε / 2 * ‖w - w₀‖ ^ 2) : c ≤ partialMin S ψ ε w₀ x := by
  unfold partialMin
  have : Nonempty S := ⟨⟨w₁, hw₁⟩⟩
  exact le_ciInf fun w : S => h w w.2

/-- The partial minimum is attained at `w'` when `w'` minimises over `S`. -/
private lemma partialMin_eq_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) (ψ : E → ℝ) (ε m : ℝ) (w₀ x w' : E) (hw' : w' ∈ S) (hε : 0 < ε)
    (hm : ∀ z, m ≤ ψ z)
    (hmin : ∀ w ∈ S, ψ (x + w') + ε / 2 * ‖w' - w₀‖ ^ 2 ≤ ψ (x + w) + ε / 2 * ‖w - w₀‖ ^ 2) :
    partialMin S ψ ε w₀ x = ψ (x + w') + ε / 2 * ‖w' - w₀‖ ^ 2 :=
  le_antisymm (partialMin_le_of_mem S ψ ε m w₀ x w' hw' hε hm)
    (le_partialMin S ψ ε w₀ x w' hw' _ hmin)

/-- The proximal and subgradient parts of the held span lemma: at a minimiser `(x', w')` of the joint objective
on `Sᗮ × S`, the partial minimum is attained at `w'`; `x'` is the proximal point of `ψ^ε` at `a` on `Sᗮ`, with
subgradient `a - x'`; `(a - x') - ε (w' - w₀)` is a subgradient of `ψ` at `x' + w'`; and
`ε ‖w' - w₀‖² ≤ ‖a‖² + 2 (ψ w₀ - m)`. -/
theorem partialMin_attained_and_prox : PartialMinSpec := by
  intro E _ _ _ S ψ ε m w₀ a x' w' hψ hε hm hw₀ ha hx' hw' hmin
  have hi : ∀ w ∈ S, ψ (x' + w') + ε / 2 * ‖w' - w₀‖ ^ 2 ≤ ψ (x' + w) + ε / 2 * ‖w - w₀‖ ^ 2 := by
    intro w hw
    have h := hmin x' hx' w hw
    unfold jointObj at h
    linarith
  have hP : partialMin S ψ ε w₀ x' = ψ (x' + w') + ε / 2 * ‖w' - w₀‖ ^ 2 :=
    partialMin_eq_at S ψ ε m w₀ x' w' hw' hε hm hi
  refine ⟨hP, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have key : ∀ w ∈ S, (1 / 2) * ‖x' - a‖ ^ 2 + (ψ (x' + w') + ε / 2 * ‖w' - w₀‖ ^ 2) ≤
        (1 / 2) * ‖x - a‖ ^ 2 + (ψ (x + w) + ε / 2 * ‖w - w₀‖ ^ 2) := by
      intro w hw
      have h := hmin x hx w hw
      unfold jointObj at h
      linarith
    have hlow := le_partialMin S ψ ε w₀ x w₀ hw₀
      ((1 / 2) * ‖x' - a‖ ^ 2 + (ψ (x' + w') + ε / 2 * ‖w' - w₀‖ ^ 2) - (1 / 2) * ‖x - a‖ ^ 2)
      (fun w hw => by linarith [key w hw])
    rw [hP]
    linarith
  · intro y hy
    rw [hP]
    apply le_partialMin S ψ ε w₀ y w₀ hw₀
    intro w hw
    have he := subgrad_pair S ψ ε w₀ a x' w' y w hψ hε.le hx' hy hw' hw hmin
    have hid := sq_split ε w w' w₀
    have hn : 0 ≤ ε / 2 * ‖w - w'‖ ^ 2 := mul_nonneg (by linarith) (by positivity)
    linarith
  · intro y
    obtain ⟨w, hw, x, hx, rfl⟩ := S.exists_add_mem_mem_orthogonal y
    have hax : a - x' ∈ Sᗮ := Submodule.sub_mem _ ha hx'
    have hxx : x - x' ∈ Sᗮ := Submodule.sub_mem _ hx hx'
    have hww : w - w' ∈ S := S.sub_mem hw hw'
    have hw0 : w' - w₀ ∈ S := S.sub_mem hw' hw₀
    have k1 : ⟪a - x', w - w'⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hww hax
    have k2 : ⟪w' - w₀, x - x'⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hw0 hxx
    have he := subgrad_pair S ψ ε w₀ a x' w' x w hψ hε.le hx' hx hw' hw hmin
    have hin : ⟪(a - x') - ε • (w' - w₀), (x + w) - (x' + w')⟫
        = ⟪a - x', x - x'⟫ - ε * ⟪w' - w₀, w - w'⟫ := by
      rw [show (x + w) - (x' + w') = (x - x') + (w - w') by abel, inner_grad_pair, k1, k2]
      ring
    rw [add_comm w x, hin]
    linarith
  · have h0 := hmin 0 (Submodule.zero_mem _) w₀ hw₀
    have e0 : jointObj ψ ε w₀ a 0 w₀ = (1 / 2) * ‖a‖ ^ 2 + ψ w₀ := by
      unfold jointObj
      simp
    rw [e0] at h0
    unfold jointObj at h0
    have h1 := hm (x' + w')
    have h2 : 0 ≤ (1 / 2) * ‖x' - a‖ ^ 2 := by positivity
    linarith

/-- The convex combination inequality for squared norms with weights summing to `1`. -/
private lemma norm_sq_convex_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) (u v : E) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  have h2 : 0 ≤ a * (1 - a) * ‖u - v‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (by positivity)
  rw [norm_sub_sq_real] at h2
  simp only [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  nlinarith [h2]

/-- The convexity part of the held span lemma: the weighted partial minimum of a convex function bounded below
is convex. -/
theorem convexOn_partialMin : PartialMinConvexSpec := by
  intro E _ _ S ψ ε m w₀ hψ hε hm hw₀
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab => ?_⟩
  have : Nonempty S := ⟨⟨w₀, hw₀⟩⟩
  have key : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      partialMin S ψ ε w₀ (a • x₁ + b • x₂) ≤
        a * (ψ (x₁ + w₁) + ε / 2 * ‖w₁ - w₀‖ ^ 2) + b * (ψ (x₂ + w₂) + ε / 2 * ‖w₂ - w₀‖ ^ 2) := by
    intro w₁ hw₁ w₂ hw₂
    have hw : a • w₁ + b • w₂ ∈ S := S.add_mem (S.smul_mem a hw₁) (S.smul_mem b hw₂)
    have h1 := partialMin_le_of_mem S ψ ε m w₀ (a • x₁ + b • x₂) (a • w₁ + b • w₂) hw hε hm
    have e1 : a • x₁ + b • x₂ + (a • w₁ + b • w₂) = a • (x₁ + w₁) + b • (x₂ + w₂) := by
      module
    have e2 : a • w₁ + b • w₂ - w₀ = a • (w₁ - w₀) + b • (w₂ - w₀) := by
      rw [show a • (w₁ - w₀) + b • (w₂ - w₀) = a • w₁ + b • w₂ - (a + b) • w₀ by module, hab,
        one_smul]
    have hc1 : ψ (a • (x₁ + w₁) + b • (x₂ + w₂)) ≤ a * ψ (x₁ + w₁) + b * ψ (x₂ + w₂) := by
      have h := hψ.2 (Set.mem_univ (x₁ + w₁)) (Set.mem_univ (x₂ + w₂)) ha hb hab
      simpa [smul_eq_mul] using h
    have hn := norm_sq_convex_comb a b (w₁ - w₀) (w₂ - w₀) ha hb hab
    have hε2 : 0 ≤ ε / 2 := by linarith
    have h3 := mul_le_mul_of_nonneg_left hn hε2
    rw [e1, e2] at h1
    linarith
  have hA : a * partialMin S ψ ε w₀ x₁
      = ⨅ w₁ : S, a * (ψ (x₁ + w₁) + ε / 2 * ‖(w₁ : E) - w₀‖ ^ 2) := by
    unfold partialMin
    exact Real.mul_iInf_of_nonneg ha _
  have hB : b * partialMin S ψ ε w₀ x₂
      = ⨅ w₂ : S, b * (ψ (x₂ + w₂) + ε / 2 * ‖(w₂ : E) - w₀‖ ^ 2) := by
    unfold partialMin
    exact Real.mul_iInf_of_nonneg hb _
  have step1 : ∀ w₂ : S, partialMin S ψ ε w₀ (a • x₁ + b • x₂)
      - b * (ψ (x₂ + w₂) + ε / 2 * ‖(w₂ : E) - w₀‖ ^ 2)
      ≤ ⨅ w₁ : S, a * (ψ (x₁ + w₁) + ε / 2 * ‖(w₁ : E) - w₀‖ ^ 2) := fun w₂ =>
    le_ciInf fun w₁ : S => by linarith [key w₁ w₁.2 w₂ w₂.2]
  have step2 : partialMin S ψ ε w₀ (a • x₁ + b • x₂)
      - ⨅ w₁ : S, a * (ψ (x₁ + w₁) + ε / 2 * ‖(w₁ : E) - w₀‖ ^ 2)
      ≤ ⨅ w₂ : S, b * (ψ (x₂ + w₂) + ε / 2 * ‖(w₂ : E) - w₀‖ ^ 2) :=
    le_ciInf fun w₂ : S => by linarith [step1 w₂]
  simp only [smul_eq_mul]
  linarith [hA, hB, step2]

/-- The projection onto `Sᗮ` of `x + s`, with `x ∈ Sᗮ` and `s ∈ S`, is `x`. -/
private lemma starProjection_orth_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Submodule ℝ E) (x s : E)
    (hx : x ∈ Sᗮ) (hs : s ∈ S) : Sᗮ.starProjection (x + s) = x := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hx
  intro w hw
  rw [add_sub_cancel_left]
  exact Submodule.inner_right_of_mem_orthogonal hs hw

/-- The projection onto `S` of `x + s`, with `x ∈ Sᗮ` and `s ∈ S`, is `s`. -/
private lemma starProjection_add_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Submodule ℝ E) (x s : E)
    (hx : x ∈ Sᗮ) (hs : s ∈ S) : S.starProjection (x + s) = s := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hs
  intro w hw
  rw [add_sub_cancel_right]
  exact Submodule.inner_left_of_mem_orthogonal hw hx

/-- The existence part of the held span lemma: for `ψ` convex and differentiable on a finite-dimensional space,
the joint objective has a unique minimiser on `Sᗮ × S`. The change of variables
`v = x + √ε (w - w₀)` turns it into the proximal point of `v ↦ ψ (Qv + w₀ + ε^{-1/2} Pv)`. -/
theorem existsUnique_jointObj_min : JointProxSpec := by
  intro E _ _ _ S ψ ε w₀ a hψ hψd hε hw₀ ha
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt ε := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.2 hε
  have hr2 : r ^ 2 = ε := by
    rw [hr]
    exact Real.sq_sqrt hε.le
  obtain ⟨T, hT⟩ : ∃ T : E → E,
      ∀ v, T v = Sᗮ.starProjection v + w₀ + r⁻¹ • S.starProjection v :=
    ⟨fun v => Sᗮ.starProjection v + w₀ + r⁻¹ • S.starProjection v, fun v => rfl⟩
  have hTd : Differentiable ℝ T := by
    have hfun : T = fun v => Sᗮ.starProjection v + w₀ + r⁻¹ • S.starProjection v :=
      funext hT
    rw [hfun]
    fun_prop
  have hTaff : ∀ u v : E, ∀ p q : ℝ, p + q = 1 → p • T u + q • T v = T (p • u + q • v) := by
    intro u v p q hpq
    simp only [hT, map_add, map_smul]
    linear_combination (norm := module) hpq • w₀
  have hconv : ConvexOn ℝ Set.univ (fun v => ψ (T v)) := by
    refine ⟨convex_univ, fun u _ v _ p q hp hq hpq => ?_⟩
    show ψ (T (p • u + q • v)) ≤ p • ψ (T u) + q • ψ (T v)
    rw [← hTaff u v p q hpq]
    have h := hψ.2 (Set.mem_univ (T u)) (Set.mem_univ (T v)) hp hq hpq
    simpa [smul_eq_mul] using h
  have hdiff : Differentiable ℝ (fun v => ψ (T v)) := hψd.comp hTd
  obtain ⟨Y0, hY0, huniq⟩ := existsUnique_prox E (fun v => ψ (T v)) a hconv hdiff
  have hY0min : ∀ x : E, (1 / 2) * ‖Y0 - a‖ ^ 2 + ψ (T Y0) ≤ (1 / 2) * ‖x - a‖ ^ 2 + ψ (T x) :=
    hY0.1
  -- the joint objective in the variable `v = x + r (w - w₀)`
  have hJV : ∀ x ∈ Sᗮ, ∀ w ∈ S, jointObj ψ ε w₀ a x w
      = (1 / 2) * ‖(x + r • (w - w₀)) - a‖ ^ 2 + ψ (T (x + r • (w - w₀))) := by
    intro x hx w hw
    have hs : r • (w - w₀) ∈ S := S.smul_mem r (S.sub_mem hw hw₀)
    have hT1 : T (x + r • (w - w₀)) = x + w := by
      rw [hT, starProjection_orth_add S x _ hx hs, starProjection_add_mem S x _ hx hs, smul_smul,
        inv_mul_cancel₀ hr0.ne', one_smul]
      abel
    have hin : ⟪x - a, r • (w - w₀)⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal hs (Submodule.sub_mem _ hx ha)
    have hxa : (x + r • (w - w₀)) - a = (x - a) + r • (w - w₀) := by abel
    rw [hT1, hxa, norm_add_sq_real, hin, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hr2]
    unfold jointObj
    ring
  have hV_of : ∀ v : E, Sᗮ.starProjection v + r • ((w₀ + r⁻¹ • S.starProjection v) - w₀) = v := by
    intro v
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul,
      Submodule.starProjection_orthogonal_val]
    abel
  have hQ_mem : ∀ v : E, Sᗮ.starProjection v ∈ Sᗮ :=
    fun v => Submodule.starProjection_apply_mem Sᗮ v
  have hw_mem : ∀ v : E, w₀ + r⁻¹ • S.starProjection v ∈ S := fun v =>
    S.add_mem hw₀ (S.smul_mem r⁻¹ (Submodule.starProjection_apply_mem S v))
  refine ⟨Sᗮ.starProjection Y0, hQ_mem Y0, w₀ + r⁻¹ • S.starProjection Y0, hw_mem Y0, ?_, ?_⟩
  · intro x hx w hw
    have hl := hJV (Sᗮ.starProjection Y0) (hQ_mem Y0) (w₀ + r⁻¹ • S.starProjection Y0) (hw_mem Y0)
    rw [hV_of Y0] at hl
    rw [hl, hJV x hx w hw]
    exact hY0min _
  · intro x'' hx'' w'' hw'' hmin''
    have hs : r • (w'' - w₀) ∈ S := S.smul_mem r (S.sub_mem hw'' hw₀)
    have hv''min : ∀ z : E, (1 / 2) * ‖(x'' + r • (w'' - w₀)) - a‖ ^ 2
        + ψ (T (x'' + r • (w'' - w₀))) ≤ (1 / 2) * ‖z - a‖ ^ 2 + ψ (T z) := by
      intro z
      have hz := hmin'' (Sᗮ.starProjection z) (hQ_mem z) (w₀ + r⁻¹ • S.starProjection z) (hw_mem z)
      rw [hJV x'' hx'' w'' hw'', hJV _ (hQ_mem z) _ (hw_mem z), hV_of z] at hz
      exact hz
    have hsub : ∀ z : E, ψ (T (x'' + r • (w'' - w₀)))
        + ⟪a - (x'' + r • (w'' - w₀)), z - (x'' + r • (w'' - w₀))⟫ ≤ ψ (T z) :=
      fun z => subgradient_of_isMinOn_prox E Set.univ (fun v => ψ (T v)) a
        (x'' + r • (w'' - w₀)) hconv (Set.mem_univ _) (fun x _ => hv''min x) z (Set.mem_univ z)
    have hv''eq : x'' + r • (w'' - w₀) = Y0 := huniq _ ⟨hv''min, hsub⟩
    have hxeq : x'' = Sᗮ.starProjection Y0 := by
      rw [← hv''eq, starProjection_orth_add S x'' _ hx'' hs]
    have hweq : w'' = w₀ + r⁻¹ • S.starProjection Y0 := by
      have hP := starProjection_add_mem S x'' _ hx'' hs
      rw [hv''eq] at hP
      rw [hP, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
      abel
    exact ⟨hxeq, hweq⟩

end BcoDim.Lib
