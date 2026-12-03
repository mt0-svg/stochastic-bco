/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.PosSqrt
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

/-!
# Lemma 7.2 of the paper: the metric `M` and the loss `φ` of the black box (Case N of Lemma 7.7 of the paper)

The deterministic part of Lemma 7.2 of the paper: steps (a), (d) and the bound of (e) on one
path. For a frame `(m, A)`, a level `λ`, a direction `g`, `α ≥ 0`, `τ₁ > 0` and a depth `D_d` (`3 D₁`), the
metric is `M = (3/D_d²) I + AᵀA/27 + α² g gᵀ` (`nMetric`), and the black box plays
`φ(q) = (e(m + A y) - λ + α (τ₁ - ⟪g, y⟫)₊)/15` at `y = M^{-1/2} q` (`nPhi`, with `M^{-1/2} = nRinv`), for `e` convex
and `5/2`-Lipschitz on `ℝ^d` (the radial extension of the loss).

* (a) `nPhi_mem_lossB`: `φ` is convex and `1`-Lipschitz (its constant is `(5/2 · 27^{1/2} + 1)/15 ≤ 0.94`);
  `norm_nRinv_le`: `|M^{-1/2} q| ≤ (D_d/√3) |q|`.
* (d) `nPhi_comparator`: if `|v| ≤ D_d/3`, `|A v| ≤ 3`, `⟪g, v⟫ > τ₁`, `(α τ₁)² ≤ 1/3` and `e ≤ λ` at
  `m + A v''`, `v'' = (τ₁/⟪g, v⟫) v`, then `φ ≤ 0` at a point of the unit ball (the point `M^{1/2} v''`).
* (d) `nPhi_accept`: a point with `15 φ(q) ≤ η`, when `e ≥ f⋆` and `λ - f⋆ ≤ η`, has `α (τ₁ - ⟪g, y⟫) ≤ 2 η` and
  `e(m + A y) - λ ≤ η`.
* (e) `nPhi_bill`: a play at `y = M^{-1/2} q` has `e(m + A y) - f⋆ ≤ 15 (φ(q) - φ(q₀)) + 15 φ(0) + λ - f⋆` for any
  `q₀` with `φ(q₀) ≤ φ(0)`; and `15 φ(0) = e(m) - λ + α τ₁`.
-/

open MeasureTheory Real Metric
open scoped RealInnerProductSpace

namespace BcoDim.Oct30.Count

open Anchor

variable {d : ℕ}

/-- The metric of Lemma 7.2 of the paper: `M =(3/D_d²) I + AᵀA/27 + α² g gᵀ`. -/
noncomputable def nMetric (Dd α : ℝ) (A : L d) (g : Euc d) : L d :=
  (3 / Dd ^ 2) • ContinuousLinearMap.id ℝ (Euc d) + (1 / 27 : ℝ) • (ContinuousLinearMap.adjoint A ∘L A) +
    α ^ 2 • rankOne g

lemma nMetric_inner (Dd α : ℝ) (A : L d) (g y z : Euc d) :
    ⟪nMetric Dd α A g y, z⟫ = 3 / Dd ^ 2 * ⟪y, z⟫ + 1 / 27 * ⟪A y, A z⟫ + α ^ 2 * (⟪g, y⟫ * ⟪g, z⟫) := by
  simp only [nMetric, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, inner_add_left, real_inner_smul_left, inner_rankOne,
    ContinuousLinearMap.adjoint_inner_left]

lemma nMetric_symm (Dd α : ℝ) (A : L d) (g x y : Euc d) : ⟪nMetric Dd α A g x, y⟫ = ⟪x, nMetric Dd α A g y⟫ := by
  rw [real_inner_comm (nMetric Dd α A g y) x, nMetric_inner, nMetric_inner, real_inner_comm x y,
    real_inner_comm (A x) (A y)]
  ring

lemma nMetric_form (Dd α : ℝ) (A : L d) (g y : Euc d) :
    ⟪nMetric Dd α A g y, y⟫ = 3 / Dd ^ 2 * ‖y‖ ^ 2 + ‖A y‖ ^ 2 / 27 + α ^ 2 * ⟪g, y⟫ ^ 2 := by
  rw [nMetric_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

lemma nMetric_pos (Dd α : ℝ) (A : L d) (g y : Euc d) : 3 / Dd ^ 2 * ‖y‖ ^ 2 ≤ ⟪nMetric Dd α A g y, y⟫ := by
  rw [nMetric_form]
  have h1 : 0 ≤ ‖A y‖ ^ 2 / 27 := by positivity
  have h2 : 0 ≤ α ^ 2 * ⟪g, y⟫ ^ 2 := by positivity
  linarith

/-- `M^{-1/2}`. -/
noncomputable def nRinv (Dd α : ℝ) (A : L d) (g : Euc d) : L d := opSqrtInv (nMetric Dd α A g)

section Metric

variable {Dd α : ℝ} (hDd : 0 < Dd) (A : L d) (g : Euc d)

include hDd in
lemma nMetric_c_pos : 0 < 3 / Dd ^ 2 := by positivity

include hDd in
/-- `|q|² = ⟪M y, y⟫` at `y = M^{-1/2} q`. -/
lemma nRinv_form (q : Euc d) :
    ‖q‖ ^ 2 = 3 / Dd ^ 2 * ‖nRinv Dd α A g q‖ ^ 2 + ‖A (nRinv Dd α A g q)‖ ^ 2 / 27 +
      α ^ 2 * ⟪g, nRinv Dd α A g q⟫ ^ 2 := by
  rw [norm_sq_eq_opSqrtInv (nMetric_symm Dd α A g) (nMetric_c_pos hDd) (nMetric_pos Dd α A g) q, nRinv,
    nMetric_form]

lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (abs_le_of_sq_le_sq' h hb).2

include hDd in
/-- `|M^{-1/2} q| ≤ (D_d/√3) |q|`. -/
lemma norm_nRinv_le (q : Euc d) : ‖nRinv Dd α A g q‖ ≤ Dd / √3 * ‖q‖ := by
  have hf := nRinv_form hDd (α := α) A g q
  have h1 : 0 ≤ ‖A (nRinv Dd α A g q)‖ ^ 2 / 27 := by positivity
  have h2 : 0 ≤ α ^ 2 * ⟪g, nRinv Dd α A g q⟫ ^ 2 := by positivity
  have h3 : 3 / Dd ^ 2 * ‖nRinv Dd α A g q‖ ^ 2 ≤ ‖q‖ ^ 2 := by linarith
  refine le_of_sq_le_sq_nonneg (by positivity) ?_
  have hs : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  rw [mul_pow, div_pow, hs]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  have : ‖nRinv Dd α A g q‖ ^ 2 * 3 = Dd ^ 2 * (3 / Dd ^ 2 * ‖nRinv Dd α A g q‖ ^ 2) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

include hDd in
/-- `|A M^{-1/2} q| ≤ 27^{1/2} |q|`. -/
lemma norm_A_nRinv_le (q : Euc d) : ‖A (nRinv Dd α A g q)‖ ≤ √27 * ‖q‖ := by
  have hf := nRinv_form hDd (α := α) A g q
  have h1 : 0 ≤ 3 / Dd ^ 2 * ‖nRinv Dd α A g q‖ ^ 2 := by positivity
  have h2 : 0 ≤ α ^ 2 * ⟪g, nRinv Dd α A g q⟫ ^ 2 := by positivity
  refine le_of_sq_le_sq_nonneg (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

include hDd in
/-- `α |⟪g, M^{-1/2} q⟫| ≤ |q|`. -/
lemma abs_inner_nRinv_le (q : Euc d) : α * |⟪g, nRinv Dd α A g q⟫| ≤ ‖q‖ := by
  have hf := nRinv_form hDd (α := α) A g q
  have h1 : 0 ≤ 3 / Dd ^ 2 * ‖nRinv Dd α A g q‖ ^ 2 := by positivity
  have h2 : 0 ≤ ‖A (nRinv Dd α A g q)‖ ^ 2 / 27 := by positivity
  refine le_of_sq_le_sq_nonneg (norm_nonneg _) ?_
  rw [mul_pow, sq_abs]
  linarith

include hDd in
/-- `M^{-1/2} M^{1/2} = I`, and `|M^{1/2} v|² = ⟪M v, v⟫`. -/
lemma nRinv_sqrt (v : Euc d) : nRinv Dd α A g (opSqrt (nMetric Dd α A g) v) = v :=
  opSqrtInv_opSqrt (nMetric_symm Dd α A g) (nMetric_c_pos hDd) (nMetric_pos Dd α A g) v

lemma norm_sq_sqrt_nMetric (v : Euc d) :
    ‖opSqrt (nMetric Dd α A g) v‖ ^ 2 = 3 / Dd ^ 2 * ‖v‖ ^ 2 + ‖A v‖ ^ 2 / 27 + α ^ 2 * ⟪g, v⟫ ^ 2 := by
  have hnn : ∀ y, 0 ≤ ⟪nMetric Dd α A g y, y⟫ := fun y => by
    rw [nMetric_form]; positivity
  rw [opSqrt_norm_sq (nMetric_symm Dd α A g) hnn, nMetric_form]

end Metric

/-! ### The loss of the black box -/

/-- The loss of the black box: `φ(q) = (e(m + A y) - λ + α (τ₁ - ⟪g, y⟫)₊)/15` at `y = Rinv q`. -/
noncomputable def nPhi (e : Euc d → ℝ) (m : Euc d) (A : L d) (lam α τ1 : ℝ) (g : Euc d) (Rinv : L d)
    (q : Euc d) : ℝ :=
  1 / 15 * (e (m + A (Rinv q)) + (-lam + α * max (τ1 - ⟪g, Rinv q⟫) 0))

section Loss

variable {e : Euc d → ℝ} {m : Euc d} {A : L d} {lam α τ1 Dd : ℝ} {g : Euc d}

/-- (a) `φ` is convex. -/
lemma nPhi_convex (he : ConvexOn ℝ Set.univ e) (hα : 0 ≤ α) (Rinv : L d) :
    ConvexOn ℝ Set.univ (nPhi e m A lam α τ1 g Rinv) := by
  have h1 : ConvexOn ℝ Set.univ fun q : Euc d => e (m + A (Rinv q)) := by
    have h := (he.translate_right m).comp_linearMap ((A ∘L Rinv : L d) : Euc d →ₗ[ℝ] Euc d)
    exact ⟨convex_univ, fun x _ y _ a b ha hb hab => h.2 trivial trivial ha hb hab⟩
  have h2 : ConvexOn ℝ Set.univ fun q : Euc d => max (τ1 - ⟪g, Rinv q⟫) 0 := by
    have hl : ConvexOn ℝ Set.univ fun q : Euc d => τ1 - ⟪g, Rinv q⟫ := by
      have h := (LinearMap.convexOn ((-(innerSL ℝ g ∘L Rinv) : Euc d →L[ℝ] ℝ) : Euc d →ₗ[ℝ] ℝ)
        convex_univ).add_const τ1
      refine h.congr fun q _ => ?_
      show -(innerSL ℝ g (Rinv q)) + τ1 = τ1 - ⟪g, Rinv q⟫
      rw [innerSL_apply_apply]
      ring
    exact hl.sup (convexOn_const 0 convex_univ)
  have h3 := (h1.add ((h2.smul hα).add_const (-lam)))
  have h4 := h3.smul (by norm_num : (0 : ℝ) ≤ 1 / 15)
  refine h4.congr fun q _ => ?_
  simp only [nPhi, Pi.add_apply, smul_eq_mul]
  ring

/-- (a) `φ` is `14/15`-Lipschitz, so `1`-Lipschitz. -/
lemma nPhi_lip (hDd : 0 < Dd) (he : LipschitzWith (5 / 2) e) (hα : 0 ≤ α) (q₁ q₂ : Euc d) :
    |nPhi e m A lam α τ1 g (nRinv Dd α A g) q₁ - nPhi e m A lam α τ1 g (nRinv Dd α A g) q₂| ≤ ‖q₁ - q₂‖ := by
  set R := nRinv Dd α A g
  have hA : |e (m + A (R q₁)) - e (m + A (R q₂))| ≤ 5 / 2 * (√27 * ‖q₁ - q₂‖) := by
    have h := he.dist_le_mul (m + A (R q₁)) (m + A (R q₂))
    rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, ← map_sub] at h
    refine h.trans ?_
    have := norm_A_nRinv_le hDd (α := α) A g (q₁ - q₂)
    push_cast
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have hB : |α * max (τ1 - ⟪g, R q₁⟫) 0 - α * max (τ1 - ⟪g, R q₂⟫) 0| ≤ ‖q₁ - q₂‖ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hα]
    have h1 : |max (τ1 - ⟪g, R q₁⟫) 0 - max (τ1 - ⟪g, R q₂⟫) 0| ≤ |⟪g, R (q₁ - q₂)⟫| := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [map_sub, inner_sub_right]
      rw [show τ1 - ⟪g, R q₁⟫ - (τ1 - ⟪g, R q₂⟫) = -(⟪g, R q₁⟫ - ⟪g, R q₂⟫) by ring, abs_neg]
    exact (mul_le_mul_of_nonneg_left h1 hα).trans (abs_inner_nRinv_le hDd A g (q₁ - q₂))
  have h27 : √27 ≤ 5.2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hq := norm_nonneg (q₁ - q₂)
  unfold nPhi
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 15)]
  have e1 : e (m + A (R q₁)) + (-lam + α * max (τ1 - ⟪g, R q₁⟫) 0) -
      (e (m + A (R q₂)) + (-lam + α * max (τ1 - ⟪g, R q₂⟫) 0)) =
      (e (m + A (R q₁)) - e (m + A (R q₂))) + (α * max (τ1 - ⟪g, R q₁⟫) 0 - α * max (τ1 - ⟪g, R q₂⟫) 0) := by ring
  rw [e1]
  have h3 := abs_add_le (e (m + A (R q₁)) - e (m + A (R q₂)))
    (α * max (τ1 - ⟪g, R q₁⟫) 0 - α * max (τ1 - ⟪g, R q₂⟫) 0)
  have h4 : 5 / 2 * (√27 * ‖q₁ - q₂‖) ≤ 13 * ‖q₁ - q₂‖ := by nlinarith
  nlinarith

/-- (a) `φ ∈ LossB d`. -/
theorem nPhi_mem_lossB (hDd : 0 < Dd) (hc : ConvexOn ℝ Set.univ e) (he : LipschitzWith (5 / 2) e) (hα : 0 ≤ α) :
    nPhi e m A lam α τ1 g (nRinv Dd α A g) ∈ LossB d := by
  refine ⟨(nPhi_convex hc hα _).subset (Set.subset_univ _) (convex_closedBall 0 1), ?_⟩
  refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun q₁ q₂ => ?_)
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  exact nPhi_lip hDd he hα q₁ q₂

/-- (d) The comparator: `φ ≤ 0` at `M^{1/2} v''`, a point of the unit ball. -/
theorem nPhi_comparator (hDd : 0 < Dd) (hτ : 0 < τ1) {v : Euc d} (hv : ‖v‖ ≤ Dd / 3)
    (hAv : ‖A v‖ ≤ 3) (hlead : τ1 < ⟪g, v⟫) (hατ : (α * τ1) ^ 2 ≤ 1 / 3)
    (hval : e (m + A ((τ1 / ⟪g, v⟫) • v)) ≤ lam) :
    ∃ q ∈ closedBall (0 : Euc d) 1, nPhi e m A lam α τ1 g (nRinv Dd α A g) q ≤ 0 := by
  set t := τ1 / ⟪g, v⟫ with ht
  have hg0 : 0 < ⟪g, v⟫ := hτ.trans hlead
  have ht0 : 0 ≤ t := div_nonneg hτ.le hg0.le
  have ht1 : t ≤ 1 := (div_le_one hg0).2 hlead.le
  set v'' := t • v
  have hlead'' : ⟪g, v''⟫ = τ1 := by
    rw [real_inner_smul_right, ht, div_mul_cancel₀ _ hg0.ne']
  refine ⟨opSqrt (nMetric Dd α A g) v'', ?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine le_of_sq_le_sq_nonneg zero_le_one ?_
    rw [norm_sq_sqrt_nMetric, hlead'', one_pow]
    have h1 : ‖v''‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    have h2 : ‖A v''‖ ≤ 3 := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg ht0]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans hAv
    have h1' : 3 / Dd ^ 2 * ‖v''‖ ^ 2 ≤ 1 / 3 := by
      have hv' : ‖v''‖ ^ 2 ≤ (Dd / 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans hv) 2
      calc 3 / Dd ^ 2 * ‖v''‖ ^ 2 ≤ 3 / Dd ^ 2 * (Dd / 3) ^ 2 := mul_le_mul_of_nonneg_left hv' (by positivity)
        _ = 1 / 3 := by field_simp
    have h2' : ‖A v''‖ ^ 2 / 27 ≤ 1 / 3 := by
      have : ‖A v''‖ ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith
    have h3' : α ^ 2 * τ1 ^ 2 ≤ 1 / 3 := by rw [← mul_pow]; exact hατ
    linarith
  · unfold nPhi
    rw [nRinv_sqrt hDd, hlead'', sub_self, max_self, mul_zero, add_zero]
    have : e (m + A v'') ≤ lam := hval
    have h : e (m + A v'') + -lam ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) h

/-- (d) A point with `15 φ(q) ≤ η`, when `e ≥ f⋆` and `λ - f⋆ ≤ η`: its hinge is at most `2 η` and
`e - λ ≤ η` at its point. -/
theorem nPhi_accept {fs η : ℝ} (hlow : ∀ x, fs ≤ e x) (hlam : lam - fs ≤ η) (hα : 0 ≤ α) (Rinv : L d) {q : Euc d}
    (hq : 15 * nPhi e m A lam α τ1 g Rinv q ≤ η) :
    α * (τ1 - ⟪g, Rinv q⟫) ≤ 2 * η ∧ e (m + A (Rinv q)) - lam ≤ η := by
  unfold nPhi at hq
  have hlo := hlow (m + A (Rinv q))
  have hmax : τ1 - ⟪g, Rinv q⟫ ≤ max (τ1 - ⟪g, Rinv q⟫) 0 := le_max_left _ _
  have hmax0 : 0 ≤ max (τ1 - ⟪g, Rinv q⟫) 0 := le_max_right _ _
  have h1 : α * (τ1 - ⟪g, Rinv q⟫) ≤ α * max (τ1 - ⟪g, Rinv q⟫) 0 := mul_le_mul_of_nonneg_left hmax hα
  have h2 : 0 ≤ α * max (τ1 - ⟪g, Rinv q⟫) 0 := mul_nonneg hα hmax0
  constructor <;> linarith

/-- (e) The bill of a play: `e(m + A y) - f⋆ ≤ 15 (φ(q) - φ(q₀)) + 15 φ(0) + λ - f⋆` whenever `φ(q₀) ≤ φ(0)`. -/
theorem nPhi_bill (hα : 0 ≤ α) (Rinv : L d) {fs : ℝ} (q q₀ : Euc d)
    (h0 : nPhi e m A lam α τ1 g Rinv q₀ ≤ nPhi e m A lam α τ1 g Rinv 0) :
    e (m + A (Rinv q)) - fs ≤
      15 * (nPhi e m A lam α τ1 g Rinv q - nPhi e m A lam α τ1 g Rinv q₀) + 15 * nPhi e m A lam α τ1 g Rinv 0 +
        (lam - fs) := by
  have hmax0 : 0 ≤ max (τ1 - ⟪g, Rinv q⟫) 0 := le_max_right _ _
  have h2 : 0 ≤ α * max (τ1 - ⟪g, Rinv q⟫) 0 := mul_nonneg hα hmax0
  have e1 : 15 * nPhi e m A lam α τ1 g Rinv q = e (m + A (Rinv q)) - lam + α * max (τ1 - ⟪g, Rinv q⟫) 0 := by
    unfold nPhi; ring
  linarith

/-- `15 φ(0) = e(m) - λ + α τ₁` for `τ₁ ≥ 0`. -/
lemma nPhi_zero (hτ : 0 ≤ τ1) (Rinv : L d) : 15 * nPhi e m A lam α τ1 g Rinv 0 = e m - lam + α * τ1 := by
  unfold nPhi
  rw [map_zero, map_zero, add_zero, inner_zero_right, sub_zero, max_eq_left hτ]
  ring

end Loss

/-! ### Measurability in the frame and the direction -/

lemma continuous_nMetric (Dd α : ℝ) :
    Continuous fun p : L d × Euc d => nMetric Dd α p.1 p.2 := by
  have hadj : Continuous fun A : L d => ContinuousLinearMap.adjoint A :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Euc d) (F := Euc d)).continuous
  have hc : Continuous fun p : L d × Euc d => ContinuousLinearMap.adjoint p.1 ∘L p.1 :=
    (hadj.comp continuous_fst).clm_comp continuous_fst
  have hr : Continuous fun p : L d × Euc d => rankOne p.2 := continuous_rankOne.comp continuous_snd
  show Continuous fun p : L d × Euc d => (3 / Dd ^ 2) • ContinuousLinearMap.id ℝ (Euc d) +
    (1 / 27 : ℝ) • (ContinuousLinearMap.adjoint p.1 ∘L p.1) + α ^ 2 • rankOne p.2
  have h := ((continuous_const : Continuous fun _ : L d × Euc d => (3 / Dd ^ 2) • ContinuousLinearMap.id ℝ (Euc d)).add
    (hc.const_smul (1 / 27 : ℝ))).add (hr.const_smul (α ^ 2))
  exact h

/-- `((A, g), q) ↦ M(A, g)^{-1/2} q`, jointly measurable. -/
lemma measurable_nRinv_apply (Dd α : ℝ) :
    Measurable fun p : (L d × Euc d) × Euc d => nRinv Dd α p.1.1 p.1.2 p.2 := by
  have h := measurable_opSqrtInv_apply (continuous_nMetric (d := d) Dd α).measurable
  exact h

end BcoDim.Oct30.Count
