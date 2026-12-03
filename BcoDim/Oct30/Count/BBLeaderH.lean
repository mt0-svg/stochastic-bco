/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.HingeFrame

@[expose] public section

/-!
# Lemma 7.6 of the paper: the metric `M'` and the loss `φ'` of the black box

The deterministic part of Lemma 7.6 of the paper: steps (a), (d) and the bounds of (e) on one path.
In the squeezed coordinates `y'` of Lemma 7.4 of the paper the loss is
`Ψ(y) = c_E e₂(w⋆ + A y) + α (τ_h - ⟪g̃, y⟫)₊` (`hingeψ` of the loss `y ↦ c_E e₂(w⋆ + A y)` and the direction `g̃`),
with `e₂` convex and `5/2`-Lipschitz, `α = 320 κ₂`, `τ_h = 0.95 τ₁`, `τ₁ = 3G/80`. For a direction `g'` of the
octave, `α' = 320 κ₃`, `τ₁' = 3G'/80`, `a = 2.1` and a depth `D`, the metric is
`M' = I/(4D²) + AᵀA/(4a²) + α'² g'g'ᵀ + 4 α² g̃g̃ᵀ` (`bbForm`, its quadratic form), and the black box plays
`φ'(q) = c_φ⁻¹ (Ψ(y) - λ' + α' (τ₁' - ⟪g', y⟫)₊)` at `y = M'^{-1/2} q` (`bbPhi`), `c_φ = 5 c_E a + 3/2` (`bbC`).
The map `M'^{-1/2}` enters only through `|q|² = ⟪y, M' y⟫` (`BBHyp.form`); a measurable square root of
a positive definite operator on `ℝ^d` supplies it.

* (a) `bbPhi_convex`, `bbPhi_lip`: `φ'` is convex and `1`-Lipschitz; `norm_Rinv_le`: `|M'^{-1/2} q| ≤ 2D |q|`.
* (d) `bbPhi_neg`: if `v` has `|v| ≤ D`, `|A v| ≤ a`, first lead `⟪g̃, v⟫ ∈ [0, τ₁]`, `Ψ(0), Ψ(v) < λ'` and second lead
  `⟪g', v⟫ > τ₁'`, and `κ₃ G' ≤ 1/24`, `κ₂ G ≤ 1/48`, then `φ' < 0` at a point of the unit ball (the point
  `M'^{1/2} v''`, `v'' = (τ₁'/⟪g', v⟫) v`).
* (d) `bbPhi_accept`: a point with `c_φ φ'(q) ≤ κ₃ G'/20`, when `Ψ ≥ f⋆ ≥ λ' - κ₃ G'/20`, has lead above
  `τ₁' - G'/3200` and `Ψ ≤ λ' + κ₃ G'/20`: it passes the discard and the value test.
* (e) `bbPsi_sub_le`: a play at `y = M'^{-1/2} q` is billed `Ψ(y) - f⋆ ≤ c_φ (φ'(q) - φ'(0)) + 12 κ₃ G' + (λ' - f⋆)`.
-/

open MeasureTheory Real Set
open scoped RealInnerProductSpace

namespace BcoDim.Oct30.Count

/-! ### The metric and the loss of the black box -/

section BB

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `c_φ = 5 c_E a + 3/2` at `a = 2.1`. -/
noncomputable def bbC (cE : ℝ) : ℝ := 5 * cE * 2.1 + 3 / 2

/-- The quadratic form of `M' = I/(4D²) + AᵀA/(4a²) + α'² g'g'ᵀ + 4 α² g̃g̃ᵀ`, `a = 2.1`, `α' = 320 κ₃`,
`α = 320 κ₂`. -/
noncomputable def bbForm (D : ℝ) (A : E →L[ℝ] E) (κ₂ κ₃ : ℝ) (g' gt y : E) : ℝ :=
  ‖y‖ ^ 2 / (4 * D ^ 2) + ‖A y‖ ^ 2 / (4 * 2.1 ^ 2) + (320 * κ₃) ^ 2 * ⟪g', y⟫ ^ 2 +
    4 * (320 * κ₂) ^ 2 * ⟪gt, y⟫ ^ 2

/-- The loss of Lemma 7.6 of the paper in the squeezed coordinates,
`Ψ(y) = c_E e₂(w⋆ + A y) + α (τ_h - ⟪g̃, y⟫)₊`. -/
noncomputable def bbPsi (e2 : E → ℝ) (cE : ℝ) (wS : E) (A : E →L[ℝ] E) (κ₂ G : ℝ) (gt : E) : E → ℝ :=
  hingeψ (fun y => cE * e2 (wS + A y)) κ₂ G gt

/-- The loss the black box plays, `φ'(q) = c_φ⁻¹ (Ψ(y) - λ' + α' (τ₁' - ⟪g', y⟫)₊)` at `y = R⁻¹ q`. -/
noncomputable def bbPhi (Ψ : E → ℝ) (cE lam κ₃ G' : ℝ) (g' : E) (Rinv : E →L[ℝ] E) (q : E) : ℝ :=
  (Ψ (Rinv q) - lam + 320 * κ₃ * max (3 * G' / 80 - ⟪g', Rinv q⟫) 0) / bbC cE

/-- The setting of Lemma 7.6 of the paper on one path: `e₂` convex and `5/2`-Lipschitz, `c_E > 0`, and a linear
map `R⁻¹` with `|q|² = ⟪R⁻¹ q, M' R⁻¹ q⟫`. -/
structure BBHyp (e2 : E → ℝ) (cE : ℝ) (A : E →L[ℝ] E) (κ₂ κ₃ D : ℝ) (g' gt : E) (Rinv : E →L[ℝ] E) : Prop where
  e2_convex : ConvexOn ℝ univ e2
  e2_lip : ∀ x y, |e2 x - e2 y| ≤ 5 / 2 * ‖x - y‖
  cE_pos : 0 < cE
  κ₂_nonneg : 0 ≤ κ₂
  κ₃_pos : 0 < κ₃
  D_pos : 0 < D
  form : ∀ q, bbForm D A κ₂ κ₃ g' gt (Rinv q) = ‖q‖ ^ 2

variable {e2 : E → ℝ} {cE : ℝ} {A : E →L[ℝ] E} {κ₂ κ₃ D : ℝ} {g' gt : E} {Rinv : E →L[ℝ] E}

lemma bbC_pos {cE : ℝ} (hc : 0 < cE) : 0 < bbC cE := by unfold bbC; positivity

omit [InnerProductSpace ℝ E] in
lemma le_of_sq_le_norm_sq {x : ℝ} {q : E} (hx : 0 ≤ x) (h : x ^ 2 ≤ ‖q‖ ^ 2) : x ≤ ‖q‖ :=
  (pow_le_pow_iff_left₀ hx (norm_nonneg q) two_ne_zero).1 h

namespace BBHyp

variable (H : BBHyp e2 cE A κ₂ κ₃ D g' gt Rinv)
include H

/-- `|R⁻¹ q| ≤ 2D |q|`. -/
lemma norm_Rinv_le (q : E) : ‖Rinv q‖ ≤ 2 * D * ‖q‖ := by
  have hD := H.D_pos
  have h := H.form q
  unfold bbForm at h
  have h1 : ‖Rinv q‖ ^ 2 / (4 * D ^ 2) ≤ ‖q‖ ^ 2 := by
    rw [← h]
    nlinarith [sq_nonneg ⟪g', Rinv q⟫, sq_nonneg ⟪gt, Rinv q⟫, sq_nonneg (320 * κ₃), sq_nonneg (320 * κ₂),
      div_nonneg (sq_nonneg ‖A (Rinv q)‖) (by norm_num : (0 : ℝ) ≤ 4 * 2.1 ^ 2)]
  rw [div_le_iff₀ (by positivity)] at h1
  have : ‖Rinv q‖ ^ 2 ≤ (2 * D * ‖q‖) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this

/-- `|A R⁻¹ q| ≤ 2a |q|`. -/
lemma norm_A_Rinv_le (q : E) : ‖A (Rinv q)‖ ≤ 2 * 2.1 * ‖q‖ := by
  have h := H.form q
  unfold bbForm at h
  have h1 : ‖A (Rinv q)‖ ^ 2 / (4 * 2.1 ^ 2) ≤ ‖q‖ ^ 2 := by
    rw [← h]
    nlinarith [sq_nonneg ⟪g', Rinv q⟫, sq_nonneg ⟪gt, Rinv q⟫, sq_nonneg (320 * κ₃), sq_nonneg (320 * κ₂),
      div_nonneg (sq_nonneg ‖Rinv q‖) (by positivity : (0 : ℝ) ≤ 4 * D ^ 2)]
  rw [div_le_iff₀ (by norm_num)] at h1
  have : ‖A (Rinv q)‖ ^ 2 ≤ (2 * 2.1 * ‖q‖) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this

/-- `α' |⟪g', R⁻¹ q⟫| ≤ |q|`. -/
lemma abs_inner_g'_le (q : E) : 320 * κ₃ * |⟪g', Rinv q⟫| ≤ ‖q‖ := by
  have h := H.form q
  unfold bbForm at h
  refine le_of_sq_le_norm_sq (by have := H.κ₃_pos; positivity) ?_
  rw [mul_pow, sq_abs, ← h]
  nlinarith [sq_nonneg ⟪gt, Rinv q⟫, sq_nonneg (320 * κ₂),
    div_nonneg (sq_nonneg ‖Rinv q‖) (by have := H.D_pos; positivity : (0 : ℝ) ≤ 4 * D ^ 2),
    div_nonneg (sq_nonneg ‖A (Rinv q)‖) (by norm_num : (0 : ℝ) ≤ 4 * 2.1 ^ 2)]

/-- `2 α |⟪g̃, R⁻¹ q⟫| ≤ |q|`. -/
lemma abs_inner_gt_le (q : E) : 2 * (320 * κ₂) * |⟪gt, Rinv q⟫| ≤ ‖q‖ := by
  have h := H.form q
  unfold bbForm at h
  refine le_of_sq_le_norm_sq (by have := H.κ₂_nonneg; positivity) ?_
  rw [mul_pow, mul_pow, sq_abs, ← h]
  nlinarith [sq_nonneg ⟪g', Rinv q⟫, sq_nonneg (320 * κ₃),
    div_nonneg (sq_nonneg ‖Rinv q‖) (by have := H.D_pos; positivity : (0 : ℝ) ≤ 4 * D ^ 2),
    div_nonneg (sq_nonneg ‖A (Rinv q)‖) (by norm_num : (0 : ℝ) ≤ 4 * 2.1 ^ 2)]

/-- `Ψ` is convex. -/
lemma bbPsi_convex (wS : E) (G : ℝ) : ConvexOn ℝ univ (bbPsi e2 cE wS A κ₂ G gt) := by
  have hF : ConvexOn ℝ univ (fun y => cE * e2 (wS + A y)) := by
    have h1 : ConvexOn ℝ univ (fun y => e2 (wS + A y)) := by
      have := H.e2_convex.comp_affineMap ((A : E →ₗ[ℝ] E).toAffineMap + AffineMap.const ℝ E wS)
      refine (this.subset (subset_univ _) convex_univ).congr fun y _ => ?_
      simp [add_comm]
    have := h1.smul H.cE_pos.le
    exact this.congr fun y _ => by simp [smul_eq_mul]
  exact hingeψ_convex hF H.κ₂_nonneg G gt

/-- **(a)** `φ'` is convex. -/
lemma bbPhi_convex (wS : E) (G lam G' : ℝ) :
    ConvexOn ℝ univ (bbPhi (bbPsi e2 cE wS A κ₂ G gt) cE lam κ₃ G' g' Rinv) := by
  have hc := bbC_pos H.cE_pos
  have h1 := (H.bbPsi_convex wS G).comp_linearMap (Rinv : E →ₗ[ℝ] E)
  have h2 := (convexOn_hinge g' (3 * G' / 80)).comp_linearMap (Rinv : E →ₗ[ℝ] E)
  have h3 := (h1.add (h2.smul (by have := H.κ₃_pos; positivity : (0 : ℝ) ≤ 320 * κ₃))).add_const (-lam)
  have h4 := h3.smul (inv_nonneg.2 hc.le)
  refine (h4.subset (subset_univ _) convex_univ).congr fun q _ => ?_
  simp only [bbPhi, Function.comp_apply, Pi.add_apply, smul_eq_mul, ContinuousLinearMap.coe_coe]
  rw [div_eq_inv_mul]
  ring

/-- **(a)** `φ'` is `1`-Lipschitz. -/
lemma bbPhi_lip (wS : E) (G lam G' : ℝ) (q₁ q₂ : E) :
    |bbPhi (bbPsi e2 cE wS A κ₂ G gt) cE lam κ₃ G' g' Rinv q₁ -
        bbPhi (bbPsi e2 cE wS A κ₂ G gt) cE lam κ₃ G' g' Rinv q₂| ≤ ‖q₁ - q₂‖ := by
  have hc := bbC_pos H.cE_pos
  have hcE := H.cE_pos
  have hκ₂ := H.κ₂_nonneg
  have hκ₃ := H.κ₃_pos
  unfold bbPhi
  rw [← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  set y₁ := Rinv q₁
  set y₂ := Rinv q₂
  have hy : y₁ - y₂ = Rinv (q₁ - q₂) := (map_sub Rinv q₁ q₂).symm
  -- the three parts
  have hE : |cE * e2 (wS + A y₁) - cE * e2 (wS + A y₂)| ≤ 5 * cE * 2.1 * ‖q₁ - q₂‖ := by
    rw [← mul_sub, abs_mul, abs_of_pos hcE]
    have h1 := H.e2_lip (wS + A y₁) (wS + A y₂)
    rw [add_sub_add_left_eq_sub, ← map_sub, hy] at h1
    have h2 := H.norm_A_Rinv_le (q₁ - q₂)
    have h3 : |e2 (wS + A y₁) - e2 (wS + A y₂)| ≤ 5 * 2.1 * ‖q₁ - q₂‖ := by nlinarith
    calc cE * |e2 (wS + A y₁) - e2 (wS + A y₂)| ≤ cE * (5 * 2.1 * ‖q₁ - q₂‖) :=
          mul_le_mul_of_nonneg_left h3 hcE.le
      _ = 5 * cE * 2.1 * ‖q₁ - q₂‖ := by ring
  have hH1 : |320 * κ₂ * max (0.95 * (3 * G / 80) - ⟪gt, y₁⟫) 0 -
      320 * κ₂ * max (0.95 * (3 * G / 80) - ⟪gt, y₂⟫) 0| ≤ ‖q₁ - q₂‖ / 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 320 * κ₂)]
    have h1 : |max (0.95 * (3 * G / 80) - ⟪gt, y₁⟫) 0 - max (0.95 * (3 * G / 80) - ⟪gt, y₂⟫) 0| ≤
        |⟪gt, Rinv (q₁ - q₂)⟫| := by
      refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
      rw [← hy, inner_sub_right, ← abs_neg]
      ring_nf
    have h2 := H.abs_inner_gt_le (q₁ - q₂)
    nlinarith [abs_nonneg ⟪gt, Rinv (q₁ - q₂)⟫,
      mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 320 * κ₂)]
  have hH2 : |320 * κ₃ * max (3 * G' / 80 - ⟪g', y₁⟫) 0 - 320 * κ₃ * max (3 * G' / 80 - ⟪g', y₂⟫) 0| ≤
      ‖q₁ - q₂‖ := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 320 * κ₃)]
    have h1 : |max (3 * G' / 80 - ⟪g', y₁⟫) 0 - max (3 * G' / 80 - ⟪g', y₂⟫) 0| ≤ |⟪g', Rinv (q₁ - q₂)⟫| := by
      refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
      rw [← hy, inner_sub_right, ← abs_neg]
      ring_nf
    have h2 := H.abs_inner_g'_le (q₁ - q₂)
    nlinarith [abs_nonneg ⟪g', Rinv (q₁ - q₂)⟫,
      mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 320 * κ₃)]
  simp only [bbPsi, hingeψ]
  rw [abs_le] at hE hH1 hH2 ⊢
  unfold bbC
  constructor <;> linarith [hE.1, hE.2, hH1.1, hH1.2, hH2.1, hH2.2]

/-- **(e)** The bill of a play: `Ψ(R⁻¹ q) - f⋆ ≤ c_φ (φ'(q) - φ'(0)) + 12 κ₃ G' + (λ' - f⋆)` when `Ψ(0) < λ'`. -/
lemma bbPsi_sub_le (wS : E) {G lam G' fs : ℝ} (hG' : 0 ≤ G') (hΨ0 : bbPsi e2 cE wS A κ₂ G gt 0 < lam) (q : E) :
    bbPsi e2 cE wS A κ₂ G gt (Rinv q) - fs ≤
      bbC cE * (bbPhi (bbPsi e2 cE wS A κ₂ G gt) cE lam κ₃ G' g' Rinv q -
        bbPhi (bbPsi e2 cE wS A κ₂ G gt) cE lam κ₃ G' g' Rinv 0) + 12 * κ₃ * G' + (lam - fs) := by
  have hc := bbC_pos H.cE_pos
  have hκ₃ := H.κ₃_pos
  unfold bbPhi
  rw [map_zero, inner_zero_right, sub_zero, mul_sub, mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne',
    max_eq_left (by positivity : (0 : ℝ) ≤ 3 * G' / 80)]
  have h1 : 0 ≤ 320 * κ₃ * max (3 * G' / 80 - ⟪g', Rinv q⟫) 0 := mul_nonneg (by positivity) (le_max_right _ _)
  nlinarith

/-- **(d)** The acceptance of a good repetition: if `c_φ φ'(q) ≤ κ₃ G'/20` and `Ψ ≥ f⋆ ≥ λ' - κ₃ G'/20`, the point
`y = R⁻¹ q` has lead `⟪g', y⟫ ≥ τ₁' - G'/3200` and `Ψ(y) ≤ λ' + κ₃ G'/20`. -/
lemma bbPhi_accept (Ψ : E → ℝ) {lam G' fs : ℝ} (hlow : ∀ y, fs ≤ Ψ y) (hlam : lam ≤ fs + κ₃ * G' / 20) {q : E}
    (hq : bbC cE * bbPhi Ψ cE lam κ₃ G' g' Rinv q ≤ κ₃ * G' / 20) :
    3 * G' / 80 - G' / 3200 ≤ ⟪g', Rinv q⟫ ∧ Ψ (Rinv q) ≤ lam + κ₃ * G' / 20 := by
  have hc := bbC_pos H.cE_pos
  have hκ₃ := H.κ₃_pos
  unfold bbPhi at hq
  rw [mul_div_cancel₀ _ hc.ne'] at hq
  have hl := hlow (Rinv q)
  have hm := le_max_left (3 * G' / 80 - ⟪g', Rinv q⟫) 0
  have hm0 := le_max_right (3 * G' / 80 - ⟪g', Rinv q⟫) 0
  have h1 : 320 * κ₃ * max (3 * G' / 80 - ⟪g', Rinv q⟫) 0 ≤ κ₃ * G' / 10 := by linarith
  have h2 : 320 * κ₃ * (3 * G' / 80 - ⟪g', Rinv q⟫) ≤ 320 * κ₃ * (G' / 3200) := by
    nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 320 * κ₃)]
  have h3 := le_of_mul_le_mul_left h2 (by positivity : (0 : ℝ) < 320 * κ₃)
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 320 * κ₃) hm0]

end BBHyp

end BB

section BBNeg

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {e2 : E → ℝ} {cE : ℝ} {A : E →L[ℝ] E} {κ₂ κ₃ D : ℝ} {g' gt : E} {Rinv : E →L[ℝ] E}

/-- `R⁻¹` is onto: it is injective, since `|q|² = ⟪R⁻¹ q, M' R⁻¹ q⟫`. -/
lemma BBHyp.surjective (H : BBHyp e2 cE A κ₂ κ₃ D g' gt Rinv) : Function.Surjective Rinv := by
  have hinj : Function.Injective (Rinv : E →ₗ[ℝ] E) := by
    intro x y hxy
    have h := H.form (x - y)
    have : Rinv (x - y) = 0 := by rw [map_sub]; exact sub_eq_zero.2 hxy
    rw [this] at h
    simp only [bbForm, norm_zero, map_zero, inner_zero_right] at h
    have h3 : ‖x - y‖ ^ 2 = 0 := by rw [← h]; norm_num
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
  exact LinearMap.injective_iff_surjective.1 hinj

/-- **(d)** The comparator in the unit ball of `M'`: if `|v| ≤ D`, `|A v| ≤ a`, `⟪g̃, v⟫ ∈ [0, τ₁]`, `Ψ(0), Ψ(v) < λ'`,
`⟪g', v⟫ > τ₁'`, `κ₃ G' ≤ 1/24` and `κ₂ G ≤ 1/48`, then `φ'(q) < 0` at a point `q` of the unit ball. -/
theorem BBHyp.bbPhi_neg (H : BBHyp e2 cE A κ₂ κ₃ D g' gt Rinv) (wS : E) {G G' lam : ℝ} {v : E} (hG' : 0 < G')
    (hv : ‖v‖ ≤ D) (hAv : ‖A v‖ ≤ 2.1) (hl0 : 0 ≤ ⟪gt, v⟫) (hl1 : ⟪gt, v⟫ ≤ 3 * G / 80)
    (hΨ0 : bbPsi e2 cE wS A κ₂ G gt 0 < lam) (hΨv : bbPsi e2 cE wS A κ₂ G gt v < lam)
    (hlead : 3 * G' / 80 < ⟪g', v⟫) (hk3 : κ₃ * G' ≤ 1 / 24) (hk2 : κ₂ * G ≤ 1 / 48) :
    ∃ q : E, ‖q‖ ≤ 1 ∧ bbPhi (bbPsi e2 cE wS A κ₂ G gt) cE lam κ₃ G' g' Rinv q < 0 := by
  have hD := H.D_pos
  have hκ₂ := H.κ₂_nonneg
  have hκ₃ := H.κ₃_pos
  have hc := bbC_pos H.cE_pos
  have hτ : 0 < 3 * G' / 80 := by positivity
  have hgv : 0 < ⟪g', v⟫ := hτ.trans hlead
  set t := 3 * G' / 80 / ⟪g', v⟫ with ht
  have ht0 : 0 < t := div_pos hτ hgv
  have ht1 : t ≤ 1 := (div_le_one hgv).2 hlead.le
  have htg : t * ⟪g', v⟫ = 3 * G' / 80 := by rw [ht]; field_simp
  obtain ⟨q, hq⟩ := H.surjective (t • v)
  refine ⟨q, ?_, ?_⟩
  · -- `|q|² = form(t v) ≤ 1/4 + 1/4 + 1/4 + 1/4`
    have h := H.form q
    rw [hq] at h
    unfold bbForm at h
    rw [norm_smul, map_smul, norm_smul, real_inner_smul_right, real_inner_smul_right, Real.norm_of_nonneg ht0.le,
      htg] at h
    have hG : 0 ≤ G := by
      have := hl0.trans hl1
      linarith
    have e1 : (t * ‖v‖) ^ 2 / (4 * D ^ 2) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : t * ‖v‖ ≤ D := by nlinarith [norm_nonneg v]
      nlinarith [mul_nonneg ht0.le (norm_nonneg v)]
    have e2' : (t * ‖A v‖) ^ 2 / (4 * 2.1 ^ 2) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by norm_num)]
      have : t * ‖A v‖ ≤ 2.1 := by nlinarith [norm_nonneg (A v)]
      nlinarith [mul_nonneg ht0.le (norm_nonneg (A v))]
    have e3 : (320 * κ₃) ^ 2 * (3 * G' / 80) ^ 2 ≤ 1 / 4 := by
      have : 320 * κ₃ * (3 * G' / 80) ≤ 1 / 2 := by nlinarith
      nlinarith [mul_pos (by positivity : (0 : ℝ) < 320 * κ₃) hτ]
    have e4 : 4 * (320 * κ₂) ^ 2 * (t * ⟪gt, v⟫) ^ 2 ≤ 1 / 4 := by
      have h1 : t * ⟪gt, v⟫ ≤ 3 * G / 80 := by nlinarith
      have h2 : 0 ≤ t * ⟪gt, v⟫ := mul_nonneg ht0.le hl0
      have h3 : 320 * κ₂ * (t * ⟪gt, v⟫) ≤ 1 / 4 := by nlinarith
      have h4 : 0 ≤ 320 * κ₂ * (t * ⟪gt, v⟫) := by positivity
      nlinarith
    have : ‖q‖ ^ 2 ≤ 1 ^ 2 := by rw [← h]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg q) zero_le_one two_ne_zero).1 this
  · -- `Ψ(t v) ≤ t Ψ(v) + (1 - t) Ψ(0) < λ'` and the second hinge vanishes
    have hconv := (H.bbPsi_convex wS G).2 (mem_univ v) (mem_univ (0 : E)) ht0.le (by linarith : (0 : ℝ) ≤ 1 - t)
      (by ring)
    rw [smul_zero, add_zero] at hconv
    simp only [smul_eq_mul] at hconv
    have hΨt : bbPsi e2 cE wS A κ₂ G gt (t • v) < lam := by nlinarith
    unfold bbPhi
    rw [hq, real_inner_smul_right, htg, sub_self, max_self, mul_zero, add_zero]
    exact div_neg_of_neg_of_pos (by linarith) hc

end BBNeg

end BcoDim.Oct30.Count
