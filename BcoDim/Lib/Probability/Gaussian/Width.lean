/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Gaussian.WidthSpec
public import BcoDim.Lib.Probability.Gaussian.WidthBasic
public import BcoDim.Lib.Probability.Gaussian.HalfNormal

/-!
# The Gaussian width of a hull with a point, and at a wider cut

* Adding a point `p` to a bounded set `K` holding `o` raises the Gaussian width of the convex
  hull by at most `|p - o|/(2π)^{1/2}`: the support function of the hull is at most
  `max (h_K, ⟪p, ·⟫) ≤ h_K + (⟪p - o, ·⟫)₊`, and the mean of the positive part of a Gaussian
  linear form `⟪v, ·⟫` is `|v|/(2π)^{1/2}`.
* A set inside the sublevel set `{e ≤ ℓ₀}` of a convex `e` cut at radius `R'` about `m₀` is
  mapped by the homothety of centre `m₀` and ratio `D₁/R'` into the sublevel set at the level
  `f⋆ + Δ + (D₁/R')(ℓ₀ - f⋆)` cut at radius `D₁`, by convexity; the homothety multiplies the
  width by `D₁/R'`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- Adding a point `p` to a bounded set `K` holding `o` raises the Gaussian width of the convex
hull by at most `|p - o|/(2π)^{1/2}`. -/
theorem gaussianWidth_convexHull_insert_le : HullWidthSpec := by
  intro E _ _ _ _ _ K o p ho hK
  have hH : Bornology.IsBounded (convexHull ℝ (insert p K)) :=
    isBounded_convexHull.2 (hK.insert p)
  have hpt : ∀ ξ, supportFn (convexHull ℝ (insert p K)) ξ ≤
      supportFn K ξ + max 0 ⟪p - o, ξ⟫ := by
    intro ξ
    refine (supportFn_convexHull_insert_le hK p ξ).trans (max_le ?_ ?_)
    · linarith [le_max_left 0 ⟪p - o, ξ⟫]
    · have h1 := inner_le_supportFn hK ho ξ
      have h2 : ⟪p, ξ⟫ = ⟪o, ξ⟫ + ⟪p - o, ξ⟫ := by rw [inner_sub_left]; ring
      linarith [le_max_right 0 ⟪p - o, ξ⟫]
  have hint1 : Integrable (supportFn (convexHull ℝ (insert p K))) (stdGaussian E) :=
    integrable_supportFn hH
  have hint2 : Integrable (supportFn K) (stdGaussian E) := integrable_supportFn hK
  have hint3 : Integrable (fun ξ => max 0 ⟪p - o, ξ⟫) (stdGaussian E) :=
    integrable_max_zero_inner_stdGaussian (p - o)
  have hint4 : Integrable (fun ξ => supportFn K ξ + max 0 ⟪p - o, ξ⟫) (stdGaussian E) :=
    hint2.add hint3
  unfold gaussianWidth
  calc ∫ ξ, supportFn (convexHull ℝ (insert p K)) ξ ∂stdGaussian E
      ≤ ∫ ξ, (supportFn K ξ + max 0 ⟪p - o, ξ⟫) ∂stdGaussian E := integral_mono hint1 hint4 hpt
    _ = ∫ ξ, supportFn K ξ ∂stdGaussian E + ∫ ξ, max 0 ⟪p - o, ξ⟫ ∂stdGaussian E :=
        integral_add hint2 hint3
    _ = ∫ ξ, supportFn K ξ ∂stdGaussian E + ‖p - o‖ / Real.sqrt (2 * Real.pi) := by
        rw [integral_max_zero_inner_stdGaussian]

/-- The width at a wider cut, by the homothety of ratio `D₁/R'` about `m₀`. -/
theorem gaussianWidth_le_of_dilate : DilateWidthSpec := by
  intro E _ _ _ _ _ e m₀ D₁ R' ℓ₀ fstar Δ wbar K he hD₁ hDR hfs hm₀ hw hK
  have hR' : 0 < R' := lt_of_lt_of_le hD₁ hDR
  set c := D₁ / R' with hc
  have hc0 : 0 < c := div_pos hD₁ hR'
  have hc1 : c ≤ 1 := (div_le_one hR').2 hDR
  have hΔ : 0 ≤ Δ := by have := hfs m₀; linarith
  set ℓs := fstar + Δ + c * (ℓ₀ - fstar) with hℓs
  have hKb : Bornology.IsBounded K :=
    (Metric.isBounded_closedBall (x := m₀) (r := R')).subset (hK.trans Set.inter_subset_right)
  have hsub : (fun x => m₀ + c • (x - m₀)) '' K ⊆
      {x | e x ≤ ℓs} ∩ Metric.closedBall m₀ D₁ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hex, hxb⟩ := hK hx
    refine ⟨?_, ?_⟩
    · have hex' : e x ≤ ℓ₀ := hex
      have hpt : m₀ + c • (x - m₀) = (1 - c) • m₀ + c • x := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have hconv := he.2 (Set.mem_univ m₀) (Set.mem_univ x) (sub_nonneg.2 hc1) hc0.le
        (by ring)
      rw [smul_eq_mul, smul_eq_mul] at hconv
      have h1 : (1 - c) * e m₀ ≤ (1 - c) * (fstar + Δ) :=
        mul_le_mul_of_nonneg_left hm₀ (sub_nonneg.2 hc1)
      have h2 : c * e x ≤ c * ℓ₀ := mul_le_mul_of_nonneg_left hex' hc0.le
      have h3 : (1 - c) * (fstar + Δ) + c * ℓ₀ = ℓs - c * Δ := by rw [hℓs]; ring
      have h4 : 0 ≤ c * Δ := mul_nonneg hc0.le hΔ
      show e (m₀ + c • (x - m₀)) ≤ ℓs
      rw [hpt]
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm] at hxb ⊢
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc0]
      calc c * ‖x - m₀‖ ≤ c * R' := mul_le_mul_of_nonneg_left hxb hc0.le
        _ = D₁ := by rw [hc]; field_simp
  have hB : Bornology.IsBounded ({x | e x ≤ ℓs} ∩ Metric.closedBall m₀ D₁) :=
    (Metric.isBounded_closedBall (x := m₀) (r := D₁)).subset Set.inter_subset_right
  have h1 := gaussianWidth_mono hB hsub
  rw [gaussianWidth_homothety hKb hc0 m₀] at h1
  have h2 := hw ℓs
  have h3 : gaussianWidth K (stdGaussian E) ≤ wbar ℓs / c := by
    rw [le_div_iff₀ hc0]; linarith
  calc gaussianWidth K (stdGaussian E) ≤ wbar ℓs / c := h3
    _ = R' / D₁ * wbar ℓs := by rw [hc]; field_simp

end BcoDim.Lib
