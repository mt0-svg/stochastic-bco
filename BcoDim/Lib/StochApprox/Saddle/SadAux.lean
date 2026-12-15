/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Saddle.SpecSad
public import BcoDim.Lib.Convex.Persp.Lead
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The saddle function of the perspective problem: proofs of the distance, convexity and concavity statements

The three closed statements of `BcoDim.Lib.StochApprox.Saddle.SpecSad` that concern the saddle function (7):

* `sad_dist` (`SadDistSpec`): the start `(0, λ, 0)` is within `((6 C_a² + 16)/ω)^{1/2}` of a saddle point in the
  metric `sadNormSq`, and `|Π_V p⋆|² ≤ 4 C_a² + 6`. Both follow from the size bound (5) of `persp_lead`: the
  right side of (5) is at most `C_a² + 3`, and each term of the metric is bounded by it, with `z² ≤ (C_a² + 3)/ω`.
* `sadL_convex_first` (`SadConvexSpec`): the first order inequality of `sadL` in `(p, z)`. The quadratic parts of
  the two smooth terms expand exactly, the linear part of the perspective term cancels, and the remaining
  perspective term equals `q z' (M(w') - M(w) - ⟪∇M(w), w' - w⟫) ≥ 0` by the subgradient inequality of `M`.
  The projected parts have modulus `ω ≤ 1` in the metric.
* `sadL_concave_first` (`SadConcaveSpec`): the first order inequality of `sadL` in `q` on `[0, 2]`, with modulus `z`.
  The only `q`-dependence is `z (q (M(w) - B) - P(q))`, and the hypothesis on `P` gives the claim after division
  by `z ≥ 0` (the case `z = 0` is an identity).

Helpers are in the namespace `BcoDim.Lib` with names starting `sadAux_`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The orthogonal projection onto `K` is self adjoint and idempotent: `⟪Π w, u⟫ = ⟪Π w, Π u⟫`. -/
theorem sadAux_inner_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (w u : E) :
    ⟪K.starProjection w, u⟫ = ⟪K.starProjection w, K.starProjection u⟫ := by
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem K u)]

/-- The square of a projected sum: `‖Π (v + Δ)‖² = ‖Π v‖² + 2 ⟪Π v, Δ⟫ + ‖Π Δ‖²`. -/
theorem sadAux_norm_sq_proj_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (v Δ : E) :
    ‖K.starProjection (v + Δ)‖ ^ 2 =
      ‖K.starProjection v‖ ^ 2 + 2 * ⟪K.starProjection v, Δ⟫ + ‖K.starProjection Δ‖ ^ 2 := by
  rw [map_add, norm_add_sq_real, sadAux_inner_proj K v Δ]

/-- The square of a sum is at most twice the sum of the squares. -/
theorem sadAux_add_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 := norm_add_le x y
  have h2 := norm_nonneg (x + y)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y]

/-- The distance part of Lemma "The point x⋆", from the size bound (5) of `persp_lead`. -/
theorem sad_dist : SadDistSpec := by
  intro E _ _ _ U K M P B b ρ ω lam CP σ Ca a u q hd hω hb hlam hσ1 hσ0 ha hu hmin hq
  have h5 := (persp_lead E U K M P B b ρ ω lam CP a u hd hu hmin).2
  have hz0 : 0 < u.2 := lt_of_lt_of_le hd.lam_pos hu.1
  have hzlam : lam ≤ u.2 := hu.1
  have hAV : ‖Uᗮ.starProjection a‖ ≤ Ca := le_trans (Uᗮ.norm_starProjection_apply_le a) ha
  have hA2 : ‖Uᗮ.starProjection a‖ ^ 2 ≤ Ca ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hAV 2
  have hlam0 : 0 < lam := hd.lam_pos
  have hbl : b * lam ≤ 1 := le_trans (mul_le_of_le_one_left hlam0.le hb) hlam
  have hl2 : lam ^ 2 ≤ 1 := by nlinarith
  have hωl : ω * lam ^ 2 ≤ 1 := le_trans (mul_le_of_le_one_left (sq_nonneg lam) hω) hl2
  have hA0 : 0 ≤ ‖Uᗮ.starProjection (u.1 - a)‖ ^ 2 := sq_nonneg _
  have hB0 : 0 ≤ ρ * ‖U.starProjection u.1‖ ^ 2 := mul_nonneg hd.ρ_pos.le (sq_nonneg _)
  have hC0 : 0 ≤ ω * u.2 ^ 2 := mul_nonneg hd.ω_pos.le (sq_nonneg _)
  have hPU : ρ * ‖U.starProjection u.1‖ ^ 2 ≤ Ca ^ 2 + 3 := by linarith
  have hz2 : ω * u.2 ^ 2 ≤ Ca ^ 2 + 3 := by linarith
  have hAV' : ‖Uᗮ.starProjection (u.1 - a)‖ ^ 2 ≤ Ca ^ 2 + 3 := by linarith
  -- the projection onto `V` of `p`, from the decomposition `p = (p - a) + a`
  have hsplit : Uᗮ.starProjection u.1 = Uᗮ.starProjection (u.1 - a) + Uᗮ.starProjection a := by
    rw [map_sub]
    abel
  have hPV : ‖Uᗮ.starProjection u.1‖ ^ 2 ≤ 4 * Ca ^ 2 + 6 := by
    rw [hsplit]
    have := sadAux_add_sq_le (Uᗮ.starProjection (u.1 - a)) (Uᗮ.starProjection a)
    linarith
  -- the metric of `(0, λ, 0) - (p, z, q)`
  have key : sadNormSq U ρ σ (((0 : E), lam, (0 : ℝ)) - (u.1, u.2, q)) =
      ‖Uᗮ.starProjection u.1‖ ^ 2 + ρ * ‖U.starProjection u.1‖ ^ 2 + (lam - u.2) ^ 2 + σ * q ^ 2 := by
    simp only [sadNormSq, Prod.fst_sub, Prod.snd_sub, zero_sub, map_neg, norm_neg, neg_sq]
  have hl : (lam - u.2) ^ 2 ≤ u.2 ^ 2 := by
    nlinarith [mul_nonneg hd.lam_pos.le (sub_nonneg.2 hzlam), sq_nonneg lam]
  have hz2' : u.2 ^ 2 ≤ (Ca ^ 2 + 3) / ω := by
    rw [le_div_iff₀ hd.ω_pos]
    linarith
  have hq4 : σ * q ^ 2 ≤ 4 := by
    have h1 : σ * q ^ 2 ≤ q ^ 2 := mul_le_of_le_one_left (sq_nonneg q) hσ1
    nlinarith [hq.1, hq.2]
  constructor
  · rw [key]
    have hsum : (6 * Ca ^ 2 + 16) / ω = (5 * Ca ^ 2 + 13) / ω + (Ca ^ 2 + 3) / ω := by ring
    have hle : 5 * Ca ^ 2 + 13 ≤ (5 * Ca ^ 2 + 13) / ω := by
      rw [le_div_iff₀ hd.ω_pos]
      exact mul_le_of_le_one_right (by positivity) hω
    linarith
  · exact hPV

/-- The first order inequality of `sadL` in `(p, z)` at `z, z' > 0` and `q ≥ 0`, with modulus `ω` in the metric. -/
theorem sadL_convex_first : SadConvexSpec := by
  intro E _ _ _ U M gM P dP B b ρ ω a x x' hM hρ hω hω1 hz hz' hq hqq
  obtain ⟨p, z, q⟩ := x
  obtain ⟨p', z', q'⟩ := x'
  dsimp only at hz hz' hq hqq
  subst q'
  unfold sadL sadF sadNormSq
  dsimp only
  simp only [Prod.fst_sub, Prod.snd_sub]
  have hzw : z • (z⁻¹ • p) = p := smul_inv_smul₀ hz.ne' p
  have hzw' : z' • (z'⁻¹ • p') = p' := smul_inv_smul₀ hz'.ne' p'
  have hsub := hM (z⁻¹ • p) (z'⁻¹ • p')
  generalize z⁻¹ • p = w at *
  generalize z'⁻¹ • p' = w' at *
  have hΔ : p' - p = z' • w' - z • w := by rw [hzw', hzw]
  have hgi : ⟪gM w, p' - p⟫ = z' * ⟪gM w, w'⟫ - z * ⟪gM w, w⟫ := by
    rw [hΔ, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have hq3 : q * ⟪gM w, p' - p⟫ = q * (z' * ⟪gM w, w'⟫ - z * ⟪gM w, w⟫) := by rw [hgi]
  have hD : 0 ≤ q * z' * (M w' - M w - (⟪gM w, w'⟫ - ⟪gM w, w⟫)) := by
    have h := hsub
    rw [inner_sub_right] at h
    apply mul_nonneg (mul_nonneg hq hz'.le)
    linarith
  have hV := sadAux_norm_sq_proj_add Uᗮ (p - a) (p' - p)
  have eV : p - a + (p' - p) = p' - a := by abel
  rw [eV] at hV
  have hU := sadAux_norm_sq_proj_add U p (p' - p)
  have eU : p + (p' - p) = p' := by abel
  rw [eU] at hU
  have hF : ⟪Uᗮ.starProjection (p - a) + ρ • U.starProjection p + q • gM w, p' - p⟫ =
      ⟪Uᗮ.starProjection (p - a), p' - p⟫ + ρ * ⟪U.starProjection p, p' - p⟫ + q * ⟪gM w, p' - p⟫ := by
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hX : ω * ‖Uᗮ.starProjection (p' - p)‖ ^ 2 ≤ ‖Uᗮ.starProjection (p' - p)‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hω1
  have hY : ω * (ρ * ‖U.starProjection (p' - p)‖ ^ 2) ≤ ρ * ‖U.starProjection (p' - p)‖ ^ 2 :=
    mul_le_of_le_one_left (mul_nonneg hρ (sq_nonneg _)) hω1
  have hid : (1 / 2 * ‖Uᗮ.starProjection (p' - a)‖ ^ 2 + ρ / 2 * ‖U.starProjection p'‖ ^ 2 + ω / 2 * z' ^ 2 +
      z' * (b + q * (M w' - B) - P q)) -
      (1 / 2 * ‖Uᗮ.starProjection (p - a)‖ ^ 2 + ρ / 2 * ‖U.starProjection p‖ ^ 2 + ω / 2 * z ^ 2 +
        z * (b + q * (M w - B) - P q) +
        ⟪Uᗮ.starProjection (p - a) + ρ • U.starProjection p + q • gM w, p' - p⟫ +
        (ω * z + b + q * (M w - B - ⟪gM w, w⟫) - P q) * (z' - z) +
        ω / 2 * (‖Uᗮ.starProjection (p' - p)‖ ^ 2 + ρ * ‖U.starProjection (p' - p)‖ ^ 2 + (z' - z) ^ 2 +
          0 * (q - q) ^ 2)) =
      (1 - ω) / 2 * (‖Uᗮ.starProjection (p' - p)‖ ^ 2 + ρ * ‖U.starProjection (p' - p)‖ ^ 2) +
        q * z' * (M w' - M w - (⟪gM w, w'⟫ - ⟪gM w, w⟫)) := by
    linear_combination (1 / 2 : ℝ) * hV + (ρ / 2) * hU - hF - hq3
  linarith

/-- The first order inequality of `sadL` in `q` on `[0, 2]`, with modulus `z`. -/
theorem sadL_concave_first : SadConcaveSpec := by
  intro E _ _ _ U M gM P dP B b ρ ω a x x' hP hz hq hq' hpx hzx
  obtain ⟨p, z, q⟩ := x
  obtain ⟨p', z', q'⟩ := x'
  dsimp only at hz hq hq' hpx hzx
  subst hpx
  subst hzx
  unfold sadL sadF
  dsimp only
  nlinarith [mul_nonneg hz (sub_nonneg.2 (hP _ hq _ hq'))]

end BcoDim.Lib
