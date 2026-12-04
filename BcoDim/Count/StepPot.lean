/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Step
public import BcoDim.Count.Energy
public import BcoDim.Count.CountStep

public section

/-!
# The potential step of a stage: `PotStageSpec`

One step of the accelerated method with the leaderless peel, on the potential `A (Φ x - Φ u) + ‖z - u‖²/2`.
With `g = Π_S ĝ - T`, `δ = g - ∇Φ(y)`, `e = ĝ - ∇Φ(y)`, `x = y - γa g`, `z' = z - a g`, the potential step
(`potential_step`) bounds the change of the potential by `A' γa ⟪δ, g⟫ + a ⟪δ, u - z⟫` up to a term that is `≤ 0`.
The two inner products are split by the identities of `CountStep` (`inner_step_sub_self_eq`,
`inner_step_sub_comp_eq`), and the span term `⟪Π_S e, Π_S ĝ⟫` and the term `-⟪Π_S e, z⟫` are bounded through
`‖Π_S e‖ ≤ b_S G / D`, `‖∇Φ(y)‖ ≤ 2 √E_max G / R₀`, `‖u‖ ≤ D` and `‖z - u‖ ≤ ζ D`.
-/

open scoped RealInnerProductSpace

namespace BcoDim.Count

/-- The arithmetic of the span term: `γa (b_S G/D) (2 √E_max G/R₀ + b_S G/D)` with `γa = R₀²/(2G)` equals
`(R₀/D)(b_S √E_max + (b_S²/2)(R₀/D)) G`. -/
private lemma stepPot_product_eq (R0 G D bS Emax : ℝ) (hG : G ≠ 0) (hR0 : R0 ≠ 0) (hD : D ≠ 0) :
    R0 ^ 2 / (2 * G) * (bS * G / D * (2 * √Emax * G / R0 + bS * G / D)) =
      R0 / D * (bS * √Emax + bS ^ 2 / 2 * (R0 / D)) * G := by
  field_simp

/-- The span term is at most `γa p (q + p)`, for `0 ≤ p = ‖Π_S e‖ ≤ b_S G/D` and `0 ≤ q = ‖∇Φ(y)‖ ≤ 2 √E_max G/R₀`. -/
private lemma stepPot_span_le (R0 G D bS Emax γa p q : ℝ) (hG : 0 < G) (hR0 : 0 < R0) (hD : 0 < D) (hbS : 0 ≤ bS)
    (hγ : γa = R0 ^ 2 / (2 * G)) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hp : p ≤ bS * G / D)
    (hq : q ≤ 2 * √Emax * G / R0) :
    γa * (p * (q + p)) ≤ R0 / D * (bS * √Emax + bS ^ 2 / 2 * (R0 / D)) * G := by
  have hb : 0 ≤ bS * G / D := by positivity
  have hγ1 : 0 ≤ R0 ^ 2 / (2 * G) := by positivity
  have h1 : p * (q + p) ≤ bS * G / D * (2 * √Emax * G / R0 + bS * G / D) :=
    mul_le_mul hp (add_le_add hq hp) (add_nonneg hq0 hp0) hb
  rw [← stepPot_product_eq R0 G D bS Emax hG.ne' hR0.ne' hD.ne', hγ]
  exact mul_le_mul_of_nonneg_left h1 hγ1

/-- The span inner product: `⟪Π_S (ĝ - ∇Φ(y)), Π_S ĝ⟫ ≤ ‖Π_S (ĝ - ∇Φ(y))‖ (‖∇Φ(y)‖ + ‖Π_S (ĝ - ∇Φ(y))‖)`. -/
private lemma stepPot_span_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Submodule ℝ E) (gh gy : E) :
    ⟪S.starProjection (gh - gy), S.starProjection gh⟫ ≤
      ‖S.starProjection (gh - gy)‖ * (‖gy‖ + ‖S.starProjection (gh - gy)‖) := by
  have hsplit : S.starProjection gh = S.starProjection gy + S.starProjection (gh - gy) := by
    rw [← map_add]
    congr 1
    abel
  have h1 : ⟪S.starProjection (gh - gy), S.starProjection gy⟫ ≤
      ‖S.starProjection (gh - gy)‖ * ‖gy‖ :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (S.norm_starProjection_apply_le gy) (norm_nonneg _))
  have h2 : ⟪S.starProjection (gh - gy), S.starProjection (gh - gy)⟫ =
      ‖S.starProjection (gh - gy)‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [hsplit, inner_add_right, h2]
  nlinarith

/-- The term `-⟪Π_S e, z⟫` is at most `b_S (1 + ζ) G`, for `‖Π_S e‖ ≤ b_S G/D`, `‖u‖ ≤ D` and `‖z - u‖ ≤ ζ D`. -/
private lemma stepPot_comp_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P u z : E) (bS G D ζ : ℝ)
    (hD : 0 < D) (hG : 0 ≤ G) (hbS : 0 ≤ bS) (hp : ‖P‖ ≤ bS * G / D) (hu : ‖u‖ ≤ D)
    (hzu : ‖z - u‖ ≤ ζ * D) : -⟪P, z⟫ ≤ bS * (1 + ζ) * G := by
  have hD' : D ≠ 0 := hD.ne'
  have hid : -⟪P, z⟫ = ⟪P, u - z⟫ - ⟪P, u⟫ := by
    rw [inner_sub_right]
    ring
  have h1 : ⟪P, u - z⟫ ≤ ‖P‖ * ‖u - z‖ := real_inner_le_norm _ _
  have h2 : -⟪P, u⟫ ≤ ‖P‖ * ‖u‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hzu' : ‖u - z‖ ≤ ζ * D := by rw [norm_sub_rev]; exact hzu
  have hb : 0 ≤ bS * G / D := by positivity
  have h3 : ‖P‖ * (‖u - z‖ + ‖u‖) ≤ bS * G / D * (ζ * D + D) :=
    mul_le_mul hp (add_le_add hzu' hu) (add_nonneg (norm_nonneg _) (norm_nonneg _)) hb
  have h4 : bS * G / D * (ζ * D + D) = bS * (1 + ζ) * G := by
    field_simp
    ring
  rw [hid]
  nlinarith

theorem pot_stage_le : PotStageSpec := by
  intro E _ _ _ S Φ grad xm y z u gh T γa G R0 D Emax bS bF ζ A A' a
    hΦ hG hR0 hD hγ hEmax hbS hζ hA0 ha0 hAa hsq hy hz hT hspan hbF hu hzu hgrad
  unfold potentialAt
  have hγpos : 0 < γa := by rw [hγ]; positivity
  have hA'0 : 0 ≤ A' := by rw [hAa]; positivity
  -- Item (1): the potential step, the last term dropped since it is `≤ 0`.
  have hpot := potential_step (g := S.starProjection gh - T) (u := u) hΦ hγpos hA0 ha0 hAa hsq hy
  have hneg : 0 ≤ A' * γa / 4 * ‖S.starProjection gh - T‖ ^ 2 := by positivity
  -- Items (2) and (3): the two identities.
  have hself : ⟪S.starProjection gh - T - grad y, S.starProjection gh - T⟫ =
      ⟪S.starProjection (gh - grad y), S.starProjection gh⟫ - ⟪-Sᗮ.starProjection (grad y) - T, T⟫ :=
    inner_step_sub_self_eq S hT
  have hcomp : ⟪S.starProjection gh - T - grad y, u - z⟫ =
      ⟪-Sᗮ.starProjection gh - T, u⟫ + ⟪gh - grad y, u⟫ - ⟪S.starProjection (gh - grad y), z⟫ :=
    inner_step_sub_comp_eq S hT hz u
  -- Item (4): the bounds on the span term and the term `-⟪Π_S e, z⟫`.
  have hp : ‖S.starProjection (gh - grad y)‖ ≤ bS * G / D := by
    rw [le_div_iff₀ hD]
    linarith
  have hq : ‖grad y‖ ≤ 2 * √Emax * G / R0 := by
    rw [le_div_iff₀ hR0]
    linarith
  have hspanX := stepPot_span_inner S gh (grad y)
  have hspanB := stepPot_span_le R0 G D bS Emax γa ‖S.starProjection (gh - grad y)‖ ‖grad y‖ hG hR0 hD hbS
    hγ (norm_nonneg _) (norm_nonneg _) hp hq
  have hcompB := stepPot_comp_le (S.starProjection (gh - grad y)) u z bS G D ζ hD hG.le hbS hp hu hzu
  -- The span term, multiplied by `A' γa ≥ 0`.
  have hγX : γa * ⟪S.starProjection (gh - grad y), S.starProjection gh⟫ ≤
      R0 / D * (bS * √Emax + bS ^ 2 / 2 * (R0 / D)) * G :=
    (mul_le_mul_of_nonneg_left hspanX hγpos.le).trans hspanB
  have hAγX := mul_le_mul_of_nonneg_left hγX hA'0
  -- The term `a ⟪δ, u - z⟫`, multiplied by `a ≥ 0`.
  have hcomp' : ⟪S.starProjection gh - T - grad y, u - z⟫ ≤
      ⟪-Sᗮ.starProjection gh - T, u⟫ + (bF + bS * (1 + ζ)) * G := by
    rw [hcomp]
    linarith
  have hAa' := mul_le_mul_of_nonneg_left hcomp' ha0
  -- Split `A' γa ⟪δ, g⟫` by the first identity.
  have e1 : A' * γa * ⟪S.starProjection gh - T - grad y, S.starProjection gh - T⟫ =
      A' * (γa * ⟪S.starProjection (gh - grad y), S.starProjection gh⟫) -
        A' * (γa * ⟪-Sᗮ.starProjection (grad y) - T, T⟫) := by
    rw [hself]
    ring
  linarith

end BcoDim.Count
