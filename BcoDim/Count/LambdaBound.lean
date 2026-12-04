/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Lead
public import BcoDim.Count.Sign
public import BcoDim.Count.CountStep

/-!
# Lemma 7.13 of the paper: the gap of the lead at the sign point

The gap `leadGap` at `z = x + w` is bounded by expanding `⟪g, x + w⟫` over `S` and `Sᗮ`: the kept part `x` and
the span part `w` are orthogonal, and the tilt `c - ε w` lies in `S`. The error `⟪e, x⟫` is bounded by the noise
step `NoiseStepSpec`, and the level term is absorbed by `ρ ≤ 1` and `fs ≤ M`.
-/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Count

/-- The pairing of `g = (θs - Π_{Sᗮ} e - x) + (c - ε w)` with `x + w`, for `θs, x ∈ Sᗮ` and `c, w ∈ S`. -/
private lemma lambdaBound_inner_split {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Submodule ℝ E) (e c θs x w : E) (ε : ℝ)
    (hθs : θs ∈ Sᗮ) (hc : c ∈ S) (hx : x ∈ Sᗮ) (hw : w ∈ S) :
    ⟪(θs - Sᗮ.starProjection e - x) + (c - ε • w), x + w⟫
      = ⟪θs - x, x⟫ - ⟪e, x⟫ + ⟪c, w⟫ - ε * ‖w‖ ^ 2 := by
  have hd : θs - Sᗮ.starProjection e - x ∈ Sᗮ :=
    Submodule.sub_mem _ (Submodule.sub_mem _ hθs (Submodule.starProjection_apply_mem _ _)) hx
  have hk : c - ε • w ∈ S := Submodule.sub_mem _ hc (Submodule.smul_mem _ ε hw)
  have hdw : ⟪θs - Sᗮ.starProjection e - x, w⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hw hd
  have hkx : ⟪c - ε • w, x⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hk hx
  have hkw : ⟪c - ε • w, w⟫ = ⟪c, w⟫ - ε * ‖w‖ ^ 2 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hdx : ⟪θs - Sᗮ.starProjection e - x, x⟫ = ⟪θs - x, x⟫ - ⟪e, x⟫ := by
    rw [inner_proj_of_mem Sᗮ e hx]
    simp only [inner_sub_left]
    ring
  rw [inner_add_left, inner_add_right, inner_add_right, hdw, hkx, hkw, hdx]
  ring

/-- The level step: `ρ max m 0 - m ≤ M o - fs` for `ρ ≤ 1`, with `m = M y - M o`, `fs ≤ M o` and `fs ≤ M y`. -/
private lemma lambdaBound_level (Mo My fs ρ : ℝ) (hρ1 : ρ ≤ 1)
    (hfo : fs ≤ Mo) (hfy : fs ≤ My) :
    ρ * max (My - Mo) 0 - (My - Mo) ≤ Mo - fs := by
  rcases le_total 0 (My - Mo) with hm | hm
  · rw [max_eq_left hm]
    have h1 : 0 ≤ (1 - ρ) * (My - Mo) := mul_nonneg (by linarith) hm
    have h2 : ρ * (My - Mo) - (My - Mo) = -((1 - ρ) * (My - Mo)) := by ring
    linarith
  · rw [max_eq_right hm, mul_zero]
    linarith

/-- Lemma 7.13 of the paper (`LambdaBoundSpec`): the gap of the lead at `x + w` is bounded by the sign term,
the error and the span terms, and the level term is absorbed. -/
theorem leadGap_le_of_noise : LambdaBoundSpec := by
  intro E _ _ _ S M o e q c θs x w lam κf ε b₀ R Ne ρ fs hM hlam hκf hb₀ hR hρ0 hρ1 hcut hρdef hθ hc hx hw
    hxR hfs hsplit
  have hnoise := neg_sub_le_inner_of_dilation E S M o e x w lam κf b₀ R Ne ρ hM hlam hκf hb₀ hR hρ0
    hcut hρdef hw hxR
  have hlev := lambdaBound_level (M o) (M (o + lam • (x + w))) fs ρ hρ1 (hfs o) (hfs _)
  have hκ : 0 ≤ κf / lam ^ 2 := div_nonneg hκf.le (sq_nonneg lam)
  have hlev' := mul_le_mul_of_nonneg_left hlev hκ
  have hcw : ⟪c, w⟫ ≤ ‖c‖ * ‖w‖ := real_inner_le_norm c w
  have hexp : (‖c‖ + (Ne / R + ‖S.starProjection e‖)) * ‖w‖
      = ‖c‖ * ‖w‖ + (Ne / R + ‖S.starProjection e‖) * ‖w‖ := by ring
  have hsplit' := lambdaBound_inner_split S e c θs x w ε hθ hc hx hw
  simp only [leadGap, peelLevel]
  rw [hsplit, hsplit']
  linarith

end BcoDim.Count
