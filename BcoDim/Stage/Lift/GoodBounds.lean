/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Spec.Lift
public import BcoDim.Stage.BatchUla.Good

@[expose] public section

/-!
# From the bounds of items 3 to 6 to the good event at (R')

`stageGood'_of_bounds`: the bounds of items 5 (`b₅ + b_bu`), 4 (`b₄`), 3 (`b₃`), each in units of `γG/D`, and the
three thresholds of item 6 (on `K_out ∪ -K_out`, on the unit ball of the span, on the unit ball) give `StageGood'`
at the shares of the shares lemma. The model is `stageGood_of_bounds` (BcoDim/Stage/BatchUla/Good.lean) at the
fixed accuracies `0.0085`, `0.001`.
-/

open scoped RealInnerProductSpace Pointwise
open BcoDim.Lib

namespace BcoDim.Stage

open BcoDim.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A bound `‖v‖ ≤ γ G b / D` on a point becomes `‖γ⁻¹ v‖ ≤ G b / D` after the division by the step `γ`. -/
theorem goodBounds_norm_inv_smul_le {γ G D b : ℝ} (hγ : 0 < γ) {v : E}
    (hv : ‖v‖ ≤ γ * G * b / D) : ‖γ⁻¹ • v‖ ≤ G * b / D := by
  have hv' : ‖v‖ ≤ γ * (G * b / D) := by
    have e : γ * G * b / D = γ * (G * b / D) := by ring
    rw [← e]
    exact hv
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hγ]
  calc γ⁻¹ * ‖v‖ ≤ γ⁻¹ * (γ * (G * b / D)) := mul_le_mul_of_nonneg_left hv' (inv_nonneg.2 hγ.le)
    _ = G * b / D := inv_mul_cancel_left₀ hγ.ne' _

/-- The good event at (R') from the bounds of items 3 to 6. -/
theorem stageGood'_of_bounds [MeasurableSpace E] (S : StageParams) (hR : RegimeCore S.toOctParams)
    (hnorm : 3 + S.bng + S.bNorm ≤ 12) {Kout : Set E} (hK : Kout ⊆ Metric.closedBall 0 (3 * S.D))
    (V : Submodule ℝ E) {my u xt xbar mΨ : E} (hmy : ‖my‖ ≤ 3 * S.R)
    (h5 : ‖my - u‖ ≤ S.γ * S.G * (S.b5 + S.bbu) / S.D) (h4 : ‖S.γ • mΨ - u‖ ≤ S.γ * S.G * S.b4 / S.D)
    (h3 : ‖xbar - xt‖ ≤ S.γ * S.G * S.b3 / S.D)
    (h6K : supportFn (Kout ∪ -Kout) (S.γ⁻¹ • xt - mΨ) ≤ S.G * S.bLip)
    (h6S : S.D * supportFn ((V : Set E) ∩ Metric.closedBall 0 1) (S.γ⁻¹ • xt - mΨ) ≤
      S.D * S.L0 * (Real.pi / 2 * √(S.dS : ℝ) + S.tail))
    (h6T : supportFn (((⊤ : Submodule ℝ E) : Set E) ∩ Metric.closedBall 0 1) (S.γ⁻¹ • xt - mΨ) ≤
      S.L0 * (Real.pi / 2 * √(S.n : ℝ) + S.tail)) :
    StageGood' S Kout my V xbar := by
  have hγ : 0 < S.γ := stage_γ_pos hR
  have hD : 0 < S.D := stage_D_pos S.toOctParams hR
  have hG : 0 < S.G := hR.pos_G
  have hRp : 0 < S.R := hR.pos_R
  have hRD : S.R ≤ S.D := hR.R_le_D
  have hγG : S.γ * S.G = S.R ^ 2 := stage_γ_mul_G S.toOctParams hR
  have hγne : S.γ ≠ 0 := hγ.ne'
  have hDne : S.D ≠ 0 := hD.ne'
  have hGne : S.G ≠ 0 := hG.ne'
  have hRne : S.R ≠ 0 := hRp.ne'
  set ξ := S.γ⁻¹ • xt - mΨ with hξ
  set r := S.γ⁻¹ • (my - u) + S.γ⁻¹ • (u - S.γ • mΨ) + S.γ⁻¹ • (xt - xbar) with hr_def
  have key : S.γ⁻¹ • (my - xbar) = r - ξ := by
    rw [hr_def, hξ]
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hγne, one_smul]
    abel
  -- the non-Gaussian part: `‖r‖ ≤ G b_ng / D`
  have hr : ‖r‖ ≤ S.G * S.bng / S.D := by
    have h1 := goodBounds_norm_inv_smul_le hγ h5
    have h2 := goodBounds_norm_inv_smul_le (G := S.G) (b := S.b4) hγ (v := u - S.γ • mΨ)
      (by rw [norm_sub_rev]; exact h4)
    have h3' := goodBounds_norm_inv_smul_le (G := S.G) (b := S.b3) hγ (v := xt - xbar)
      (by rw [norm_sub_rev]; exact h3)
    have t1 := norm_add_le (S.γ⁻¹ • (my - u) + S.γ⁻¹ • (u - S.γ • mΨ)) (S.γ⁻¹ • (xt - xbar))
    have t2 := norm_add_le (S.γ⁻¹ • (my - u)) (S.γ⁻¹ • (u - S.γ • mΨ))
    have hsum : S.G * (S.b5 + S.bbu) / S.D + S.G * S.b4 / S.D + S.G * S.b3 / S.D = S.G * S.bng / S.D := by
      unfold StageParams.bng
      ring
    rw [hr_def]
    linarith
  have hbng : 0 ≤ S.bng := by
    by_contra hneg
    have h0 : S.bng < 0 := not_le.1 hneg
    have h1 : S.G * S.bng < 0 := mul_neg_of_pos_of_neg hG h0
    have h2 : S.G * S.bng / S.D < 0 := div_neg_of_neg_of_pos h1 hD
    linarith [norm_nonneg r]
  have hGb : 0 ≤ S.G * S.bng / S.D := div_nonneg (mul_nonneg hG.le hbng) hD.le
  rw [supportFn_subspace_ball] at h6S
  -- the Euclidean part: `‖ξ‖ ≤ L₀ ((π/2) √n + t)`
  have hξ' : ‖ξ‖ ≤ S.L0 * (Real.pi / 2 * √(S.n : ℝ) + S.tail) := by
    have hT : (⊤ : Submodule ℝ E).starProjection ξ = ξ :=
      (⊤ : Submodule ℝ E).starProjection_eq_self_iff.2 Submodule.mem_top
    rw [supportFn_subspace_ball, hT] at h6T
    exact h6T
  have hMK : ∀ p ∈ Kout, ‖p‖ ≤ 3 * S.D := fun p hp => by simpa using hK hp
  -- item 3 and item 4 and 5 on `K_out`: `|⟪r - ξ, p⟫| ≤ 3 G b_ng + G b_Lip`
  have c1 : ∀ p ∈ Kout, |⟪S.γ⁻¹ • (my - xbar), p⟫| ≤ S.bF * S.G := by
    intro p hp
    rw [key]
    have hs := abs_inner_le_supportFn_symm hMK hp ξ
    have hrp : |⟪r, p⟫| ≤ S.G * S.bng / S.D * (3 * S.D) :=
      (abs_real_inner_le_norm r p).trans (mul_le_mul hr (hMK p hp) (norm_nonneg _) hGb)
    have e : |⟪r - ξ, p⟫| ≤ |⟪r, p⟫| + |⟪p, ξ⟫| := by
      rw [inner_sub_left, real_inner_comm p ξ]
      exact abs_sub _ _
    have e2 : S.G * S.bng / S.D * (3 * S.D) = 3 * (S.G * S.bng) := by
      rw [div_mul_eq_mul_div, div_eq_iff hDne]
      ring
    unfold StageParams.bF
    linarith
  -- item 6 on the span with item 4 and 5: `D ‖Π_V (r - ξ)‖ ≤ G b_ng + D L₀ ((π/2) √d_S + t)`
  have c2 : S.D * ‖V.starProjection (S.γ⁻¹ • (my - xbar))‖ ≤ S.bS * S.G := by
    rw [key]
    have h1 : ‖V.starProjection (r - ξ)‖ ≤ ‖r‖ + ‖V.starProjection ξ‖ := by
      rw [map_sub]
      have := V.norm_starProjection_apply_le r
      linarith [norm_sub_le (V.starProjection r) (V.starProjection ξ)]
    have h2 : S.D * ‖r‖ ≤ S.G * S.bng := by
      have h := mul_le_mul_of_nonneg_left hr hD.le
      have e : S.D * (S.G * S.bng / S.D) = S.G * S.bng := by field_simp
      linarith
    have e : S.bS * S.G = S.D * S.L0 * (Real.pi / 2 * √(S.dS : ℝ) + S.tail) + S.G * S.bng := by
      unfold StageParams.bS
      rw [add_mul, div_mul_cancel₀ _ hGne]
      ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left h1 hD.le
    linarith
  -- the centre: `x̄ = m - γ (r - ξ)`, `‖x̄‖ ≤ 3R + R b_ng + R b_Norm ≤ 12 R`
  have c3 : ‖xbar‖ ≤ 12 * S.R := by
    have hx : xbar = my - S.γ • (r - ξ) := by
      rw [← key, smul_smul, mul_inv_cancel₀ hγne, one_smul]
      abel
    have hA : S.γ * ‖r‖ ≤ S.R * S.bng := by
      calc S.γ * ‖r‖ ≤ S.γ * (S.G * S.bng / S.D) := mul_le_mul_of_nonneg_left hr hγ.le
        _ = S.R ^ 2 * S.bng / S.D := by rw [← hγG]; ring
        _ ≤ S.R * S.bng := by
          rw [div_le_iff₀ hD]
          nlinarith [mul_nonneg (mul_nonneg hRp.le hbng) (sub_nonneg.2 hRD)]
    have hbN : S.R * S.bNorm = S.γ * (S.L0 * (Real.pi / 2 * √(S.n : ℝ) + S.tail)) := by
      unfold StageParams.bNorm
      field_simp
    have hB : S.γ * ‖ξ‖ ≤ S.R * S.bNorm := by
      rw [hbN]
      exact mul_le_mul_of_nonneg_left hξ' hγ.le
    have hn : ‖S.γ • (r - ξ)‖ ≤ S.γ * ‖r‖ + S.γ * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le r ξ) hγ.le
    have hm := mul_le_mul_of_nonneg_left hnorm hRp.le
    rw [hx]
    calc ‖my - S.γ • (r - ξ)‖ ≤ ‖my‖ + ‖S.γ • (r - ξ)‖ := norm_sub_le _ _
      _ ≤ 12 * S.R := by linarith
  -- the error: `‖γ⁻¹ (m - x̄)‖ = ‖r - ξ‖ ≤ G b_ng / D + L₀ ((π/2) √n + t) = e_N`
  have c4 : ‖S.γ⁻¹ • (my - xbar)‖ ≤ S.eNorm := by
    rw [key]
    unfold StageParams.eNorm
    have e : S.bng * S.G / S.D = S.G * S.bng / S.D := by ring
    linarith [norm_sub_le r ξ]
  unfold StageGood' StageGood
  exact ⟨⟨c1, c2, c3⟩, c4⟩

end BcoDim.Stage
