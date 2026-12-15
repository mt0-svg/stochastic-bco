/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Lift.Items
public import BcoDim.Stage.N3.Item34
public import BcoDim.Field.Stage.Spec

/-!
# The right side of Lemma "Item 4 for random losses" at the stage's parameters

`item4_rhs_le`: the bound of `item4_arith` at `hν = 2h'ν`, `a = (2T_B)⁻¹`, `c = 2h'ν τ²`, `μ = μ_Y`, `L = log(1/δ')`
and `b` the burn-in is at most `(γGb₄/D)²` under `RegimeF`. Since `h T_B = γ` (`h = B₀η`, `T_B = T/B₀`, `T = γ/η`), the
left side is `γν (24 n μ_Y + (3/8) n L/b + 16 τ² L/b + 32 T_B τ² L/b) = (8γνn/B₀) ratio₄²`, and
`8γνn/B₀ = 2R²/(C₀B₀) = (γGb₄/D)²` (`gG_b4`).
-/

@[expose] public section

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Stage

/-- **The right side of Lemma "Item 4 for random losses" is at most `(γGb₄/D)²`.** -/
theorem item4_rhs_le (S : StageParams) (hR : S.Regime') (hRF : S.RegimeF) :
    2 * (S.h / 2) * S.ν / (2 * S.TB)⁻¹ * (12 * S.n * S.muY + 3 / 16 * S.n * S.logInvδ / (burnN S.toOctParams : ℝ)) +
      8 * (2 * (S.h / 2) * S.ν * S.calTau ^ 2) * S.logInvδ / ((2 * S.TB)⁻¹ * (burnN S.toOctParams : ℝ)) +
      8 * (2 * (S.h / 2) * S.ν * S.calTau ^ 2) * S.logInvδ / ((2 * S.TB)⁻¹ ^ 2 * (burnN S.toOctParams : ℝ)) ≤
    (S.γ * S.G * S.b4 / S.D) ^ 2 := by
  have hRc : RegimeCore S.toOctParams := hR.toRegimeCore
  have hb : (0 : ℝ) < (burnN S.toOctParams : ℝ) := Nat.cast_pos.2 (stageN_burn_pos S.toOctParams hRc)
  have hn : (0 : ℝ) < S.n := stage_n_pos S.toOctParams hRc
  have hB : (0 : ℝ) < S.B0 := Nat.cast_pos.2 (stage_B0_pos hRc)
  have hG := hRc.pos_G
  have hC := stage_C0_pos hRc
  have hη := stage_η_pos hRc
  have hTB : 0 < S.TB := by linarith [hRc.TB_ge]
  have hburn : (S.burn : ℝ) = (burnN S.toOctParams : ℝ) := rfl
  have hγν : 8 * S.γ * S.ν * S.n / S.B0 = 2 * S.R ^ 2 / (S.C0 * S.B0) := by
    unfold OctParams.γ OctParams.ν
    field_simp
    ring
  have hTBγ : S.h * S.TB = S.γ := by
    unfold OctParams.TB OctParams.T OctParams.h
    field_simp
  have hL : 2 * (S.h / 2) * S.ν / (2 * S.TB)⁻¹ *
        (12 * S.n * S.muY + 3 / 16 * S.n * S.logInvδ / (burnN S.toOctParams : ℝ)) +
      8 * (2 * (S.h / 2) * S.ν * S.calTau ^ 2) * S.logInvδ / ((2 * S.TB)⁻¹ * (burnN S.toOctParams : ℝ)) +
      8 * (2 * (S.h / 2) * S.ν * S.calTau ^ 2) * S.logInvδ / ((2 * S.TB)⁻¹ ^ 2 * (burnN S.toOctParams : ℝ)) =
      8 * S.γ * S.ν * S.n / S.B0 * S.ratio4sq := by
    unfold StageParams.ratio4sq
    rw [hburn, ← hTBγ]
    field_simp
    ring
  rw [hL, hγν, StageParams.gG_b4 S hR, Real.sq_sqrt (by positivity)]
  exact mul_le_of_le_one_right (by positivity) hRF.ratio4

end BcoDim.Stage.N3
