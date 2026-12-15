/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Spec
public import BcoDim.Stage.BatchUla.Good

@[expose] public section

/-!
# The regime addition of the field stage from explicit bounds

`S.RegimeF` asks `ratio4sq ≤ 1`. With `μ_Y = 1/(32 B₀) + c_b²`,
`ratio4sq = 3/32 + 3 B₀ c_b² + (B₀ L/b)(3/64 + (2 + 4 T_B) τ²/n)` (`ratio4sq_eq`), so `S.RegimeF` follows from
`3 B₀ c_b² ≤ 1/8` and `(B₀ L/b)(3/64 + (2 + 4 T_B) τ²/n) ≤ 1/2` (`regimeF_of`), where `c_b = calBias`,
`L = logInvδ`, `b = burn`, `τ = calTau`.
-/

namespace BcoDim.StageParams

open BcoDim BcoDim.Count BcoDim.Stage

variable (S : StageParams)

/-- `ratio4sq = 3/32 + 3 B₀ c_b² + (B₀ L/b)(3/64 + (2 + 4 T_B) τ²/n)` for `B₀, n > 0`. -/
theorem ratio4sq_eq (hB : 0 < S.B0) (hn : (0 : ℝ) < S.n) :
    S.ratio4sq = 3 / 32 + 3 * S.B0 * S.calBias ^ 2 +
      S.B0 * S.logInvδ / S.burn * (3 / 64 + (2 + 4 * S.TB) * S.calTau ^ 2 / S.n) := by
  have hB' : (S.B0 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  unfold ratio4sq muY
  field_simp
  ring

/-- The regime addition of the field stage from two explicit bounds: the bias of the calibration,
`3 B₀ c_b² ≤ 1/8`, and the terms in `L/b`, `(B₀ L/b)(3/64 + (2 + 4 T_B) τ²/n) ≤ 1/2`. -/
theorem regimeF_of (hR : S.Regime') (hbias : 3 * S.B0 * S.calBias ^ 2 ≤ 1 / 8)
    (hlog : S.B0 * S.logInvδ / S.burn * (3 / 64 + (2 + 4 * S.TB) * S.calTau ^ 2 / S.n) ≤ 1 / 2) :
    S.RegimeF := by
  have hRc : RegimeCore S.toOctParams := hR.toRegimeCore
  refine ⟨?_⟩
  rw [S.ratio4sq_eq (stage_B0_pos hRc) (stage_n_pos S.toOctParams hRc)]
  linarith

end BcoDim.StageParams
