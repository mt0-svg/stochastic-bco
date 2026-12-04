/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Params

@[expose] public section

/-!
# The far body's width at the parameters of the run

`FarBody.KOutSpec` (the far body lemma, proved as `FarBody.kout_admissible`) bounds the width of `K_out` by
`W ((2 + 3ρ_o)(Δ/h₁ + 1) + (lev + b₀)/h₁) + (1 + 2ρ_o) D₁/(2π)^{1/2}`. At the run's parameters `W = w_n n` (link 1's
width bound, `Point.wn_eq`), `Δ = C₁ h` (link 1's level), `lev = lo C₁ h` (the origin's event) and `b₀ = C_b h` with
`C_b ≤ C_b^max`; `Point.kout_width_le_wsharp` says this is at most `w♯` (`Point.wsharp`), the width that the stage's
radius constant `c_R` is built on.
-/

open Real

namespace BcoDim.Main.Point

/-- The far body's width bound at the run's parameters is at most `w♯`. -/
theorem kout_width_le_wsharp (P : Point) (hh1 : 0 < P.h1) (hh : 0 ≤ P.h) (hW : 0 ≤ P.wn * P.n) {Cb : ℝ}
    (hCb : Cb ≤ P.A.Cbmax) :
    P.wn * P.n * ((2 + 3 * P.A.ρo) * (P.A.C1 * P.h / P.h1 + 1) + (P.A.lo * P.A.C1 * P.h + Cb * P.h) / P.h1) +
      (1 + 2 * P.A.ρo) * P.D1 / √(2 * π) ≤ P.wsharp := by
  have hq : (P.A.lo * P.A.C1 * P.h + Cb * P.h) / P.h1 ≤ (P.A.lo * P.A.C1 + P.A.Cbmax) * P.h / P.h1 := by
    apply div_le_div_of_nonneg_right _ hh1.le
    nlinarith
  have := mul_le_mul_of_nonneg_left (add_le_add_left hq ((2 + 3 * P.A.ρo) * (P.A.C1 * P.h / P.h1 + 1))) hW
  unfold Point.wsharp
  linarith

end BcoDim.Main.Point
