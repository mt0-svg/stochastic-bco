/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Const.Abs
public import BcoDim.Const.Peel

@[expose] public section

/-!
# The gradient test's decision and the tilt's sizes: statements on reals

* `GradDecideSpec` (the gradient test of the origin lemma): the test estimates `‖∇M(o)‖²` by the
  median `P` of `J` products of two means of `N` estimates of covariance at most `c₀ I` in dimension `n`; on the event
  of `BcoDim.Lib.ProductTestSpec` (`s = c₀/N`, `t = n c₀/N`), `|P - g²| ≤ 2 (2 s g² + s t)^{1/2}` with `g = ‖∇M(o)‖`.
  With `N ≥ c₀ n^{1/2}/η²` the radius is at most `2η (2g² + η²)^{1/2}`, so the test `P ≤ gTest η²` accepts every
  `g ≤ gLo η` (`Abs.gradAccept`) and rejects every `g > clip η` (`Abs.gradReject`, `Abs.two_le_clip`: the map
  `x ↦ x² - 2 (2x² + 1)^{1/2}` increases on `[2, ∞)`).
* `TiltSizesSpec` (the sizes of the tilt): at `η = c' h/D₁`, `D = (1 + ρ_o) D₁`, a clipped tilt `‖ĉ‖ ≤ c_max` and the
  offset `p` with `‖p‖ ≤ (2‖o‖ + ‖u‖)/λ'`, `‖o‖ ≤ ρ_o D₁`, `‖u‖ ≤ D₁`: `‖p‖ ≤ (1 + 2ρ_o) D₁/λ'`,
  `λ' ‖ĉ‖ ‖p‖ ≤ c_t τ₀`, `λ' ‖ĉ‖²/ε ≤ c_tt τ₀` and `λ' ε ‖p‖²/4 ≤ c_ss τ₀` with
  `c_tt = c_t² (1 + ρ_o)²/(c_s (1 + 2ρ_o)²)` and `c_ss = c_s (1 + 2ρ_o)²/(4 (1 + ρ_o)²)` (`Abs.tiltLead`).

Junk values: `c₀/N` with `N ≥ c₀ n^{1/2}/η² > 0`; `√n` at `n ≥ 1`; the square roots of `TiltSizesSpec` do not occur;
`λ' = A' n C_B/τ₀ > 0`, `ε > 0` and `D₁ > 0` under `PeelParams.Valid`, `Abs.Valid` and the hypotheses (`cs`, `ρ_o`
positive).
-/

open Real

namespace BcoDim.Origin

/-- The gradient test's decision: on the product test's event, with `N ≥ c₀ n^{1/2}/η²` estimates a mean, the test
`P ≤ gTest η²` accepts every `g ≤ gLo η` and every accepted `g` is at most `clip η`. -/
def GradDecideSpec : Prop :=
  ∀ (A : Abs) (n N : ℕ) (c0 η g P : ℝ), A.Valid → 1 ≤ n → 0 < c0 → 0 < η → 0 ≤ g →
    c0 * √(n : ℝ) / η ^ 2 ≤ N →
    |P - g ^ 2| ≤ 2 * √(2 * (c0 / N) * g ^ 2 + c0 / N * (n * c0 / N)) →
    (g ≤ A.gLo * η → P ≤ A.gTest * η ^ 2) ∧ (P ≤ A.gTest * η ^ 2 → g ≤ A.clip * η)

/-- The sizes of the tilt: the offset's norm and the three tilt terms of the lead. -/
def TiltSizesSpec : Prop :=
  ∀ (A : Abs) (P : PeelParams) (D1 : ℝ) (E : Type) [SeminormedAddCommGroup E] (o u c p : E),
    A.Valid → P.Valid → 0 < D1 → P.η = A.cp * P.h / D1 → P.D = (1 + A.ρo) * D1 → P.clip = A.clip →
    P.CB = A.CB → P.cs = A.cs →
    ‖o‖ ≤ A.ρo * D1 → ‖u‖ ≤ D1 → ‖c‖ ≤ P.cmax → ‖p‖ ≤ (2 * ‖o‖ + ‖u‖) / P.lam →
    ‖p‖ ≤ (1 + 2 * A.ρo) * D1 / P.lam ∧
      P.lam * ‖c‖ * ‖p‖ ≤ A.ct * P.τ0 ∧
      P.lam * ‖c‖ ^ 2 / P.ε ≤ A.ct ^ 2 * (1 + A.ρo) ^ 2 / (A.cs * (1 + 2 * A.ρo) ^ 2) * P.τ0 ∧
      P.lam * P.ε * ‖p‖ ^ 2 / 4 ≤ A.cs * (1 + 2 * A.ρo) ^ 2 / (4 * (1 + A.ρo) ^ 2) * P.τ0

end BcoDim.Origin
