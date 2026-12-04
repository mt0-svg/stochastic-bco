/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Params

@[expose] public section

/-!
# Interface: the orders of the parameters of the run

Each statement says that a parameter of `Main.Point` lies between two explicit bounds at every large `n`, uniformly in
`G` in the range, for every valid input. They are the bricks of `params_valid`: every inequality of `Point.Valid`
follows from them by algebra and by the absorption of the powers of `ℓ = log(n/G)` (`Inputs.eventually_polylog_le`).

* `LevelSpec`: `0 < h` and `C₁ h ≤ 1`.
* `AnchorLogSpec`: `1 ≤ ℓ` and `ℓ/2 ≤ log(2n/h₁) ≤ 2ℓ`.
* `HorizonSpec`: `2 ≤ n₁` and `log n₁ ≤ 20ℓ`.
* `DepthSpec`: `n ≤ D₁ ≤ c n ℓ²`.
* `RadiusConstSpec`: `c_R0 ≤ c_R ≤ c_R0 (1 + C_w 2^{a_w} ℓ^{a_w})`.
* `RatioSpec`: `r = (C₀ n)^{1/2}/(n^ρ c_R)` and `1 ≤ r`.
* `StagesSpec`: `8√2 r ≤ K ≤ 8√2 r + 1`.
* `RelaxSpec`: `M ≥ 6`, `M ≥ log(4·10⁴ r)`, `e^M ≥ 4.07 (C₀ n)^{1/2}/(30√2)` and `M ≤ 3ℓ`.

Junk values: on the range `G > 0`, so `ℓ`, `h`, `h₁` are the intended reals; `log` of a nonpositive number does not
occur once `n ≥ 3` (each statement holds only eventually).
-/

open Real

namespace BcoDim.Main

/-- The level: `0 < h` and `C₁ h ≤ 1` (since `h = n^k G/hDen ≤ n^{k-g}/hDen` and `k < g`). -/
def LevelSpec : Prop :=
  ∀ I : Inputs, I.Valid → I.Eventually fun P => 0 < P.h ∧ P.A.C1 * P.h ≤ 1

/-- The anchor's logarithm: `1 ≤ ℓ` and `ℓ/2 ≤ log(2n/h₁) ≤ 2ℓ`, with `2n/h₁ = (4 hDen/C₁) n^{1-k}/G`. -/
def AnchorLogSpec : Prop :=
  ∀ I : Inputs, I.Valid → I.Eventually fun P =>
    1 ≤ P.ell ∧ P.ell / 2 ≤ log (2 * P.n / P.h1) ∧ log (2 * P.n / P.h1) ≤ 2 * P.ell

/-- The anchor's horizon: `2 ≤ n₁` and `log n₁ ≤ 20ℓ`. -/
def HorizonSpec : Prop :=
  ∀ I : Inputs, I.Valid → I.Eventually fun P => 2 ≤ P.n1 ∧ log (P.n1 : ℝ) ≤ 20 * P.ell

/-- The anchor's depth: `n ≤ D₁ ≤ c n ℓ²` for a constant `c`. -/
def DepthSpec : Prop :=
  ∀ I : Inputs, I.Valid → ∃ c : ℝ, 0 < c ∧
    I.Eventually fun P => (P.n : ℝ) ≤ P.D1 ∧ P.D1 ≤ c * P.n * P.ell ^ 2

/-- The radius constant: `c_R0 ≤ c_R ≤ c_R0 (1 + C_w 2^{a_w} ℓ^{a_w})`. -/
def RadiusConstSpec : Prop :=
  ∀ I : Inputs, I.Valid → I.Eventually fun P =>
    P.A.cR0 ≤ P.cR ∧ P.cR ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw * P.ell ^ P.aw)

/-- The ratio `r = D/R₀ = (C₀ n)^{1/2}/(n^ρ c_R)`, at least one. -/
def RatioSpec : Prop :=
  ∀ I : Inputs, I.Valid → I.Eventually fun P =>
    P.r = √(P.C0 * P.n) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR) ∧ 1 ≤ P.r

/-- The number of stages: `8√2 r ≤ K ≤ 8√2 r + 1`. -/
def StagesSpec : Prop :=
  ∀ I : Inputs, I.Valid → I.Eventually fun P =>
    8 * √2 * P.r ≤ (P.K : ℝ) ∧ (P.K : ℝ) ≤ 8 * √2 * P.r + 1

/-- The relaxation times: `M ≥ 6`, `M ≥ log(4·10⁴ r)`, `e^M ≥ 4.07 (C₀ n)^{1/2}/(30√2)` and `M ≤ 3ℓ`. -/
def RelaxSpec : Prop :=
  ∀ I : Inputs, I.Valid → I.Eventually fun P =>
    6 ≤ P.Mb ∧ log (40000 * P.r) ≤ P.Mb ∧ 4.07 * √(P.C0 * P.n) / (30 * √2) ≤ exp (P.Mb : ℝ) ∧
      (P.Mb : ℝ) ≤ 3 * P.ell

end BcoDim.Main
