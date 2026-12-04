/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow

@[expose] public section

/-!
# The exponents of the parameters and the balance of the bill

The parameters of the run are powers of the dimension `n` times polylogarithms. `Exponents` holds the powers:

* `a`: the peel's strength, `A' = n^a`;
* `q`: the padding of the stage's length, `M C₀ = n^{2q}`;
* `ρ`: the stage's radius `R₀ = n^{1/2 + ρ}`, so `K = D/R₀ = n^{1/2 - ρ}` stages, and the stage's shares are `n^{-ρ}`;
* `k`: the probe scale `κ = n^k`;
* `g`: the top of the stage's range of `G`, `G = n^{-g}`;
* `δ`: the raise; the bound on the price of an octave is `n^{3 - 2δ}` and on the regret `D^{3/2 - δ}`.

Each row of the bill is `n` to a linear form in the fields, up to logarithms. `Exponents.Valid` asks every row to be at
most the price exponent `3 - 2δ`, and the calibration of the peel by the width bound. The rows are those of the bill
of the run with the leaderless peel, variant B: the anchor (link 1), the stages, the final stage, the solve at the
levels of a run (base level, sign terms, pure noise in its budget form, change term), the solve's burn-in (term A), the
linear term of its level (term B), the third term of its bound, and the solves off the good event.

`exps18` is the point of the raise to `δ = 1/18`; `exps18_valid` checks the rows there, and `exps18_regret` gives the
regret exponent `13/9`. A raise writes another instance; a raise that changes a row's term changes that row.
-/

namespace BcoDim

/-- The exponents of the parameters of the run, as powers of the dimension. -/
structure Exponents where
  /-- The peel's strength `A' = n^a`. -/
  a : ℚ
  /-- The padding of the stage's length, `M C₀ = n^{2q}`. -/
  q : ℚ
  /-- The stage's radius `R₀ = n^{1/2 + ρ}`; the shares are `n^{-ρ}`. -/
  ρ : ℚ
  /-- The probe scale `κ = n^k`. -/
  k : ℚ
  /-- The top of the stage's range of `G`, `G = n^{-g}`. -/
  g : ℚ
  /-- The raise: the price exponent is `3 - 2δ`. -/
  δ : ℚ

namespace Exponents

variable (E : Exponents)

/-- The exponent of the bound on the price of an octave. -/
def price : ℚ := 3 - 2 * E.δ

/-- The exponent of the dimension in the regret bound. -/
def regret : ℚ := 3 / 2 - E.δ

/-- The anchor (link 1): `n³/κ`. -/
def anchorRow : ℚ := 3 - E.k

/-- The stages: `K` stages of `4 M T` plays at excess `O(G)`, `M C₀ κ² n R₀ D`. -/
def stagesRow : ℚ := 5 / 2 + 2 * E.k + 2 * E.q + E.ρ

/-- The final stage: `T_fin` plays at excess `O(G)`, `C₀ κ² R₀² n / G²` plays. -/
def finalRow : ℚ := 2 + 2 * E.k + 2 * E.q + 2 * E.ρ

/-- The plays of the solves of a run in units of `h²`: `N₀ h² ≍ n R₀² K`. -/
def solvePlays : ℚ := 5 / 2 + E.ρ

/-- The solve at the base level of each stage, `K (M(o) - f⋆) ≤ K C_l h`. -/
def solveBaseRow : ℚ := E.solvePlays + (1 / 2 - E.ρ) - E.k

/-- The solve at the sign terms of the levels, `(λ'²/κ_f) G²/R₀²`. -/
def solveSignRow : ℚ := E.solvePlays + (E.a - 2 * E.ρ) - E.k

/-- The solve at the pure noise of the levels, budget form. -/
def solveNoiseRow : ℚ := E.solvePlays + (E.a - 2 * E.ρ) - E.k

/-- The solve at the change term of the levels (Cauchy and Schwarz). -/
def solveChangeRow : ℚ := E.solvePlays + (E.a - E.q - 5 * E.ρ / 2 + 1 / 4) - E.k

/-- The solve's burn-in, term A of Proposition G.5 (e) of the paper: `K A' n² / κ`. -/
def termARow : ℚ := E.a + 5 / 2 - E.ρ - E.k

/-- The linear term of the solve's level, term B of Proposition G.5 (e) of the paper, through the levels of
the plays above the minimiser's (in the proof of Lemma G.1 of the paper):
`K^{3/2} A' n² / κ`. -/
def termBRow : ℚ := E.a + 11 / 4 - 3 * E.ρ / 2 - E.k

/-- The third term of Proposition G.5 (e) of the paper at the top of the range,
`K A' n κ G² / R₀²` at `G = n^{-g}`. -/
def termThreeRow : ℚ := E.a + 1 / 2 - 3 * E.ρ + E.k - 2 * E.g

/-- The solves off the good event, whose probability is `O(1/n)`. -/
def offSolveRow : ℚ := 2 + E.a - 2 * E.ρ - E.k

/-- The exponents of a run whose bill is at most `n^{3 - 2δ}` up to logarithms. -/
structure Valid : Prop where
  calibration : 1 / 2 ≤ E.a + E.q
  k_nonneg : 0 ≤ E.k
  q_nonneg : 0 ≤ E.q
  ρ_nonneg : 0 ≤ E.ρ
  ρ_le : E.ρ ≤ 1 / 2
  anchor : E.anchorRow ≤ E.price
  stages : E.stagesRow ≤ E.price
  final : E.finalRow ≤ E.price
  solveBase : E.solveBaseRow ≤ E.price
  solveSign : E.solveSignRow ≤ E.price
  solveNoise : E.solveNoiseRow ≤ E.price
  solveChange : E.solveChangeRow ≤ E.price
  termA : E.termARow ≤ E.price
  termB : E.termBRow ≤ E.price
  termThree : E.termThreeRow ≤ E.price
  offSolve : E.offSolveRow ≤ E.price

end Exponents

/-- The point of the raise to `δ = 1/18` (the main theorem): `A' = n^{1/2}`, no padding, `R₀ = n^{2/3}`,
`κ = n^{1/9}`, the stage's range up to `G = n^{-4/9}`. -/
def exps18 : Exponents where
  a := 1 / 2
  q := 0
  ρ := 1 / 6
  k := 1 / 9
  g := 4 / 9
  δ := 1 / 18

theorem exps18_valid : exps18.Valid := by
  constructor <;>
    norm_num [exps18, Exponents.price, Exponents.anchorRow, Exponents.stagesRow, Exponents.finalRow,
      Exponents.solvePlays, Exponents.solveBaseRow, Exponents.solveSignRow, Exponents.solveNoiseRow,
      Exponents.solveChangeRow, Exponents.termARow, Exponents.termBRow, Exponents.termThreeRow,
      Exponents.offSolveRow]

theorem exps18_regret : exps18.regret = 13 / 9 := by
  norm_num [exps18, Exponents.regret]

end BcoDim
