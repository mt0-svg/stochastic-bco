/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.EReal.Inv

@[expose] public section

/-!
# The constants of item 3 of the stage at the moment `2q`

Explicit functions of `q` (BcoDim/Stage/Mom/Spec.lean states what each one bounds):

* `cLip r = 2 e^{1/2} (2r)!`, the moment of order `2r` of a centred `1`-Lipschitz function of a standard Gaussian;
* `cNorm r = 4^r (1 + cLip r)`, the moment of order `2r` of the norm of a standard Gaussian, in units of `n^r`;
* `cPair q = 4^q (cLip (2q) + cNorm (2q) + 1)`, the moment of order `2q` of the error of one antithetic pair, in units of
  `(L² n)^q`;
* `cBatch q = (2·4^q/q)^q`, the moment of order `2q` of a sum of `B` independent centred vectors, in units of `B^q`
  times the moment of one;
* `momK q = 2 (4^q)^q cBatch q cPair q / 24^q`, the moment of order `2q` of the gap of item 3, in units of
  `m₃^{2q}`, `m₃ = (75 C_L² η γ)^{1/2}`.

`cBatch 0` divides by zero; it is read only at `q ≥ 1`.
-/

namespace BcoDim.Stage.Mom

/-- `cLip r = 2 e^{1/2} (2r)!`. -/
noncomputable def cLip (r : ℕ) : ℝ := 2 * Real.exp (1 / 2) * (2 * r).factorial

/-- `cNorm r = 4^r (1 + cLip r)`. -/
noncomputable def cNorm (r : ℕ) : ℝ := 4 ^ r * (1 + cLip r)

/-- `cPair q = 4^q (cLip (2q) + cNorm (2q) + 1)`. -/
noncomputable def cPair (q : ℕ) : ℝ := 4 ^ q * (cLip (2 * q) + cNorm (2 * q) + 1)

/-- `cBatch q = (2·4^q/q)^q`. -/
noncomputable def cBatch (q : ℕ) : ℝ := (2 * 4 ^ q / q) ^ q

/-- `momK q = 2 (4^q)^q cBatch q cPair q / 24^q`. -/
noncomputable def momK (q : ℕ) : ℝ := 2 * ((4 : ℝ) ^ q) ^ q * cBatch q * cPair q / 24 ^ q

end BcoDim.Stage.Mom
