/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Final12
public import BcoDim.PMain.Params.Valid
public import BcoDim.PMain.Params.Fail
public import BcoDim.PMain.Params.Bill
public import BcoDim.PRun.LoopFail

/-!
# The theorem at the exponent `17/12` from the perspective solve

`theoremOct12_of_solve`: Theorem "The solve" as a machine (`PSSolveSpec`) gives `TheoremOct12`, with the count
(`runSpecPS`), the point's validity, failure and bill at every large `D` in the middle range (`eventually12_valid`,
`eventually12_fail`, `eventually12_bill` at the constant `PSAt.Bill.CS` and the power `30` of `log(2D/G)`), through
`theoremOct12_of_parts`.
-/

@[expose] public section

namespace BcoDim.PMain

/-- **The theorem at the exponent `17/12` from the perspective solve.** -/
theorem theoremOct12_of_solve (hSolve : Persp.PSSolveSpec) : TheoremOct12 :=
  theoremOct12_of_parts PRun.runSpecPS hSolve eventually12_valid eventually12_fail eventually12_bill

end BcoDim.PMain
