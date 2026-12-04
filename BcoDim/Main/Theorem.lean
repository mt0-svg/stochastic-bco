/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.TheoremOf
public import BcoDim.Main.BillAsymp
public import BcoDim.Count.RunMain
public import BcoDim.Count.RunBill

@[expose] public section

/-!
# The regret bound at exponent `13/9`

`theoremOct18 : TheoremOct18`: the frozen statement of BcoDim/Theorem.lean, from `theoremOct18_of` at the run of the
count (`Count.run_spec`), the run's bill (`Count.runBill_spec`) and the bill's asymptotics (`Main.billAsymp`).
-/

namespace BcoDim

/-- **The regret bound at exponent `13/9 = 3/2 - 1/18`.** -/
theorem theoremOct18 : TheoremOct18 :=
  Main.theoremOct18_of Count.run_spec Count.runBill_spec Main.billAsymp

end BcoDim
