/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Valid.Count
public import BcoDim.Main.Valid.CountSmall
public import BcoDim.Main.Valid.CountTLim

@[expose] public section

/-!
# The count's inequalities at every large `n`

The limits of the budget at the run's parameters: `cntT_exists` fixes a smallness `t` at which the explicit bounds
of the count's budget, potential and final constant are below `E_max`, `P̄` and `c̄_fin` (from `Abs.LimValid`), the
smallness `CntSmall t` holds at every large `n` (`eventually_cntSmall`), and `count_valid_of` gives the count's
`Valid` there.
-/

namespace BcoDim.Main

/-- The count's inequalities hold at every large `n`, uniformly in `G` in the range. -/
theorem countValid (hP : PosSpec) (hS : SharesSpec) : CountValidSpec := by
  intro I hI
  obtain ⟨t, ht, ht1, hbud, hpot, hcfin⟩ := cntT_exists hI.abs hI.absLim
  obtain ⟨n1, h1⟩ := hP I hI
  obtain ⟨n2, h2⟩ := eventually_cntSmall hP hS hI ht ht1
  refine ⟨max n1 n2, fun n hn G hG => ?_⟩
  exact Point.count_valid_of (P := ⟨I, n, G⟩) hI.abs hI.absLim (h1 n (le_of_max_le_left hn) G hG)
    (h2 n (le_of_max_le_right hn) G hG) hbud hpot hcfin

end BcoDim.Main
