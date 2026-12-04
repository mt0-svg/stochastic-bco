/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Valid.Pos
public import BcoDim.Main.Valid.StageRegime
public import BcoDim.Main.Valid.StageFail
public import BcoDim.Main.Valid.Origin
public import BcoDim.Main.Valid.Tilt
public import BcoDim.Main.Valid.CountValid
public import BcoDim.Main.Valid.Bridge

@[expose] public section

/-!
# The parameters of the run are valid at every large `n`

`params_valid`: for every valid input, at every large `n`, uniformly in `G` in the range, the parameters of the run
satisfy every component's inequalities, the stages' failure budget and the facts of the solve's bridge to the count
(`Point.Valid`), assembled by `params_valid_of` from the components.
-/

namespace BcoDim.Main

/-- The parameters of the run are valid at every large `n`, uniformly in `G` in the range, for every valid input. -/
theorem params_valid : ParamsValidSpec :=
  params_valid_of (stageRegime posSpec (sharesSpec posSpec)) (stageFail posSpec)
    (peelValid posSpec (sharesSpec posSpec)) (solveValid posSpec (sharesSpec posSpec)) (originValid posSpec)
    (tiltValid posSpec) (countValid posSpec (sharesSpec posSpec)) (solveBridge posSpec (sharesSpec posSpec))

end BcoDim.Main
