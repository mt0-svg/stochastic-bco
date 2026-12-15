/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Near.Step
public import BcoDim.Lib.Bandit.Field.Class

@[expose] public section

/-!
# The step of the near stage against a random oracle

Field port of Near/Step.lean. The step machine `nearStep` is a fixed schedule of `2m` reads (`fixedRead`) at the points
`NearPar.pt`, which the state and the seed fix, followed by the update `NearPar.upd`. Its definitions and its geometry
(the retraction, the extension, the projection) read no noise and no semantics, so Near/Step.lean supplies them by
name. The statements that read the observations of a step against a random oracle are in Field/Near/Iter.lean.
-/
