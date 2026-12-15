/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Read.Main
public import BcoDim.Persp.Read.Screen
public import BcoDim.Persp.Read.Level
public import BcoDim.Persp.Read.Point
public import BcoDim.Persp.Read.Raw

/-!
# Lemma "One read": the screened read

`psRead_spec : PSReadSpec` (BcoDim/Persp/Spec/Read.lean; Lemma F.6 of the paper), assembled by
`ReadAux.psRead_of_specs` from the screen (`ReadAux.screen_spec`), the level on the cut (`ReadAux.level_spec`), the
almost sure bounds (`ReadAux.point_spec`) and the raw moments (`ReadAux.rawValue_spec`, `ReadAux.rawGrad_spec`).
-/

@[expose] public section

namespace BcoDim.Persp

/-- **Lemma "One read"**: biases, second moments and almost sure bounds of the screened read at a point of the cut. -/
theorem psRead_spec : PSReadSpec :=
  ReadAux.psRead_of_specs ReadAux.screen_spec ReadAux.level_spec ReadAux.point_spec ReadAux.rawValue_spec
    ReadAux.rawGrad_spec

end BcoDim.Persp
