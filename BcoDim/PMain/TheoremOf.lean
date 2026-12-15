/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Run
public import BcoDim.PMain.Range

/-!
# The theorem at the exponent `17/12` from the run's facts at every large dimension

`theoremOct12_of_eventually`: if `RunAt12 C s D G` holds at every large `D` uniformly in `G` in the middle range
(`Eventually12`), the regret bound at the exponent `17/12` holds (`theoremOct12_of_run` at `c₁ = 1/30`).
-/

@[expose] public section

namespace BcoDim.PMain

/-- **The theorem at the exponent `17/12` from the run's facts at every large dimension.** -/
theorem theoremOct12_of_eventually {CS : ℝ} {s : ℕ} (h : Eventually12 (RunAt12 CS s)) : TheoremOct12 := by
  obtain ⟨D0, h0⟩ := h
  exact theoremOct12_of_run (c1 := c1R) (by norm_num [c1R]) (D0 := D0)
    fun D hD _ G _ _ hexp hGD => h0 D hD G ⟨hexp, hGD⟩

end BcoDim.PMain
