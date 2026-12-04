/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Top.BillDef
public import BcoDim.Main.Inputs18
public import BcoDim.Exit.Basic

@[expose] public section

/-!
# Interface: the bill of the run against the octave's price

`topBill P` (BcoDim/Main/Top/BillDef.lean) bounds the mean bill of the run of the octave at the point `P`, in the excess
currency: the first link, the plays of the rest of the run at excess at most `2` weighted by the first link's failure,
the origin, the plays after the origin weighted by its failure `δ_o`, the run of the count (tilts, stages and solves on
the good path, and within reach weighted by the run's failure), the final stage from a start within reach of the
comparator weighted by the run's failure, and the final stage. With the exit's twenty runs and comparisons, the octave's price is at most
`G · 20 (topBill P + 200000 m/G)`.

`BillAsympSpec`: at the inputs of the theorem (`inputs18 k C a` with `k` valid and `C ≥ 0`), this price is at most
`C_S n^{26/9} log^s(2n/G)` at every large `n`, uniformly in `G` in the range, for some constants `C_S` and `s`.
-/

open Real

namespace BcoDim.Main

/-- The bill of the run against `n^{26/9} log^s(2n/G)`, at every large `n`, at the inputs of the theorem. -/
def BillAsympSpec : Prop :=
  ∀ (k : Anchor.LGConst) (C : ℝ) (a : ℕ), k.Valid → 0 < k.Chor → 0 ≤ C →
    ∃ (CS : ℝ) (s : ℕ), (inputs18 k C a).Eventually fun P =>
      P.G * (20 * (topBill P + 200000 * Exit.exitM P.G / P.G)) ≤
        CS * (P.n : ℝ) ^ (26 / 9 : ℝ) * log (2 * P.n / P.G) ^ s

end BcoDim.Main
