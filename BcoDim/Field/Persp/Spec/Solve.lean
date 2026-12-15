/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Solve
public import BcoDim.Lib.Bandit.Field.Class

@[expose] public section

/-!
# Interface: the perspective solve against a random oracle (Theorem "The solve" as a machine)

The field form of `PSSolveSpec` (BcoDim/Persp/Spec/Solve.lean; Lemma "Reads of random losses" (d) of the paper). The
machine, the input `PSIn E F`, the cut, the kernel, the exact operation `psV` and the hypotheses (S1) to (S7)
(`PSHyp`) on the frame loss `φ` are those of the N3 statement; `φ` is now the mean of the observations, and (S2) is
read for random losses: a play at `x` returns `O.ev θ x` for the round's parameter `θ`.

* `PSOracleF O φ i`: the oracles of the solve at the input `i = (m, L, f_ref, a, s)`. The observation at every point
  has mean `φ x` and a `1/4`-subgaussian centred part (`ROracle.Centred`); two observations at one point differ by at
  most `1`; every realisation is `5/2`-Lipschitz in the physical coordinates, `|O.ev θ x - O.ev θ y| ≤
  (5/2) |L (x - y)|`. In the run `O.ev θ x = ext (L θ) (m + L x)` (plus a known function of the point) with `ext` the
  radial extension of a loss of `LossB`, which has the three properties.
* `PSSolveSpecF`: the conclusion of `PSSolveSpec`, with the same machine bound and constants, against every oracle of
  `PSOracleF` at every input meeting `PSHyp`.
-/

open MeasureTheory
open scoped ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

/-- The oracles of the solve at the input `i`: centred at `φ` with proxy `1/4`, two observations at one point within
`1`, every realisation `5/2`-Lipschitz in the physical coordinates `m + L x`. -/
structure PSOracleF {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (O : ROracle E) (φ : E → ℝ) (i : PSIn E F) : Prop where
  centred : O.Centred φ (1 / 4)
  range : ∀ (x : E) (θ θ' : O.Θ), |O.ev θ x - O.ev θ' x| ≤ 1
  lip : ∀ (θ : O.Θ) (x y : E), |O.ev θ x - O.ev θ y| ≤ 5 / 2 * ‖i.2.1 (x - y)‖

/-- **Theorem "The solve"** as a machine of the frame: under the parameters' hypotheses and the regime, a machine built
before the loss, of at most `6 N_{j₁}` plays on every path, whose output at every input meeting (S1) to (S7), against
every oracle of `PSOracleF`, has mean within `c/K` of the exact operation and second moment about it at most `c/K`,
and whose expected bill is at most `h (β_B + γ_max + 4 + 3 ℓ Z₊)` times `30 + 2688 j₁² L_{j₁} V K/(c ω²)`. -/
def PSSolveSpecF : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams), P.Valid → P.Regime → Module.finrank ℝ E = P.d →
    ∃ Sv : Machine E (PSIn E F) E, Sv.bound ≤ 6 * P.Nst P.j1 ∧
      ∀ (O : ROracle E) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F), Measurable b → PSHyp P φ b fs i →
        PSOracleF O φ i →
        MemLp id 2 (Sv.olawF O i) ∧
        ‖(∫ x, x ∂(Sv.olawF O i)) - psV P φ i‖ ≤ P.c / P.K ∧
        ∫ x, ‖x - psV P φ i‖ ^ 2 ∂(Sv.olawF O i) ≤ P.c / P.K ∧
        Sv.ecostF O b i ≤ ENNReal.ofReal (P.rate * P.playsBound)

end BcoDim.Persp
