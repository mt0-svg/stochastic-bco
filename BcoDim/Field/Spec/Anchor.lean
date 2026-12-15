/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Link1.Spec
public import BcoDim.Lib.Bandit.Field.Octave

@[expose] public section

/-!
# Interface: the anchor for random losses (link 1 and the anchor alone)

The two statements of the anchor that the 17/12 proof reads (`Link1N`, BcoDim/Link1/Spec.lean, and the octave bound
of the anchor alone, `octaveBound_anchorAloneN`, BcoDim/Anchor/Alone.lean), read for losses drawn at random
(the proof of Theorem "Losses drawn at random" of the paper): the stage runs against the oracle of a random loss `R`, the loss is its mean
`R.mean`, the bill the excess of the mean.

* `Link1NF k C a`: `Link1N k C a` with "every `f ∈ LossB D` and every noise of N3" replaced by "every random loss";
  the frame checks of Rule STOP hold on every path against every random oracle.
* `AnchorAloneF`: the anchor alone bounds the field octave price, `Q^F_D(G) ≤ C D³ log⁸(2D/G)`.

The constants are those of the N3 statements: the noise of a random loss is `1/4`-subgaussian, below the class N3.
-/

namespace BcoDim

open MeasureTheory Real BcoDim.Lib.Bandit BcoDim.Anchor

variable {D : ℕ}

/-- **The first frame** for every random loss: the machine is built before the loss. -/
def Link1NF (k : LGConst) (C : ℝ) (a : ℕ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
  ∃ M : Machine (Euc D) (Euc D) (LinkFrame D),
    (∀ (O : ROracle (Euc D)) (v : Euc D) (ω : M.Ω) (θ : ℕ → O.Θ),
      LinkFrameOK k h (M.out (M.trajF O (M.init v ω) θ M.bound))) ∧
    (M.bound : ℝ) ≤ anchorHorizon k D h + C * log (2 / δ) ^ 2 / h ^ 2 ∧
    ∀ R : RandLoss D, ∀ xo ∈ Metric.closedBall (0 : Euc D) 1,
    (∀ x ∈ Metric.closedBall (0 : Euc D) 1, R.mean xo ≤ R.mean x) →
    (∀ v : Euc D, M.ecostF R.oracle (physBill R.mean) v ≤
      ENNReal.ofReal ((1 + C * log (2 / δ) ^ 2 / (h ^ 2 * anchorHorizon k D h)) *
        (h * anchorHorizon k D h / 2 + 12))) ∧
    ∀ v : Euc D, ‖v‖ ≤ √(D : ℝ) → linkRho k h R.mean xo v ≤ 9.9 →
      M.olawF R.oracle v {fr | ¬ Link1Good k C a h R.mean xo v fr} ≤
        ENNReal.ofReal (C / anchorHorizon k D h + δ)

/-- The anchor alone bounds the field octave price at exponent `3/2` with eight logarithms. -/
def AnchorAloneF : Prop := ∃ C : ℝ, OctaveBoundF (3 / 2) C 8

end BcoDim
