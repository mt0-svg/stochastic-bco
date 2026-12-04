/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.N3.Item34
public import BcoDim.Stage.Spec.Lift

@[expose] public section

/-!
# Interface: item 3 of the calibrated stage at the moment `p`

Item 3 of the calibrated stage at (R') (the stage lemma, item 3, by the moment bound of the stage: the one-step moment
inequality, the batch moment bound, the Lp bound of the finite-difference coupling, then Markov's inequality at the
moment `p`): at fixed coins and noise `ζ`, the second-half means of the stage and of the chain with the exact gradient
and the same noise differ by more than `b₃ γG/D` with probability at most
`(Λ_q m₃/(b₃ γG/D))^p` (`StageParams.item3Fail`).

`Item3MomSpec S` is that statement at the parameters `S`. It holds only for a factor `Λ_q` above the constant of the
batch moment bound and of the Lp bound of the finite-difference coupling at the moment `p` (an inequality on `Λ_q` and
`p` alone, to be added to `Regime'` with the proof); the lift of the stage (`lemmaStage'_of_item3`) takes it as a
hypothesis.
-/

open MeasureTheory

namespace BcoDim.Stage

open BcoDim.Count

/-- Item 3 at the moment `p`: the stage's and the exact-gradient chain's means differ by more than `b₃ γG/D` with
probability at most `item3Fail`, at every coins and noise `ζ`. -/
def Item3MomSpec (S : StageParams) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (φ : E → ℝ) (ψs : ℝ) (Kout : Set E), StageFrame' S φ ψs Kout →
    ∀ (ζ : ℕ → N3.ZetaN S.B0) (y : E),
      (Measure.pi fun k : Fin (N3.nstepsN S.toOctParams) => N3.inLaw (E := E) S.toOctParams ζ k)
        {ω | S.γ * S.G * S.b3 / S.D < ‖N3.outN S.toOctParams (N3.stXN S.toOctParams φ) y ω -
          N3.outN S.toOctParams (N3.tildeXN S.toOctParams φ) y ω‖} ≤ ENNReal.ofReal S.item3Fail

end BcoDim.Stage
