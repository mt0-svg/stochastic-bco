/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.Spec.Run

/-!
# Interface: one good step of the count, pathwise (Lemma "One step" (ii) with (P1), (P2))

The potential `Ψ̂ = A J(ξ) + ‖s - ū‖²/2` (the potential of Lemma "One step" plus `A J(ū)`, so that it is nonnegative) and one
step of the loop at the weights `A`, `A₊ = A + k`: the centre `y` with `(A + k) y = A ξ + k s`, the stage's output `a`,
any solve output `v̂`, `ξ₊ = y + v̂/2`, `s₊ = Π_{K B}(s + k v̂)`. With the exact output `v = vOp a s`, its error
`ε = v̂ - v` and `c = (A₊/2) ∇J(y) - k (ū - s)`:

* `StepGoodSpec`: on the stage's good event (`StageGood`) at an admissible input (`‖a‖ ≤ a_ab`, `‖s‖ ≤ K`),
  `Ψ̂₊ - Ψ̂ ≤ 2 k β_lead + 2 k (b^S_F + b_U) + (A₊/2) (C (b^S_F + 2 b_U) + 2 a_ab b_U)/K + k J(ū) + ⟪ε, c⟫
  + (3 A₊/4) ‖ε‖² - (A₊/8) ‖v‖²`.

The terms: the lead of `vOp`; (P1) `|⟪n, ū - s⟫| ≤ 2 b^S_F + 2 b_U` (`ū/2 ∈ S`, `|⟪n, s⟫| ≤ (2 b_U/K) ‖s‖ ≤ 2 b_U`);
the sign bound of `vOp` at `ν = b^S_F + 2 b_U` (the `V` part of `n` on `S`, `‖w‖ ≤ K` there); (P2)
`⟪Π_U n, Π_U a⟫ ≤ 2 a_ab b_U/K`; the square `‖v + ε‖² ≤ (3/2) ‖v‖² + 3 ‖ε‖²` with `k² ≤ A₊/4`. It is Lemma "One step" (i)
(`BcoDim.PRun.stepPot`) with these bounds, read in the pathwise form of the refereed note on the stage's noise.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.PRun

/-- One good step of the count: Lemma "One step" (ii) with the pathwise bounds (P1) and (P2), for the potential
`A J(ξ) + ‖s - ū‖²/2`. -/
def StepGoodSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : PSParams) (J : E → ℝ) (gJ : E → E)
    (S : Set E) (ub xi0 : E) (vOp : E → E → E),
    P.Valid → PSFrame P J gJ S ub xi0 → VOpHyp P S ub vOp →
    ∀ (A k : ℝ) (ξ s y a vh : E), 0 < A → 0 < k → k ^ 2 ≤ (A + k) / 4 → (A + k) • y = A • ξ + k • s →
      ‖s‖ ≤ P.K → ‖a‖ ≤ P.aAb → StageGood P gJ S y s a →
      (A + k) * J (y + (1 / 2 : ℝ) • vh) + 1 / 2 * ‖BcoDim.Lib.clipBall P.K (s + k • vh) - ub‖ ^ 2 -
          (A * J ξ + 1 / 2 * ‖s - ub‖ ^ 2) ≤
        2 * k * P.blead + 2 * k * (P.bSF + P.bU) +
          (A + k) / 2 * ((P.Csg * (P.bSF + 2 * P.bU) + 2 * P.aAb * P.bU) / P.K) + k * J ub +
          ⟪vh - vOp a s, ((A + k) / 2) • gJ y - k • (ub - s)⟫ + 3 * (A + k) / 4 * ‖vh - vOp a s‖ ^ 2 -
          (A + k) / 8 * ‖vOp a s‖ ^ 2

end BcoDim.PRun
