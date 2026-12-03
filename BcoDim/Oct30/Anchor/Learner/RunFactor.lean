/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Anchor.Learner.PsiB
public import BcoDim.Oct30.Width.Run
public import BcoDim.Oct30.Interfaces.Anchor.Link1In

@[expose] public section

/-!
# The factors of the run are inverse to each other

At every state of the run of `A(1/2, d^{1/2})`, `S A = I` and `A S = I`, for any loss, noise and sequences: the first
state has `A = σ₁ I`, `S = σ₁⁻¹ I`, and each step multiplies `A` on the right by `sqrtInvFactor c w` and `S` on the
left by `sqrtFactor c w`, inverse to each other when `StepOK c w` (`Learner/Factor.lean`). The step condition holds at
every round because `|c| (1 + ‖w‖²) ≤ ȳ ≤ 1/(4d)` (`Width.Blk.abs_precCoef_mul_le`, `Width.Blk.ybar_le`), and
`ȳ ≤ 1/(4d)` is the step bound of P1 (`p1Step`), which needs `R4` and `R6` of `LGConst.Valid` only. So no hypothesis
`ȳ < 1` is added: the size conditions and `2 ≤ n` enter only through the block `Width.Blk`.
-/

namespace BcoDim.Oct30.Anchor

open BcoDim.Oct30.Width

/-- `S A = I` and `A S = I` along the run (the statement `RunFactorInv` of link 1). -/
theorem run_factor_inv : ∀ k : LGConst, k.Valid → ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK →
    ∀ (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (t : ℕ),
      ((anchorPar k d n).run φ σ w z t).S.comp ((anchorPar k d n).run φ σ w z t).A =
          ContinuousLinearMap.id ℝ (Euc d) ∧
        ((anchorPar k d n).run φ σ w z t).A.comp ((anchorPar k d n).run φ σ w z t).S =
          ContinuousLinearMap.id ℝ (Euc d) := by
  intro k hk d n hd hn hs φ σ w z t
  have hb : Blk k d n := blk_of_p1Step p1Step hk hd hn hs
  exact ⟨ContinuousLinearMap.ext fun x => hb.run_SA φ σ w z t x,
    ContinuousLinearMap.ext fun x => hb.run_AS φ σ w z t x⟩

/-- The statement `RunFactorInv` of link 1 (`Interfaces/Anchor/Link1In.lean`). -/
theorem runFactorInv : RunFactorInv := run_factor_inv

end BcoDim.Oct30.Anchor
