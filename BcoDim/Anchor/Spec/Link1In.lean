/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Statements

@[expose] public section

/-!
# Interface: the inputs of the first frame

What the assembly reads of the anchor to prove the first frame (Theorem 4.6 of the paper): Theorem 4.2 of the paper
(the modified learner), Lemma 4.4 of the paper (the anchor's run), the stopping rule of the anchor (`RuleStopA`) and
Proposition C.1 of the paper (the width in the frame of a cloud, `PropAnchorWidthN`), all four exactly as stated in
`Anchor/Statements.lean` and frozen as interfaces, and the factor identity along the run (`RunFactorInv`, stated here):
the inverse factor `S_t` is the inverse of the factor `A_t` at every round of every path, under the valid constants and
the size conditions. The learner's statements, the stopping rule and the factor identity are proved in the anchor part
of the repository and imported as theorems. The hypothesis of the first frame is `PropAnchorWidthN`.

How the assembly uses them: the first-frame machine runs the anchor at level `h` and selects one of its rounds;
`RunFactorInv` gives the identity `S A = A S = I` of `LinkFrameOK` at the selected state, `RuleStopA` its checks of the
stopping rule, Theorem 4.2 of the paper and Lemma 4.4 of the paper the good event (1a), (1b), and `PropAnchorWidthN` the
width (1c).
-/

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

/-- The factor identity along the run: `S_t A_t = A_t S_t = I` at every round `t` of every path. -/
def RunFactorInv : Prop :=
  ∀ k : LGConst, k.Valid → ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK →
  ∀ (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (t : ℕ),
    ((anchorPar k d n).run φ σ w z t).S.comp ((anchorPar k d n).run φ σ w z t).A =
        ContinuousLinearMap.id ℝ (Euc d) ∧
      ((anchorPar k d n).run φ σ w z t).A.comp ((anchorPar k d n).run φ σ w z t).S =
        ContinuousLinearMap.id ℝ (Euc d)

/-- The input of the first frame under the noise class N3: Proposition C.1 of the paper on a setting of the class. -/
def Link1InputsN : Prop := PropAnchorWidthN

end BcoDim.Anchor
