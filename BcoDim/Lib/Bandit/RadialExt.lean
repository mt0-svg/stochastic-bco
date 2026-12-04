/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Game

@[expose] public section

/-!
# Interface: Lemma 2.2 of the paper for the radial extension `ext`

Lemma 2.2 of the paper (the radial extension) at `ρ = L = 1`,
for the extension `ext f x = f (retr x) + betaR (max 1 ‖x‖)`
of `BcoDim.Lib.Bandit.Game`: for `f` convex and
`1`-Lipschitz on the closed unit ball, (i) `ext f = f` on the ball, (ii) `ext f` is convex on `ℝ^D`, (iii) it is
`5/2`-Lipschitz on `ℝ^D`, (iv) `ext f x ≥ f (retr x) + 2 (‖x‖ - 1)` for `‖x‖ ≥ 1`.

The anchor's learner runs on `(2/5) ext f` (Algorithm 4.1 of the paper): a round plays `retr x`, observes `f`
there plus noise, and adds `betaR (max 1 ‖x‖)`. Items (i) and (iv) give the same minimum and minimisers and the
comparison of the physical excess with the extension's.

Junk values: none; `max 1 ‖x‖ ≥ 1`, so `retr` divides by a positive number and `betaR` reads `t ≥ 1`.
-/

open Metric

namespace BcoDim.Lib.Bandit

/-- Lemma 2.2 of the paper at `ρ = L = 1`, items (i) to (iv). -/
def RadialExtFacts : Prop :=
  ∀ (D : ℕ) (f : Euc D → ℝ), f ∈ LossB D →
    (∀ x ∈ closedBall (0 : Euc D) 1, ext f x = f x) ∧
    ConvexOn ℝ Set.univ (ext f) ∧
    LipschitzWith (5 / 2) (ext f) ∧
    ∀ x : Euc D, 1 ≤ ‖x‖ → f (retr x) + 2 * (‖x‖ - 1) ≤ ext f x

end BcoDim.Lib.Bandit
