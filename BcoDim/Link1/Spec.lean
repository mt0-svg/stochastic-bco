/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Statements
public import BcoDim.Lib.Bandit.N3.Play

@[expose] public section

/-!
# Interface: the first frame and the three-halves regret bound in machine form

Two statements that the assembly proves from the anchor's interfaces and that the counting part reads.

* `Link1 k C a` (Theorem 3.7 of the paper, with the stopping rule), for a loss `f ∈ LossB D` read with unit
  noise: one machine, built before the loss, from a point `v` fixed before the run to a frame `(m, A, S)` (the centre
  of the selected cloud, its factor, `Σ = A Aᵀ`, and the inverse factor `S`). On every path the frame passes the
  checks of the stopping rule and `S A = A S = I` (`LinkFrameOK`).
  For a minimiser `xo` on the ball and an input `v` with
  `‖v‖ ≤ D^{1/2}` and `ρ_v ≤ 9.9`, except with probability `C/n₁ + δ`, (1a) to (1c) hold (`Link1Good`); the expected
  bill, from every input `v`, is the anchor's, `h n₁/2 + 12`, times `1 + C log²(2/δ)/(h² n₁)` for the selection, and
  the machine plays at most `n₁ + C log²(2/δ)/h²` times on every path. `n₁ = anchorHorizon k D h`,
  `D₁ = (anchorPar k D n₁).D1`, `ρ_v = η n₁ (φ(v) - φ(xo))/F_max` with `φ = anchorLoss f` (`linkRho`). The second
  frame is this statement for the loss `ε`, read through `simulate`.
* `RegThreeHalvesN C s` (the three-halves regret bound, the black box `B` of the accelerated method of Section "The accelerated method" of version 1.2 of the
  paper), in machine form:
  for every `D ≥ 1` and `T ≥ 2`, one machine whose first `T` plays have expected physical regret at most
  `C D^{3/2} T^{1/2} log^s(2DT)` on every loss of `LossB D`.

`Link1N` and `RegThreeHalvesN` are the same statements under every noise of the class N3 (BcoDim/Lib/Bandit/N3/Class.lean), the
machine being built before the loss and the noise.
-/

open MeasureTheory Real

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim

open Anchor

/-- The frame handed on by link 1: centre `m`, factor `A` (covariance `A Aᵀ`), inverse factor `S`. -/
abbrev LinkFrame (D : ℕ) := Euc D × L D × L D

variable {D : ℕ}

/-- `ρ_v = η n₁ (φ(v) - φ(xo))/F_max` for the anchor's loss `φ = (2/5) ext f` at level `h`. -/
noncomputable def linkRho (k : LGConst) (h : ℝ) (f : Euc D → ℝ) (xo v : Euc D) : ℝ :=
  (anchorPar k D (anchorHorizon k D h)).eta * anchorHorizon k D h * (anchorLoss f v - anchorLoss f xo) /
    (anchorPar k D (anchorHorizon k D h)).Fmax

/-- What holds on every path: the checks of Rule STOP (`Σ ⪯ (2/D) I`, `tr Σ⁻¹ ≤ Σ_max⁻¹`, `|m| ≤ r⋆`) and
`S A = A S = I`. -/
def LinkFrameOK (k : LGConst) (h : ℝ) (fr : LinkFrame D) : Prop :=
  (anchorPar k D (anchorHorizon k D h)).StopOK ⟨fr.1, fr.2.1, fr.2.2, 0⟩ ∧
    fr.2.2.comp fr.2.1 = ContinuousLinearMap.id ℝ (Euc D) ∧ fr.2.1.comp fr.2.2 = ContinuousLinearMap.id ℝ (Euc D)

/-- The good event of link 1: (1a) the cloud's mean of `e = ext f` is within `2h` of `f(xo)` (the anchor at level `h`,
the selection within `h/4`);
(1b) `xo` at whitened depth at most `D₁` and `v` at most `(1 + ρ_v)^{1/2} D₁`; (1c) for every `ℓ₀ ≥ f(xo)` the cut
level set `{e ≤ ℓ₀} ∩ {|S(y - m)| ≤ D₁}` has Gaussian width at most `C log^a(2D/h) ((ℓ₀ - f(xo))/h + 1) D` in the
frame. -/
def Link1Good (k : LGConst) (C : ℝ) (a : ℕ) (h : ℝ) (f : Euc D → ℝ) (xo v : Euc D) (fr : LinkFrame D) : Prop :=
  ∫ w, ext f (fr.1 + fr.2.1 w) ∂(gam D) - f xo ≤ 2 * h ∧
  ‖fr.2.2 (xo - fr.1)‖ ≤ (anchorPar k D (anchorHorizon k D h)).D1 ∧
  ‖fr.2.2 (v - fr.1)‖ ≤ √(1 + linkRho k h f xo v) * (anchorPar k D (anchorHorizon k D h)).D1 ∧
  ∀ l0 : ℝ, f xo ≤ l0 →
    gaussianWidth (cutFrame (anchorPar k D (anchorHorizon k D h)) (ext f) l0 ⟨fr.1, fr.2.1, fr.2.2, 0⟩) (gam D) ≤
      C * log (2 * D / h) ^ a * ((l0 - f xo) / h + 1) * D

/-- **The first frame** under every noise of the class N3: the machine is built before the loss and the noise. -/
def Link1N (k : LGConst) (C : ℝ) (a : ℕ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
  ∃ M : Machine (Euc D) (Euc D) (LinkFrame D),
    (∀ (ℓ : Euc D → ℝ) (v : Euc D) (ω : M.Ω) (z : ℕ → ℝ), LinkFrameOK k h (M.out (M.final ℓ (M.init v ω) z))) ∧
    (M.bound : ℝ) ≤ anchorHorizon k D h + C * log (2 / δ) ^ 2 / h ^ 2 ∧
    ∀ f ∈ LossB D, ∀ xo ∈ Metric.closedBall (0 : Euc D) 1, (∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) →
    ∀ N ∈ noiseN3,
    (∀ v : Euc D, M.ecostN N (physOracle f) (physBill f) v ≤
      ENNReal.ofReal ((1 + C * log (2 / δ) ^ 2 / (h ^ 2 * anchorHorizon k D h)) *
        (h * anchorHorizon k D h / 2 + 12))) ∧
    ∀ v : Euc D, ‖v‖ ≤ √(D : ℝ) → linkRho k h f xo v ≤ 9.9 →
      M.olawN N (physOracle f) v {fr | ¬ Link1Good k C a h f xo v fr} ≤ ENNReal.ofReal (C / anchorHorizon k D h + δ)

/-- The three-halves regret bound in machine form under every noise of the class N3. -/
def RegThreeHalvesN (C : ℝ) (s : ℕ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ T : ℕ, 2 ≤ T → ∃ M : Machine (Euc D) Unit (Euc D),
    ∀ f ∈ LossB D, ∀ N ∈ noiseN3, M.elvalN N (physOracle f) (physBill f) T () ≤
      ENNReal.ofReal (C * (D : ℝ) ^ (3 / 2 : ℝ) * √(T : ℝ) * log (2 * D * T) ^ s)

end BcoDim
