/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Interfaces.Count.Frame2
public import BcoDim.Oct30.Count.Defs

@[expose] public section

/-!
# Interface: Lemma 7.7 of the paper, the oracle of the top octave

Lemma 7.7 of the paper as the assembly reads it: the threshold oracle
`O : Machine E (Θ × E) (Bool × E)` that `OctFParamN` takes at the top octave.

**The top octave (the instantiation of Theorem 6.3 of the paper).** Range (c) of Theorem 1.1 of the paper
(Theorem 2.12), dimension `D`, accuracy `G` with `G < D^{-7/15}`, `κ = D^{1/15}`, `κ₂ = D^{11/30}`.
* Before the octave: link 1 at the level `h₁ = κ G/80` (`topH1`) gives the first frame `fr₁ = (m₁, A₁, S₁)` with
  depth `D₁ = topD1`; the level `λ_t` is read from the cloud `m₁ + A₁ W`; Lemma 4.8 of the paper (`Frame2N`)
  at the level
  `h₂ = 5 κ₂ G/(2 c_E)` (`topH2`, so that `2 c_E h₂ = h⋆ = 5 κ₂ G`) and the gauge radius `r_z = 1.1 D₁` gives the
  second frame `fr = (m⋆, L⋆, S⋆)`. The parameter of the octave is `θ = (fr₁, λ_t, fr)` (`TopParam D`), all in the
  physical coordinates.
* The space: `E = Euc D`, the coordinates `z` of the first frame (the physical point of `z` is `m₁ + A₁ z`).
* The loss: `φ(z) = e(m₁ + A₁ z)`, `e = ext f`, with no constant factor (`topLoss`); `C_L = √2`, since `e` is
  `5/2`-Lipschitz and `|A₁| ≤ (2/D)^{1/2}` (Rule STOP). The lower bound `ψ⋆ = f(x°)`.
* A read of `φ` at `z` is one physical play at `x = m₁ + A₁ z` (played at `retr x`, since `physOracle f x = f(retr x)`)
  with unit noise, plus the known term `β(max(1, |x|))`: the octave machine is simulated by `PMachine.simulate`
  (Model/PSimulate.lean) with `A_θ z = m₁ + A₁ z`, `h_θ z = β(max(1, |m₁ + A₁ z|))`, `r = 1`, `σ = 0`; its
  physical bill `physBill f (m₁ + A₁ z) = (f(retr x) - f(x°))₊` is at most `octBill φ f(x°) z`.
* The parameters `P : OctParams`: `n = D`, `G = G`, `s = 1/κ`, `D = D₁`, `R = R₀`, `C_L = √2`; the comparator
  `u = (1 - 1/κ) z°`, `z° = S₁(x° - m₁)` (`topComp`); the start `x₀ = (1 - 1/κ) S₁(c - m₁)` for the supplied centre `c`;
  `w₀ = z⋆ = S₁(m⋆ - m₁)`, so the directions the octave asks are orthogonal to `z⋆` (`topDir`); the far body
  `K_out = {z : |z| ≤ 3 D₁, φ(z) ≤ λ_t + 2 κ₂ G}` (`topKout`).

So the oracle plays points `z` of the first frame's coordinates against `φ` with unit noise; its inner procedures
(the octaves of the small-`G` case in the squeezed coordinates `y'` of the second frame, the black-box leader of
Lemma 7.6 of the paper) reach `φ` through `PMachine.simulate` with maps read from `θ` and the direction (for instance
`y' ↦ S₁(T_E retr(T_E⁻¹(m⋆ + L⋆ B_g y' - m₁)))` with the known terms `c_E β` and the hinges added to the read),
which `S₁ A₁ = A₁ S₁ = I` (link 1, on every path) makes exact: `φ(S₁ (x - m₁)) = e(x)`.

**The events on which it is asked** (`FaLeaderHyp`): the first frame's identities and Rule STOP (on every path of
link 1), the second frame's identities `S⋆ L⋆ = L⋆ S⋆ = I` and gauge bound `N(L⋆ y) ≤ (2/D)^{1/2} |y|`
(`Frame2PathOK`, on every path of Lemma 4.8 of the paper), (1a) and the first half of (1b) of the first frame at the
level `h₁`, the level `E e(m₁ + A₁ W) + 3.5 h₁ ≤ λ_t ≤ E e(m₁ + A₁ W) + 4.5 h₁` (`λ_t = λ_ref + 2 h₁'`
with `λ_ref` within `h₁'/4` of the mean, `h₁' = 2 h₁ = κ G/40`), `ρ₁ ≤ 1/100` for the second run
(regime: `e(m₁) - f(x°) ≤ 2 h₁` and `κ/κ₂ = D^{-3/10}`; the assembly checks it), and `Frame2Good`.

**What it gives**, from `D₀` on, for `exp(-D^{c₁}) ≤ G < D^{-7/15}` (the range of Case S, `c₁ > 0`
provided with the constants) and `0 < δ_L < 1`: one machine `O`, with `θ` and the
direction in its input, of bound at most `C_b D⁵ log^c(2D/(δ_L G))/G²` (the assembly bills the runs off the good events
by it); at every `θ` of the events, the threshold oracle with `c_p = 2` on the directions of `topDir θ`, and its
bill `C_o D^{23/8} log^c(2D/(δ_L G))/(κ₂ G)` at every direction (the expected price of the paper divided by `G`; off
`topDir θ` the oracle may stop at once).

`FaLeaderN3` is the statement of Lemma 7.7 of the paper under every noise of the class N3 (Model/N3/Class.lean):
`ThresholdOracleN` and the bill for every `N ∈ noiseN3`, the machine being built before the noise;
`OctFParamN` takes it.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30

open Anchor Count

variable {D : ℕ}

/-- The parameter of the top octave: the first frame, the level `λ_t`, the second frame (physical coordinates). -/
abbrev TopParam (D : ℕ) := LinkFrame D × ℝ × LinkFrame D

/-- `κ = D^{1/15}`. -/
noncomputable def topKappa (D : ℕ) : ℝ := (D : ℝ) ^ (1 / 15 : ℝ)

/-- `κ₂ = D^{11/30}`. -/
noncomputable def topKappa2 (D : ℕ) : ℝ := (D : ℝ) ^ (11 / 30 : ℝ)

/-- The level of link 1 at the top, `h₁ = κ G/80`. -/
noncomputable def topH1 (D : ℕ) (G : ℝ) : ℝ := topKappa D * G / 80

/-- The level of the second anchor, `h₂ = 5 κ₂ G/(2 c_E)`. -/
noncomputable def topH2 (D : ℕ) (G : ℝ) : ℝ := 5 * topKappa2 D * G / (2 * frameCE)

/-- The depth `D₁` of the first frame. -/
noncomputable def topD1 (k : LGConst) (D : ℕ) (G : ℝ) : ℝ := (anchorPar k D (anchorHorizon k D (topH1 D G))).D1

/-- The loss of the top octave in the first frame's coordinates, `φ(z) = e(m₁ + A₁ z)`. -/
noncomputable def topLoss (f : Euc D → ℝ) (θ : TopParam D) (z : Euc D) : ℝ := ext f (θ.1.1 + θ.1.2.1 z)

/-- The comparator of the top octave, `u = (1 - 1/κ) S₁(x° - m₁)`. -/
noncomputable def topComp (xo : Euc D) (θ : TopParam D) : Euc D :=
  (1 - 1 / topKappa D) • θ.1.2.2 (xo - θ.1.1)

/-- The far body of the top octave, `K_out = {z : |z| ≤ 3 D₁, φ(z) ≤ λ_t + 2 κ₂ G}`. -/
def topKout (k : LGConst) (G : ℝ) (f : Euc D → ℝ) (θ : TopParam D) : Set (Euc D) :=
  {z | ‖z‖ ≤ 3 * topD1 k D G ∧ topLoss f θ z ≤ θ.2.1 + 2 * topKappa2 D * G}

/-- The directions the oracle answers: orthogonal to `z⋆ = S₁(m⋆ - m₁)`. -/
def topDir (θ : TopParam D) : Set (Euc D) := {g | ⟪θ.1.2.2 (θ.2.2.1 - θ.1.1), g⟫ = 0}

/-- The events of the two frames and of the level on which Lemma 7.7 of the paper is asked. -/
structure FaLeaderHyp (k : LGConst) (C : ℝ) (a : ℕ) (G : ℝ) (f : Euc D → ℝ) (xo : Euc D) (θ : TopParam D) :
    Prop where
  inv : θ.1.2.2.comp θ.1.2.1 = ContinuousLinearMap.id ℝ (Euc D) ∧
    θ.1.2.1.comp θ.1.2.2 = ContinuousLinearMap.id ℝ (Euc D)
  stop : ∀ x : Euc D, ‖ContinuousLinearMap.adjoint θ.1.2.1 x‖ ^ 2 ≤ 2 / D * ‖x‖ ^ 2
  mean : ∫ w, ext f (θ.1.1 + θ.1.2.1 w) ∂(gam D) ≤ f xo + 2 * topH1 D G
  depth : ‖θ.1.2.2 (xo - θ.1.1)‖ ≤ topD1 k D G
  level : ∫ w, ext f (θ.1.1 + θ.1.2.1 w) ∂(gam D) + 3.5 * topH1 D G ≤ θ.2.1 ∧
    θ.2.1 ≤ ∫ w, ext f (θ.1.1 + θ.1.2.1 w) ∂(gam D) + 4.5 * topH1 D G
  rho : frame2Rho k (topH2 D G) f xo θ.1.1 ≤ 1 / 100
  frame2 : Frame2Good k C a (topH2 D G) (1.1 * topD1 k D G) θ.1 f xo θ.2.2
  path2 : Frame2PathOK (1.1 * topD1 k D G) θ.1 θ.2.2

/-- **Lemma 7.7 of the paper** at the top octave under every noise of the class N3:
  the oracle `ThresholdOracleN` and its
bill for every `N ∈ noiseN3`, the machine being built before the loss and the noise. -/
def FaLeaderN3 (k : LGConst) (C : ℝ) (a : ℕ) : Prop :=
  ∃ (Co Cb : ℝ) (c D0 : ℕ) (c1 : ℝ), 0 < c1 ∧ ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, 0 < G →
  G < (D : ℝ) ^ (-(7 / 15 : ℝ)) → Real.exp (-(D : ℝ) ^ c1) ≤ G →
  ∀ δL : ℝ, 0 < δL → δL < 1 →
  ∃ O : Machine (Euc D) (TopParam D × Euc D) (Bool × Euc D),
    (O.bound : ℝ) ≤ Cb * (D : ℝ) ^ 5 * log (2 * D / (δL * G)) ^ c / G ^ 2 ∧
    ∀ P : OctParams, P.n = D → P.G = G → P.D = topD1 k D G →
    ∀ f ∈ LossB D, ∀ xo ∈ Metric.closedBall (0 : Euc D) 1, (∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) →
    ∀ θ : TopParam D, FaLeaderHyp k C a G f xo θ →
      ThresholdOracleN P 2 δL (topLoss f θ) (topComp xo θ) (topKout k G f θ) (topDir θ)
          (O.comap (Prod.mk θ) measurable_prodMk_left) ∧
        ∀ N ∈ noiseN3, ∀ g : Euc D, O.ecostN N (topLoss f θ) (octBill (topLoss f θ) (f xo)) (θ, g) ≤
          ENNReal.ofReal (Co * (D : ℝ) ^ (23 / 8 : ℝ) * log (2 * D / (δL * G)) ^ c / (topKappa2 D * G))

end BcoDim.Oct30
