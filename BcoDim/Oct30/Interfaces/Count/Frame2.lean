/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Interfaces.Model.Link1

@[expose] public section

/-!
# Interface: Lemma 4.8 of the paper, the second anchor

Lemma 4.8 of the paper as the assembly reads it: one machine, built before the loss, from the first frame
`fr₁ = (m₁, A₁, S₁)` to the second frame `fr = (m⋆, L⋆, S⋆)`, in the physical coordinates. The assembly runs it after
the first frame and the level `λ_t`; Lemma 7.7 of the paper reads its good event `Frame2Good`.

The ellipsoid `E'' = m₁ + T_E B₂` is written through its gauge `N(y) = (|y|²/18 + |S₁ y|²/(2 r²))^{1/2}`
(`ellGauge`; `r = r_z = 1.1 D₁` at the top): `E'' = {x : N(x - m₁) ≤ 1}`. For every `T_E` with `|T_E⁻¹ y| = N(y)`
the extension `E₂(x) = c_E e₂(T_E⁻¹(x - m₁))`, `e₂ = ext ε`, is
`e(m₁ + (x - m₁)/max(1, N(x - m₁))) + c_E β(max(1, N(x - m₁)))` (`ellExt`), whatever `T_E`: the statement names no
square root. The machine computes one, measurably in `fr₁` (for instance `T_E = (I/18 + S₁ᵀ S₁/(2 r²))^{-1/2}`), and
is the parametric simulation (`PMachine.simulate`, Model/PSimulate.lean) of the machine of the first frame (Theorem 4.7
of the paper, at the level `h₂` and the input `w = 0`) with parameter `fr₁`: the play `w` is
played at `m₁ + T_E (retr w)`, its read is fed as `(y + β(max(1, |m₁ + T_E retr w|)))/c_E + (1 - c_E⁻²)^{1/2} ξ`, and
the output `(m_w, A_w, S_w)` is sent to `(m₁ + T_E m_w, T_E A_w, S_w T_E⁻¹)`. A physical play there is billed at most
`c_E` times the bill of `ε` once `x°` lies in `E''`, which is the hypothesis of the bill; off it the machine's bound
(the length of link 1) bills the run.

The statements, for the constants `k` of the anchor and `C`, `a` of link 1:

* `Frame2PathOK`: on every path, `S⋆ L⋆ = L⋆ S⋆ = I` and `N(L⋆ y) ≤ (2/D)^{1/2} |y|` (the stopping rule in the
  coordinates `w`, through `|T_E⁻¹ T_E u| = |u|`).
* `Frame2Good` ((2a) to (2c) of the proof): `E E₂(m⋆ + L⋆ W) - f(x°) ≤ 2 c_E h₂` and `N(m⋆ - m₁) ≤ 1.1`;
  `|S⋆(x° - m⋆)| ≤ D⋆` and `|S⋆(m₁ - m⋆)| ≤ (1 + ρ₁)^{1/2} D⋆` (`ρ₁ = frame2Rho`, the `ρ` of link 1 at `w = 0`);
  for every `ℓ₀ ≥ f(x°)` the cut level set of `E₂` has width at most
  `C log^a(2D/h₂) ((ℓ₀ - f(x°))/(c_E h₂) + 1) D` in the frame. `D⋆` and `n₂` are the depth and the horizon of the
  anchor at the level `h₂` (`h₂ = h⋆/c_E`, `h⋆ = 5 κ₂ G` at the top).
* The machine: its bound, its bill when `x° ∈ E''`, and `P(¬ Frame2Good) ≤ C/n₂ + δ` when `x° ∈ E''` and
  `ρ₁ ≤ 9.9`.
* `Frame2N`: the same under every noise of the class N3 (Model/N3/Class.lean), the machine being built before the
  noise.
-/

open MeasureTheory Real

namespace BcoDim.Oct30

open Anchor

variable {D : ℕ}

/-- `c_E = (15/2) √2`: `‖T_E‖ ≤ 3 √2` and `e` is `5/2`-Lipschitz, so `ε = e(m₁ + T_E ·)/c_E` is `1`-Lipschitz. -/
noncomputable def frameCE : ℝ := 15 / 2 * √2

/-- The gauge of the ellipsoid `E''` about its centre: `N(y) = (|y|²/18 + |S₁ y|²/(2 r²))^{1/2}`. -/
noncomputable def ellGauge (r : ℝ) (S : L D) (y : Euc D) : ℝ := √(‖y‖ ^ 2 / 18 + ‖S y‖ ^ 2 / (2 * r ^ 2))

/-- The extension `E₂` of `e = ext f` off `E'' = {x : N(x - m₁) ≤ 1}`:
`E₂(x) = e(m₁ + (x - m₁)/max(1, N(x - m₁))) + c_E β(max(1, N(x - m₁)))`. -/
noncomputable def ellExt (r : ℝ) (fr₁ : LinkFrame D) (f : Euc D → ℝ) (x : Euc D) : ℝ :=
  ext f (fr₁.1 + (max 1 (ellGauge r fr₁.2.2 (x - fr₁.1)))⁻¹ • (x - fr₁.1)) +
    frameCE * betaR (max 1 (ellGauge r fr₁.2.2 (x - fr₁.1)))

/-- `ρ₁ = η n₂ (2/5) (e(m₁) - f(x°))/(c_E F_max)`: the `ρ` of link 1 for the loss `ε` at the input `w = 0`, since
`ε(0) - ε(w°) = (e(m₁) - f(x°))/c_E`. -/
noncomputable def frame2Rho (k : LGConst) (h₂ : ℝ) (f : Euc D → ℝ) (xo m₁ : Euc D) : ℝ :=
  (anchorPar k D (anchorHorizon k D h₂)).eta * anchorHorizon k D h₂ * (2 / 5 * ((ext f m₁ - f xo) / frameCE)) /
    (anchorPar k D (anchorHorizon k D h₂)).Fmax

/-- What holds on every path of the second anchor: `S⋆ L⋆ = L⋆ S⋆ = I` and `N(L⋆ y) ≤ (2/D)^{1/2} |y|`. -/
def Frame2PathOK (r : ℝ) (fr₁ fr : LinkFrame D) : Prop :=
  fr.2.2.comp fr.2.1 = ContinuousLinearMap.id ℝ (Euc D) ∧ fr.2.1.comp fr.2.2 = ContinuousLinearMap.id ℝ (Euc D) ∧
    ∀ y : Euc D, ellGauge r fr₁.2.2 (fr.2.1 y) ≤ √(2 / (D : ℝ)) * ‖y‖

/-- The good event of Lemma 4.8 of the paper, (2a) to (2c),
  for the second frame `fr = (m⋆, L⋆, S⋆)` relative to the first
frame `fr₁`, the gauge radius `r` and the level `h₂`. -/
def Frame2Good (k : LGConst) (C : ℝ) (a : ℕ) (h₂ r : ℝ) (fr₁ : LinkFrame D) (f : Euc D → ℝ) (xo : Euc D)
    (fr : LinkFrame D) : Prop :=
  ∫ w, ellExt r fr₁ f (fr.1 + fr.2.1 w) ∂(gam D) - f xo ≤ 2 * frameCE * h₂ ∧
  ellGauge r fr₁.2.2 (fr.1 - fr₁.1) ≤ 1.1 ∧
  ‖fr.2.2 (xo - fr.1)‖ ≤ (anchorPar k D (anchorHorizon k D h₂)).D1 ∧
  ‖fr.2.2 (fr₁.1 - fr.1)‖ ≤ √(1 + frame2Rho k h₂ f xo fr₁.1) * (anchorPar k D (anchorHorizon k D h₂)).D1 ∧
  ∀ l0 : ℝ, f xo ≤ l0 →
    gaussianWidth (cutFrame (anchorPar k D (anchorHorizon k D h₂)) (ellExt r fr₁ f) l0 ⟨fr.1, fr.2.1, fr.2.2, 0⟩)
        (gam D) ≤ C * log (2 * D / h₂) ^ a * ((l0 - f xo) / (frameCE * h₂) + 1) * D

/-- **Lemma 4.8 of the paper** under every noise of the class N3: the machine is built before the loss and the noise. -/
def Frame2N (k : LGConst) (C : ℝ) (a : ℕ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ r : ℝ, 0 < r → ∀ h₂ : ℝ, 0 < h₂ → h₂ ≤ 1 / 10 → ∀ δ : ℝ, 0 < δ → δ < 1 →
  ∃ M : Machine (Euc D) (LinkFrame D) (LinkFrame D),
    (∀ (ℓ : Euc D → ℝ) (fr₁ : LinkFrame D) (ω : M.Ω) (z : ℕ → ℝ),
      Frame2PathOK r fr₁ (M.out (M.final ℓ (M.init fr₁ ω) z))) ∧
    (M.bound : ℝ) ≤ anchorHorizon k D h₂ + C * log (2 / δ) ^ 2 / h₂ ^ 2 ∧
    ∀ f ∈ LossB D, ∀ xo ∈ Metric.closedBall (0 : Euc D) 1, (∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) →
    ∀ N ∈ noiseN3, ∀ fr₁ : LinkFrame D, ellGauge r fr₁.2.2 (xo - fr₁.1) ≤ 1 →
      M.ecostN N (physOracle f) (physBill f) fr₁ ≤
          ENNReal.ofReal (frameCE * ((1 + C * log (2 / δ) ^ 2 / (h₂ ^ 2 * anchorHorizon k D h₂)) *
            (h₂ * anchorHorizon k D h₂ / 2 + 12))) ∧
        (frame2Rho k h₂ f xo fr₁.1 ≤ 9.9 →
          M.olawN N (physOracle f) fr₁ {fr | ¬ Frame2Good k C a h₂ r fr₁ f xo fr} ≤
            ENNReal.ofReal (C / anchorHorizon k D h₂ + δ))

end BcoDim.Oct30
