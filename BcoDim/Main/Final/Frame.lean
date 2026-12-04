/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Final.Bill
public import BcoDim.Main.Frame

@[expose] public section

/-!
# The final stage of the run on the loss in the frame

At a valid point `P`, for the loss in the frame `φ = frameLoss f fr` on `Euc n` (`f ∈ LossB n`, the frame passing the
checks of the stopping rule, `f⋆ = f(x°)` at the minimiser `x°` of `f` on the ball): `φ` is convex,
`Λ`-Lipschitz and at least `f⋆` (BcoDim/Main/Frame.lean), so the final stage `finalM (finalPar P)` at the stages'
parameters has, under every noise of the class N3, with `Φ = freeEnergy (smoothed φ s) ν γ`:

* `finHyp_frameLoss`: the hypotheses `FinHyp` of its analysis;
* `frameLoss_final_value`: `E[φ(x) - f⋆] ≤ Φ(c) - f⋆ + (0.02 G + 4(Φ(c) - f⋆))/200 + 0.04 G` when
  `Φ(c) - f⋆ ≤ 0.8 G`;
* `frameLoss_final_bill_good`: the bill at most `0.64 G T` when `Φ(c) - f⋆ ≤ 0.29 G`;
* `frameLoss_final_bill_far`: the bill at most `G T (0.07 + 91 (D/R₀)²)` within `55 D` of a comparator `u` with
  `f̂(u) - f⋆ ≤ G/40`.
-/

open MeasureTheory
open scoped ENNReal

namespace BcoDim.Main

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count

variable {P : Point} {f : Euc P.n → ℝ} {fr : LinkFrame P.n} {k : Anchor.LGConst} {h : ℝ} {xo : Euc P.n}

/-- The hypotheses of the final stage's analysis for the loss in the frame. -/
theorem finHyp_frameLoss (hP : P.Valid) (hf : f ∈ LossB P.n) (hok : LinkFrameOK k h fr) (hxo : f xo = minB f) :
    FinHyp P.stage.toOctParams (finalPar P) (frameLoss f fr) (f xo) P.Λ :=
  finHyp_finalPar hP (finrank_euclideanSpace_fin) (frameLoss_convex hf) (frameLoss_lip hf hok)
    (frameLoss_ge hf hxo)

/-- **The value of the final stage on the loss in the frame**, from a centre with `Φ(c) - f⋆ ≤ 0.8 G`:
`E[φ(x) - f⋆] ≤ Φ(c) - f⋆ + (0.02 G + 4(Φ(c) - f⋆))/200 + 0.04 G`, under every noise of the class N3. -/
theorem frameLoss_final_value (hP : P.Valid) (hf : f ∈ LossB P.n) (hok : LinkFrameOK k h fr) (hxo : f xo = minB f)
    {c : Euc P.n} (hc : freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ c - f xo ≤ 0.8 * P.G)
    {N : NoiseSeq} (hN : N ∈ noiseN3) :
    ∫⁻ x, ENNReal.ofReal (frameLoss f fr x - f xo)
        ∂((finalM (finalPar P) P.stage.toOctParams).olawN N (frameLoss f fr) c) ≤
      ENNReal.ofReal (freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ c - f xo +
        (0.02 * P.G + 4 * (freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ c - f xo)) / 200 +
          0.04 * P.G) :=
  finalPar_value hP (finrank_euclideanSpace_fin) (frameLoss_convex hf) (frameLoss_lip hf hok) (frameLoss_ge hf hxo)
    hc hN

/-- **The bill of the final stage on the loss in the frame from a good centre**: at most `0.64 G T` when
`Φ(c) - f⋆ ≤ 0.29 G`, under every noise of the class N3. -/
theorem frameLoss_final_bill_good (hP : P.Valid) (hf : f ∈ LossB P.n) (hok : LinkFrameOK k h fr)
    (hxo : f xo = minB f) {c : Euc P.n}
    (hc : freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ c - f xo ≤ 0.29 * P.G)
    {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (finalM (finalPar P) P.stage.toOctParams).ecostN N (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) c ≤
      ENNReal.ofReal (0.64 * P.G * (finalPar P).T) :=
  finalPar_bill_good hP (finrank_euclideanSpace_fin) (frameLoss_convex hf) (frameLoss_lip hf hok)
    (frameLoss_ge hf hxo) hc hN

/-- **The bill of the final stage on the loss in the frame within reach of a comparator** `u` with
`f̂(u) - f⋆ ≤ G/40` and `‖u - c‖ ≤ 55 D`: at most `G T (0.07 + 91 (D/R₀)²)`, under every noise of the class N3. -/
theorem frameLoss_final_bill_far (hP : P.Valid) (hf : f ∈ LossB P.n) (hok : LinkFrameOK k h fr)
    (hxo : f xo = minB f) {c u : Euc P.n} (hfu : smoothed (frameLoss f fr) P.stage.s u - f xo ≤ P.G / 40)
    (hu : ‖u - c‖ ≤ 55 * P.D) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (finalM (finalPar P) P.stage.toOctParams).ecostN N (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) c ≤
      ENNReal.ofReal (P.G * (finalPar P).T * (0.07 + 91 * (P.D / P.R0) ^ 2)) :=
  finalPar_bill_far hP (finrank_euclideanSpace_fin) (frameLoss_convex hf) (frameLoss_lip hf hok)
    (frameLoss_ge hf hxo) hfu hu hN

end BcoDim.Main
