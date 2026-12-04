/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Const.Abs
public import BcoDim.Const.Origin
public import BcoDim.Stage.AntiConc.Gradient

@[expose] public section

/-!
# Interface: the origin with high probability

The procedure of the origin, in the frame. The input `i` (the anchor's output) fixes a frame `fr i : E → X` of the
play space; the loss in the frame is `φ ∘ fr i`, convex and `Λ`-Lipschitz on the finite-dimensional `E` of dimension
`n`, with the minimum `f⋆ i` below it and the anchor's level `F₁(0) ≤ f⋆ + C₁ h` at the frame's origin (the anchor's
mean `m₀`), where `F_s` is the Gaussian smoothing at the scale `s` (`BcoDim.Count.smoothed`) and `M = F_{1/2}` the
kernel. The procedure makes `m₁` candidate rounds, each a descent on `M` from `0` with the target `η` and the gap
`C₁ h` (the descent theorem, with the two-point estimate as oracle at the scale `1/2`, two plays each), followed by
the distance test `‖o‖ ≤ dTest C₁ h/η`, the value test (the median of `J` means of `N_v` differences of a play at
`o + W/2` and a play at `W'/2`, accepted at most `vTest C₁ h`) and the gradient test (the median of `J` products of
two means of `N_g` estimates at `o`, accepted at most `gTest η²`); it returns the first accepted candidate, or `0`
with a flag. Every round makes all its plays, whatever the earlier rounds decided.

`OriginHPSpecN`, under every noise of the class N3, at every admissible input:
* (a) the event `E_o` = {no flag, `‖∇M(o)‖ ≤ clip η`, `M(o) - f⋆ ≤ lo C₁ h`, `‖o‖ ≤ dTest C₁ h/η`} fails with
  probability at most `δ_o`;
* (b) on every path, `‖o‖ ≤ dTest C₁ h/η`, `M(o) - f⋆ ≤ C₁ h + Λ ‖o‖`, and a flagged output is `0`;
* (c) the mean bill is at most `m₁ G C₁ h (2 dMean (S + 1) T⋆ + 4 J N_g dMean + J N_v (dMean + 1))` (the price of
  the origin lemma, item (c), stated in the parameters without rounding).
The machine is fixed before the loss and makes `m₁ (2 (S + 1) T⋆ + 4 J N_g + 2 J N_v)` plays.

Hypotheses beyond the hubs: `O.vVar = A.vVar`, `O.vN = A.vN` (the duplicated fields) and `finrank E = n`.

Junk values: the divisions are by `η > 0`; `δ_o` enters through `ENNReal.ofReal`, positive under `O.Valid`; the
event is measurable or not, the bound holds for the outer measure.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage

namespace BcoDim.Origin

/-- The event `E_o` of an output `p = (o, flag)` of the origin (the origin lemma, item (a)): no flag, the gradient of
the kernel at most `clip η`, the level at most `lo C₁ h`, the distance at most `dTest C₁ h/η`. -/
def OriginEvent (O : OriginParams) (A : Abs) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ψ : E → ℝ) (fstar : ℝ) (p : E × Bool) : Prop :=
  p.2 = false ∧ ‖steinGrad ψ (1 / 2) p.1‖ ≤ A.clip * O.η ∧ smoothed ψ (1 / 2) p.1 - fstar ≤ A.lo * (O.C1 * O.h) ∧
    ‖p.1‖ ≤ A.dTest * (O.C1 * O.h) / O.η

/-- The origin with high probability as a machine: a machine fixed before the loss, of
`m₁ (2 (S + 1) T⋆ + 4 J N_g + 2 J N_v)` plays, whose output `(o, flag)` is in the event `E_o` off probability `δ_o`,
is at distance at most `dTest C₁ h/η` with level at most `C₁ h + Λ ‖o‖` on every path, and whose mean bill is the
price of the origin lemma, item (c). -/
def OriginHPSpecN : Prop :=
  ∀ (X ι E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (O : OriginParams) (A : Abs) (fr : ι → E → X), Measurable (fun p : ι × E => fr p.1 p.2) →
    O.Valid → A.Valid → O.vVar = A.vVar → O.vN = A.vN → Module.finrank ℝ E = O.n →
    ∃ Om : Machine X ι (E × Bool),
      Om.bound ≤ O.m1 * (2 * (O.S + 1) * O.Tst + 4 * O.J * O.Ng + 2 * O.J * O.Nv) ∧
      ∀ (φ : X → ℝ) (b : X → ℝ≥0∞) (adm : Set ι) (fstar : ι → ℝ), Measurable φ → Measurable b →
        (∀ i ∈ adm, ConvexOn ℝ Set.univ (fun x => φ (fr i x))) →
        (∀ i ∈ adm, ∀ x y, |φ (fr i x) - φ (fr i y)| ≤ O.Λ * ‖x - y‖) →
        (∀ i ∈ adm, ∀ x, fstar i ≤ φ (fr i x)) →
        (∀ i ∈ adm, smoothed (fun x => φ (fr i x)) 1 0 ≤ fstar i + O.C1 * O.h) →
        (∀ i ∈ adm, ∀ x, b (fr i x) ≤ ENNReal.ofReal (O.G * (φ (fr i x) - fstar i))) →
        ∀ N ∈ noiseN3, ∀ i ∈ adm,
          Om.olawN N φ i {p | ¬ OriginEvent O A (fun x => φ (fr i x)) (fstar i) p} ≤ ENNReal.ofReal O.δo ∧
          (∀ᵐ p ∂(Om.olawN N φ i), ‖p.1‖ ≤ A.dTest * (O.C1 * O.h) / O.η ∧
            smoothed (fun x => φ (fr i x)) (1 / 2) p.1 - fstar i ≤ O.C1 * O.h + O.Λ * ‖p.1‖ ∧
            (p.2 = true → p.1 = 0)) ∧
          Om.ecostN N φ b i ≤ ENNReal.ofReal (O.m1 * (O.G * (O.C1 * O.h)) *
            (2 * A.dMean * (O.S + 1) * O.Tst + 4 * O.J * O.Ng * A.dMean + O.J * O.Nv * (A.dMean + 1)))

end BcoDim.Origin
