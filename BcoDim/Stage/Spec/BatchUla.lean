/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Defs

@[expose] public section

/-!
# Interface: the stage, Lemma 4.5 of the paper, in the form of the stage hypothesis

The stage hypothesis of the accelerated method of Section "The accelerated method" of version 1.2 of the paper (for the far body of a threshold oracle),
which Lemma 4.5 of the paper proves.

A stage is a machine from a centre `y` to a point `x̄`, playing frame points against the loss `φ`
of the octave. With `m` the Gibbs mean of `f̂ = smoothed φ s` (Count/Defs.lean) and `e = ĝ - ∇Φ(y) = (m(y) - x̄)/γ`,
`ĝ = -x̄/γ`:

* `plays`: at most `stagePlays P = 4 M (⌈T⌉ + B₀)` plays (`2 M T_B` steps of `B₀` antithetic pairs, `T_B = T/B₀`
  rounded up);
* `good`: for a centre `y` with `Φ(y) - f⋆ ≤ 4G` and a subspace `S` of dimension at most `K + 1`, both fixed before the
  plays, off an event of probability `p_st`: `|⟪e, p⟫| ≤ b_F G` for every `p ∈ K_out`, `D ‖Π_S e‖ ≤ b_S G` and
  `‖x̄‖ ≤ 12 R`, with `b_F = 0.0085`, `b_S = 0.001` (Lemmas D.2 to D.5 of the paper, with Markov's
  inequality on item 3).
  The far body lies in `3D B₂`: with `e = e^f + e^b`, the stage bounds `sup_{K_out} |⟪e^f, p⟫|` by `G/160` (the
  padding scaled to `3D`) and `‖e^b‖` by `3G/(4000 D)`, so `b_F = 1/160 + 9/4000 = 0.0085` on `K_out` (the bound
  `0.007` holds at points of norm at most `D`). The accelerated method of Section "The accelerated method" of version 1.2 of the paper closes with
  `0.0085` at the comparator as well
  (`P_k ≤ 7.82 D²` against the invariant `8.85 D²`, the output at most `0.3378 G ≤ 0.34 G`, the sign lemma at
  `0.0105 G ≤ τ₀`);
* `cost`: the bill of Lemma 4.5 of the paper with the factor `1 + 2/T_B` of its check, bounded by
  `(3/10)‖w‖²/γ` for `T_B ≥ 10`: the mean excess of the plays over `f⋆` is at most
  `f̂(y + w) - f⋆ + (3/10)‖w‖²/γ + G/(3 C₀)` for every `w`. Its two consequences in the stage hypothesis,
  `2.5(Φ(y) - f⋆) + G` at `w = m(y)` and `G + ‖v - y‖²/(2γ)` at `w = v - y`, are derived from Lemma 4.2 of the paper
  and the frame hypotheses.

The stage lemma asks for a stage under the regime (R) (`Regime`), chosen from the parameters
alone, before the loss,
the comparator and the set `K_out` (a learner does not know them), and good for every stage frame (`StageFrame`: the
loss and `K_out` with the padding, the part of `OctFrame` a stage reads, so that it serves the octaves whether or
not a comparator exists; `OctFrame.toStageFrame`) with
`p_st = (R/D)²/(32 K)`: the stages of a run fail with probability at most `(R/D)²/32 ≤ 1/32`, and the plays billed
off the good event, at most `G(1 + 1513 (D/R)²)` each, cost in mean as those on it (`K p_st = O((R/D)²)`, by Markov's
inequality on the second moment of item 3, the term (b2) of `Regime` at the share `1/64`; item 6 at the confidence
`n^{-2}`, the term (e)). The failure probabilities that decay in `n` (`n^{-5}` in item 4, `n^{-2}` and `e^{-cn}` in
item 6) need explicit lower bounds on `n`, which the regime must supply.

The class (N3): `StageSpecN` and `LemmaStageN` ask the same of a stage under every noise `N ∈ noiseN3`, the stage being
fixed before the noise; the calibrated stage of Algorithm 4.4 of the paper plays at most
`stagePlaysN P = 4 stagePlays P` times (twice the steps at the step `η/2`, twice the rounds of a step for the
calibration pairs), and `p_st`, the accuracies, `StageFrame` and the bound per play are those above (Appendix D of the
paper).

Junk values: `P.γ⁻¹` reads `R²/G > 0` under the regime; `olawN` applied to a set that is not measurable is its outer
measure, an upper bound for the probability of the event; `K` is a natural number at least `1` when `D ≥ R > 0`.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count

/-- The number of plays of a stage, `4 M (⌈T⌉ + B₀)`. -/
noncomputable def stagePlays (P : OctParams) : ℕ := 4 * P.M * (⌈P.T⌉₊ + P.B0)

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The good event of a stage at a centre with Gibbs mean `my`, for the subspace `S` and the accuracies `bF`, `bS`:
with `e = (my - x̄)/γ`, `|⟪e, p⟫| ≤ b_F G` on `K_out`, `D ‖Π_S e‖ ≤ b_S G` and `‖x̄‖ ≤ 12 R`. -/
def StageGood (P : OctParams) (bF bS : ℝ) (Kout : Set E) (my : E) (S : Submodule ℝ E) (xbar : E) : Prop :=
  (∀ p ∈ Kout, |⟪P.γ⁻¹ • (my - xbar), p⟫| ≤ bF * P.G) ∧
    P.D * ‖S.starProjection (P.γ⁻¹ • (my - xbar))‖ ≤ bS * P.G ∧ ‖xbar‖ ≤ 12 * P.R

/-- The part of the octave frame that a stage reads: the loss (convex, `(5/2) C_L n^{-1/2}`-Lipschitz, at least
`ψs`) and the far body `K_out` (holding `0`, inside `3D B₂`, with the padding condition). No comparator and no start:
a stage serves the octaves whether or not a comparator exists. -/
structure StageFrame (P : OctParams) (φ : E → ℝ) (ψs : ℝ) (Kout : Set E) : Prop where
  dim : Module.finrank ℝ E = P.n
  convex : ConvexOn ℝ Set.univ φ
  lip : ∀ x y, |φ x - φ y| ≤ 5 / 2 * P.CL / Real.sqrt P.n * ‖x - y‖
  lower : ∀ y, ψs ≤ φ y
  kout_zero : (0 : E) ∈ Kout
  kout_ball : Kout ⊆ Metric.closedBall 0 (3 * P.D)
  kout_bdd : Bornology.IsBounded Kout
  padding : P.Cpad * (BcoDim.Lib.gaussianWidth Kout (ProbabilityTheory.stdGaussian E) +
    P.D * Real.sqrt (2 * Real.log 128)) / Real.sqrt (P.C0 * P.n) ≤ P.R

omit [BorelSpace E] in
/-- An octave frame is a stage frame. -/
lemma OctFrame.toStageFrame {P : OctParams} {φ : E → ℝ} {ψs : ℝ} {v x0 : E} {Kout : Set E}
    (h : OctFrame P φ ψs v x0 Kout) : StageFrame P φ ψs Kout :=
  ⟨h.dim, h.convex, h.lip, h.lower, h.kout_zero, h.kout_ball, h.kout_bdd, h.padding⟩

end

/-! ### The class (N3) -/

/-- The number of plays of the calibrated stage, `16 M (⌈T⌉ + B₀)`: four times `stagePlays` (twice the steps at the
step `η/2`, twice the rounds of a step for the calibration pairs). -/
noncomputable def stagePlaysN (P : OctParams) : ℕ := 4 * stagePlays P

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The stage hypothesis for the machine `St` under every noise of the class (N3): the good event and the bill hold
for each
`N ∈ noiseN3`, the machine being fixed before the noise. -/
structure StageSpecN (P : OctParams) (pst : ℝ) (φ : E → ℝ) (ψs : ℝ) (Kout : Set E)
    (St : BcoDim.Lib.Bandit.Machine E E E) : Prop where
  plays : St.bound ≤ stagePlaysN P
  good : ∀ N ∈ noiseN3, ∀ (y : E) (S : Submodule ℝ E), Module.finrank ℝ S ≤ P.K + 1 →
    freeEnergy (smoothed φ P.s) P.ν P.γ y - ψs ≤ 4 * P.G →
    St.olawN N φ y {xbar | ¬ StageGood P 0.0085 0.001 Kout (gibbsMean (smoothed φ P.s) P.ν P.γ y) S xbar} ≤
      ENNReal.ofReal pst
  cost : ∀ N ∈ noiseN3, ∀ y w : E, St.ecostN N φ (octBill φ ψs) y ≤
    (stagePlaysN P : ℝ≥0∞) *
      ENNReal.ofReal (smoothed φ P.s (y + w) - ψs + 3 / 10 * ‖w‖ ^ 2 / P.γ + P.G / (3 * P.C0))

end

/-- The stage lemma in the class (N3): in the regime (R), one stage, chosen from the
parameters alone, serves every stage frame under every noise of the class, with failure probability `(R/D)²/(32 K)`. -/
def LemmaStageN : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (P : OctParams), Regime P →
    ∃ St : BcoDim.Lib.Bandit.Machine E E E, ∀ (φ : E → ℝ) (ψs : ℝ) (Kout : Set E),
      StageFrame P φ ψs Kout → StageSpecN P ((P.R / P.D) ^ 2 / (32 * P.K)) φ ψs Kout St

end BcoDim.Count
