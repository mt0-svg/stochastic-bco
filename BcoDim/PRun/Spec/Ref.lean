/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Origin.Tests

/-!
# Interface: the reference value of the perspective run

Lemma "Reference value" of route PS, as a schedule of Gaussian pairs (the value test of the origin, `BcoDim.Origin.valTest`, read at
one point): `J N` pairs at `W/2` and `W'/2` in the frame `fr (ix p)` (both reads of a pair about the frame's centre
`0`), numbered `(g, k)` by `finProdFinEquiv`; the statistic is the median of the `J` group means of the pair averages
`(y₊ + y₋)/2` (`refStat`). A group of `N` pairs is a group of `2N` reads of Lemma "Reference value".

* `RefDevSpec`: off `e^{-J/8}`, the statistic is within `2 (v/N)^{1/2}` of `F_{1/2}(0)`, the loss in the frame
  smoothed at scale `1/2` and read at `0`, for `v ≥ 1 + L²/2` when the loss in the frame is `L`-Lipschitz, under every
  noise of the class N3.
* `RefBillSpec`: the mean bill is that of `2 J N` plays at the level `F_{1/2}(0)`.

Junk values: `N > 0` in `RefDevSpec` (the group means divide by `N`); `√(v/N)` with `v > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Origin

namespace BcoDim.PRun

variable {X κ ι E : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace κ] [MeasurableSpace ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The average `(y₊ + y₋)/2` of the two reads of a pair. -/
noncomputable def avgObs (u : (E × E) × (ℝ × ℝ)) : ℝ := (u.2.1 + u.2.2) / 2

/-- The reference value's statistic: the median of the `J` group means of the pair averages. -/
noncomputable def refStat (J N : ℕ) (u : Fin (J * N) → (E × E) × (ℝ × ℝ)) : ℝ :=
  med fun g : Fin J => (∑ k : Fin N, avgObs (u (finProdFinEquiv (g, k)))) / N

/-- The reference reads: `J N` pairs at `W/2` and `W'/2` about `0` in the frame `fr (ix p)`, output `refStat`. -/
noncomputable def refTest (J N : ℕ) {fr : ι → E → X} (hfr : Measurable fun p : ι × E => fr p.1 p.2)
    {ix : κ → ι} (hix : Measurable ix) (hstat : Measurable (refStat (E := E) J N)) : Machine X κ ℝ :=
  pairRead (fun _ : Fin (J * N) => (stdGaussian E).prod (stdGaussian E))
    (measurable_gaussQ (x₀ := fun _ : κ => (0 : E)) (x₁ := fun _ : κ => (0 : E)) hfr hix measurable_const
      measurable_const (1 / 2))
    (G := fun _ u => refStat J N u) (hstat.comp measurable_snd)

end BcoDim.PRun

namespace BcoDim.PRun

/-- The statistic is measurable. -/
def RefStatMeasurableSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (J N : ℕ), Measurable (refStat (E := E) J N)

/-- Lemma "Reference value"'s deviation: off `e^{-J/8}`, the reference value is within `2 (v/N)^{1/2}` of `F_{1/2}(0)`. -/
def RefDevSpec : Prop :=
  ∀ (X κ ι E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace κ] [MeasurableSpace ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (J N : ℕ), 0 < N → ∀ (fr : ι → E → X) (hfr : Measurable fun p : ι × E => fr p.1 p.2) (ix : κ → ι)
    (hix : Measurable ix) (hstat : Measurable (refStat (E := E) J N)) (L v : ℝ), 0 ≤ L → 1 + L ^ 2 / 2 ≤ v →
    ∀ (φ : X → ℝ), Measurable φ → ∀ Nz ∈ noiseN3, ∀ p : κ,
      (∀ x y, |φ (fr (ix p) x) - φ (fr (ix p) y)| ≤ L * ‖x - y‖) →
      (refTest J N hfr hix hstat).olawN Nz φ p
          {s | 2 * Real.sqrt (v / N) < |s - smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0|} ≤
        ENNReal.ofReal (Real.exp (-(J : ℝ) / 8))

/-- Lemma "Reference value"'s bill: `2 J N` plays, each at mean level `F_{1/2}(0)`. -/
def RefBillSpec : Prop :=
  ∀ (X κ ι E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace κ] [MeasurableSpace ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (J N : ℕ) (fr : ι → E → X) (hfr : Measurable fun p : ι × E => fr p.1 p.2) (ix : κ → ι)
    (hix : Measurable ix) (hstat : Measurable (refStat (E := E) J N)) (L G fstar : ℝ), 0 ≤ L → 0 ≤ G →
    ∀ (Nz : NoiseSeq) (φ : X → ℝ) (b : X → ℝ≥0∞), Measurable b → ∀ p : κ,
      (∀ x y, |φ (fr (ix p) x) - φ (fr (ix p) y)| ≤ L * ‖x - y‖) → (∀ y, fstar ≤ φ (fr (ix p) y)) →
      (∀ y, b (fr (ix p) y) ≤ ENNReal.ofReal (G * (φ (fr (ix p) y) - fstar))) →
      (refTest J N hfr hix hstat).ecostN Nz φ b p ≤
        ENNReal.ofReal (2 * (J * N * (G * (smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0 - fstar))))

end BcoDim.PRun
