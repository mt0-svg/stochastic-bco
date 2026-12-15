/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.Spec.Ref
public import BcoDim.Lib.Bandit.Field.Class

/-!
# Interface: the reference value of the perspective run, against a random oracle

The field form of BcoDim/PRun/Spec/Ref.lean. Lemma "Reference value" of route PS, as the schedule of Gaussian pairs `refTest J N`,
run against a random oracle `O` in place of the noise `Nz ∈ noiseN3` of the original file: `olawN Nz φ` becomes
`olawF O` and `ecostN Nz φ b` becomes `ecostF O b`. The oracle is centred at the loss `φ` with proxy `1`
(`O.Centred φ 1`, BcoDim/Lib/Bandit/Field/Class.lean): the observation at every point has mean `φ x` and a subgaussian
centred part of proxy `1`.

* `RefDevSpecF`: off `e^{-J/8}`, the statistic is within `2 (v/N)^{1/2}` of `F_{1/2}(0)`, the loss in the frame
  smoothed at scale `1/2` and read at `0`, for `v ≥ 1 + L²/2` when the loss in the frame is `L`-Lipschitz, against
  every oracle centred at the loss.
* `RefBillSpecF`: the mean bill is that of `2 J N` plays at the level `F_{1/2}(0)`.

The noise-free `refTest`, `refStat` and `smoothed` are those of BcoDim/PRun/Spec/Ref.lean and BcoDim/Count/Defs.lean.

Junk values: `N > 0` in `RefDevSpecF` (the group means divide by `N`); `√(v/N)` with `v > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Origin

namespace BcoDim.PRun

/-- The deviation of Lemma "Reference value" against a random oracle: off `e^{-J/8}`, the reference value is within `2 (v/N)^{1/2}` of
`F_{1/2}(0)`, for every oracle `O` centred at the loss `φ` with proxy `1`. -/
def RefDevSpecF : Prop :=
  ∀ (X κ ι E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace κ] [MeasurableSpace ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (J N : ℕ), 0 < N → ∀ (fr : ι → E → X) (hfr : Measurable fun p : ι × E => fr p.1 p.2) (ix : κ → ι)
    (hix : Measurable ix) (hstat : Measurable (refStat (E := E) J N)) (L v : ℝ), 0 ≤ L → 1 + L ^ 2 / 2 ≤ v →
    ∀ (O : ROracle X) (φ : X → ℝ), O.Centred φ 1 → ∀ p : κ,
      (∀ x y, |φ (fr (ix p) x) - φ (fr (ix p) y)| ≤ L * ‖x - y‖) →
      (refTest J N hfr hix hstat).olawF O p
          {s | 2 * Real.sqrt (v / N) < |s - smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0|} ≤
        ENNReal.ofReal (Real.exp (-(J : ℝ) / 8))

/-- The bill of Lemma "Reference value" against a random oracle: `2 J N` plays, each at mean level `F_{1/2}(0)`. -/
def RefBillSpecF : Prop :=
  ∀ (X κ ι E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace κ] [MeasurableSpace ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (J N : ℕ) (fr : ι → E → X) (hfr : Measurable fun p : ι × E => fr p.1 p.2) (ix : κ → ι)
    (hix : Measurable ix) (hstat : Measurable (refStat (E := E) J N)) (L G fstar : ℝ), 0 ≤ L → 0 ≤ G →
    ∀ (O : ROracle X) (φ : X → ℝ), O.Centred φ 1 → ∀ (b : X → ℝ≥0∞), Measurable b → ∀ p : κ,
      (∀ x y, |φ (fr (ix p) x) - φ (fr (ix p) y)| ≤ L * ‖x - y‖) → (∀ y, fstar ≤ φ (fr (ix p) y)) →
      (∀ y, b (fr (ix p) y) ≤ ENNReal.ofReal (G * (φ (fr (ix p) y) - fstar))) →
      (refTest J N hfr hix hstat).ecostF O b p ≤
        ENNReal.ofReal (2 * (J * N * (G * (smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0 - fstar))))

end BcoDim.PRun
