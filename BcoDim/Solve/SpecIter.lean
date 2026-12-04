/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.N3.Law

/-!
# Fixed schedules of reads: the output law as an image measure, and the exact bill of a sequence of runs

A fixed schedule of `n` reads (`fixedRead`) plays points fixed by its input and seed, so its output law under the
noise laws `N` is the image of `ν ⊗ noiseOf N` by its output map, and the bill of `R` then `M₂` is the bill of `R`
plus the mean bill of `M₂` from the output of `R` under the laws shifted by `n` (`payN_bind_exact` with no reward).
For `m` runs of one fixed schedule (`iter`), the bill is the sum over the runs `k < m` of the mean bill of one run
from the state after `k` runs, the path of `fixedStep` under the product of the laws of the first `k` runs (the
bill counterpart of `lintegral_olawN_iter_fixedRead`).

Junk values: none; the bills are in `[0, ∞]` and every map is measurable.
-/

@[expose] public section

open MeasureTheory BcoDim.Lib.Bandit BcoDim.Lib.Bandit.Machine BcoDim.Stage BcoDim.Stage.N3
open scoped ENNReal

namespace BcoDim.Solve

/-- The output law of a fixed schedule of reads is the image of the seed and the noise. -/
def OlawNFixedReadMapSpec : Prop :=
  ∀ (X ι α Ω : Type) [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α] [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ) (pt : ℕ → ι × Ω → X) (hpt : ∀ t, Measurable (pt t))
    (g : ι × Ω → (ℕ → ℝ) → α) (hg : Measurable fun p : (ι × Ω) × (ℕ → ℝ) => g p.1 p.2) (ℓ : X → ℝ),
    Measurable ℓ → ∀ (N : NoiseSeq) (i : ι),
    (fixedRead ν n hpt hg).olawN N ℓ i =
      (ν.prod (noiseOf N)).map fun p : Ω × (ℕ → ℝ) => g (i, p.1) (fixedHist ℓ pt n (i, p.1) p.2)

/-- The bill of a fixed schedule then a machine. -/
def EcostNAndThenFixedReadSpec : Prop :=
  ∀ (X ι β α Ω : Type) [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace α]
    [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ) (pt : ℕ → ι × Ω → X)
    (hpt : ∀ t, Measurable (pt t)) (g : ι × Ω → (ℕ → ℝ) → β)
    (hg : Measurable fun p : (ι × Ω) × (ℕ → ℝ) => g p.1 p.2) (M₂ : Machine X β α) (ℓ : X → ℝ) (b : X → ℝ≥0∞),
    Measurable ℓ → Measurable b → ∀ (N : NoiseSeq) (i : ι),
    (andThen (fixedRead ν n hpt hg) M₂).ecostN N ℓ b i =
      (fixedRead ν n hpt hg).ecostN N ℓ b i +
        ∫⁻ y, M₂.ecostN (shiftN^[n] N) ℓ b y ∂((fixedRead ν n hpt hg).olawN N ℓ i)

/-- The bill of `m` runs of a fixed schedule: the sum over the runs of the mean bill of one run from the state the
earlier runs reach. -/
def EcostNIterFixedReadSpec : Prop :=
  ∀ (X Y Ω : Type) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω] [Inhabited X]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ) (pt : ℕ → Y × Ω → X) (hpt : ∀ t, Measurable (pt t))
    (g : Y × Ω → (ℕ → ℝ) → Y) (hg : Measurable fun p : (Y × Ω) × (ℕ → ℝ) => g p.1 p.2) (ℓ : X → ℝ)
    (b : X → ℝ≥0∞), Measurable ℓ → Measurable b → ∀ (m : ℕ) (N : NoiseSeq) (y : Y),
    (iter (fixedRead ν n hpt hg) m).ecostN N ℓ b y =
      ∑ k ∈ Finset.range m, ∫⁻ ω, (∫⁻ ω₀, ∑ t ∈ Finset.range n, b (pt t (pathMap (fixedStep n pt g ℓ) k y ω, ω₀)) ∂ν)
        ∂(Measure.pi fun j : Fin k => runLaw ν n N j)

end BcoDim.Solve
