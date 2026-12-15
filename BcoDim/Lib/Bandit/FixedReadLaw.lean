/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.FixedRead
public import BcoDim.Lib.Bandit.N3.Restrict
public import BcoDim.Lib.Bandit.N3.Run
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The law of the output of a fixed schedule, as an image measure

Under the noise laws `N`, the output of `fixedRead ν n pt g` from the input `i` has the law of
`g (i, ω) (fixedHist ℓ pt n (i, ω) z)` with `ω ~ ν` and `z ~ noiseOf N` independent (`olawN_fixedRead`): the image
of `ν ⊗ noiseOf N`. The first two noise coordinates have the law `N 0 ⊗ N 1` (`map_pair_noiseOf`).
-/

@[expose] public section

open MeasureTheory

namespace BcoDim.Lib.Bandit

/-- The first two coordinates of the noise under `noiseOf N` have the law `N 0 ⊗ N 1`. -/
theorem map_pair_noiseOf (N : NoiseSeq) :
    (noiseOf N).map (fun z : ℕ → ℝ => (z 0, z 1)) = (N 0 : Measure ℝ).prod (N 1 : Measure ℝ) := by
  have hr : Measurable fun z : ℕ → ℝ => fun i : Fin 2 => z i :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)
  have he : (fun z : ℕ → ℝ => (z 0, z 1)) = (MeasurableEquiv.piFinTwo fun _ : Fin 2 => ℝ) ∘
      fun z : ℕ → ℝ => fun i : Fin 2 => z i := by
    funext z
    rfl
  rw [he, ← Measure.map_map (MeasurableEquiv.measurable _) hr, map_restrict_noiseOf]
  exact (measurePreserving_piFinTwo fun t : Fin 2 => (N t : Measure ℝ)).map_eq

namespace Machine

variable {X ι α Ω : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α] [MeasurableSpace Ω]

/-- The law of the output of a fixed schedule: the image of `ν ⊗ noiseOf N` by
`(ω, z) ↦ g (i, ω) (fixedHist ℓ pt n (i, ω) z)`. -/
theorem olawN_fixedRead (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ) {pt : ℕ → ι × Ω → X}
    (hpt : ∀ t, Measurable (pt t)) {g : ι × Ω → (ℕ → ℝ) → α}
    (hg : Measurable fun p : (ι × Ω) × (ℕ → ℝ) => g p.1 p.2) (N : NoiseSeq) (ℓ : X → ℝ) (i : ι) :
    (fixedRead ν n hpt hg).olawN N ℓ i =
      (ν.prod (noiseOf N)).map fun p => g (i, p.1) (fixedHist ℓ pt n (i, p.1) p.2) := by
  unfold olawN PN
  congr 1
  funext p
  show g _ _ = _
  rw [show (fixedRead ν n hpt hg).final ℓ ((fixedRead ν n hpt hg).init i p.1) p.2 =
    (n, ((i, p.1), fixedHist ℓ pt n (i, p.1) p.2)) from fixedRead_final ν n hpt hg i p.1 p.2]

end Machine

end BcoDim.Lib.Bandit
