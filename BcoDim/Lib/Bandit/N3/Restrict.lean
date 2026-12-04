/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Noise

@[expose] public section

/-!
# The first `n` rounds of a noise sequence

The law of the first `n` coordinates of the noise under `noiseOf N` is the finite product of the laws `N t`,
`t < n` (`map_restrict_noiseOf`), the measure of the frozen statement's expected regret `expRegN` on the noise side.
The case `N = gaussSeq` is the law of `n` independent `N(0, 1)`.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

/-- The first `n` coordinates of the noise under `noiseOf N` have the law `Π_{t < n} N t`. -/
theorem map_restrict_noiseOf (N : NoiseSeq) (n : ℕ) :
    (noiseOf N).map (fun z (i : Fin n) => z i) = Measure.pi fun t : Fin n => (N t : Measure ℝ) := by
  have hm : Measurable fun z : ℕ → ℝ => fun i : Fin n => z i :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  classical
  have hpre : (fun z : ℕ → ℝ => fun i : Fin n => z i) ⁻¹' Set.univ.pi s =
      Set.pi (↑(Finset.range n) : Set ℕ) (fun u => if h : u < n then s ⟨u, h⟩ else Set.univ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro hz u hu
      simpa [hu] using hz ⟨u, hu⟩
    · intro hz i
      simpa [i.2] using hz i i.2
  rw [hpre, noiseOf, Measure.infinitePi_pi]
  · rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.2]
  · intro u _
    by_cases h : u < n
    · simpa [h] using hs ⟨u, h⟩
    · simp [h]

end BcoDim.Lib.Bandit
