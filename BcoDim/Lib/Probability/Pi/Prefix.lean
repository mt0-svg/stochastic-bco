/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Pi.SpecPi
public import Mathlib.Tactic.Lemma

/-!
# The first coordinates of a finite product of probability measures

For `m ≤ M`, the first `m` coordinates of `Measure.pi μ` on `Fin M → Ξ` have the law `Measure.pi (μ ∘ castLE)`:
both sides are probability measures on `Fin m → Ξ` and agree on boxes. The preimage of a box of `Fin m → Ξ` under
the prefix map is a box of `Fin M → Ξ` with `univ` in the coordinates from `m` on, whose mass is the product of the
masses of the first `m` factors.
-/

public section

open MeasureTheory

namespace BcoDim.Lib

/-- The box of `Fin M → Ξ` whose coordinates below `m` are the factors of a box of `Fin m → Ξ`. -/
private def prefixBox {Ξ : Type} (m M : ℕ) (s : Fin m → Set Ξ) : Fin M → Set Ξ :=
  fun j => if hj : (j : ℕ) < m then s ⟨j, hj⟩ else Set.univ

private lemma castLE_mem_prefixBox {Ξ : Type} (m M : ℕ) (h : m ≤ M) (s : Fin m → Set Ξ) (k : Fin m) :
    prefixBox m M s (Fin.castLE h k) = s k := by
  simp [prefixBox]

/-- The preimage of a box of `Fin m → Ξ` under the prefix map is a box of `Fin M → Ξ`. -/
private lemma preimage_prefix_eq {Ξ : Type} (m M : ℕ) (h : m ≤ M) (s : Fin m → Set Ξ) :
    (fun ω : Fin M → Ξ => fun k : Fin m => ω (Fin.castLE h k)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (prefixBox m M s) := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_univ_pi]
  constructor
  · intro hω j
    by_cases hj : (j : ℕ) < m
    · simpa [prefixBox, hj] using hω ⟨j, hj⟩
    · simp [prefixBox, hj]
  · intro hω k
    have := hω (Fin.castLE h k)
    rwa [castLE_mem_prefixBox] at this

/-- The first `m` coordinates of a product over `Fin M`, `m ≤ M`. -/
theorem pi_map_castLE : PiPrefixSpec := by
  intro Ξ _ m M h μ _
  classical
  have hmeas : Measurable (fun ω : Fin M → Ξ => fun k : Fin m => ω (Fin.castLE h k)) :=
    Measurable.of_eval fun k => measurable_pi_apply _
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), preimage_prefix_eq m M h s, Measure.pi_pi]
  -- the product over `Fin M` reduces to the image of `castLE`; the other factors have mass one
  have hsub : (Finset.univ.image (Fin.castLE h)) ⊆ (Finset.univ : Finset (Fin M)) := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_image (fun a _ b _ hab => Fin.castLE_injective h hab)]
    exact Finset.prod_congr rfl fun k _ => by rw [castLE_mem_prefixBox]
  · intro j _ hj
    have hlt : ¬ ((j : ℕ) < m) := by
      intro hjm
      apply hj
      exact Finset.mem_image.mpr ⟨⟨j, hjm⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [prefixBox, hlt]

end BcoDim.Lib
