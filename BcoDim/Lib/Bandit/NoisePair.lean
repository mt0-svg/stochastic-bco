/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Restrict
public import Mathlib.Probability.ProductMeasure

/-!
# The noise read in consecutive pairs

A fixed schedule that reads its plays in pairs `2k, 2k + 1` sees under `noiseOf N` the pairs of noises
`(z (2k), z (2k + 1))`, independent with the laws `N (2k) ⊗ N (2k + 1)` (`map_pairs_noiseOf`); with a finite product
of seeds, one per pair, the triples `(ω k, (z (2k), z (2k + 1)))` are independent with the laws
`ρ k ⊗ (N (2k) ⊗ N (2k + 1))` (`map_seed_pairs_noiseOf`). The proof reindexes the infinite product by
`ℕ ≃ ℕ × Fin 2`, curries it, and reads the factor `Fin 2` as a pair.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

/-- The first `m` coordinates of an infinite product of probability measures. -/
theorem infinitePi_map_fin {Y : Type} [MeasurableSpace Y] (σ : ℕ → Measure Y) [∀ u, IsProbabilityMeasure (σ u)]
    (m : ℕ) : (Measure.infinitePi σ).map (fun w : ℕ → Y => fun k : Fin m => w k) = Measure.pi fun k : Fin m => σ k := by
  have hm : Measurable fun w : ℕ → Y => fun k : Fin m => w k :=
    measurable_pi_iff.2 fun k => measurable_pi_apply (k : ℕ)
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  classical
  have hpre : (fun w : ℕ → Y => fun k : Fin m => w k) ⁻¹' Set.univ.pi s =
      Set.pi (↑(Finset.range m) : Set ℕ) (fun u => if h : u < m then s ⟨u, h⟩ else Set.univ) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro hw u hu
      simpa [hu] using hw ⟨u, hu⟩
    · intro hw k
      simpa [k.2] using hw k k.2
  rw [hpre, Measure.infinitePi_pi]
  · rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [k.2]
  · intro u _
    by_cases h : u < m
    · simpa [h] using hs ⟨u, h⟩
    · simp [h]

/-- The noise in consecutive pairs: under `noiseOf N`, `u ↦ (z (2u), z (2u + 1))` has the law of the infinite
product of the `N (2u) ⊗ N (2u + 1)`. -/
theorem map_pairs_infinite_noiseOf (N : NoiseSeq) :
    (noiseOf N).map (fun z : ℕ → ℝ => fun u : ℕ => (z (2 * u), z (2 * u + 1))) =
      Measure.infinitePi fun u : ℕ => (N (2 * u) : Measure ℝ).prod (N (2 * u + 1) : Measure ℝ) := by
  set e : ℕ × Fin 2 ≃ ℕ := (Nat.divModEquiv 2).symm with he
  set pc := MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) e with hpc
  set μ' : ℕ → Fin 2 → Measure ℝ := fun u a => (N (e (u, a)) : Measure ℝ) with hμ'
  have h1 : (noiseOf N).map pc.symm = Measure.infinitePi fun p : ℕ × Fin 2 => μ' p.1 p.2 := by
    have h := Measure.infinitePi_map_piCongrLeft (fun t : ℕ => (N t : Measure ℝ)) e
    rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq] at h
    rw [noiseOf, ← h]
  have h2 := Measure.infinitePi_map_curry μ'
  have h3 : ∀ u, Measure.infinitePi (fun a : Fin 2 => μ' u a) = Measure.pi (fun a : Fin 2 => μ' u a) :=
    fun u => Measure.infinitePi_eq_pi _
  have h4 : (Measure.infinitePi fun u : ℕ => Measure.pi fun a : Fin 2 => μ' u a).map
      (fun x : ℕ → Fin 2 → ℝ => fun u => MeasurableEquiv.piFinTwo (fun _ => ℝ) (x u)) =
      Measure.infinitePi fun u : ℕ => (μ' u 0).prod (μ' u 1) := by
    rw [Measure.infinitePi_map_pi _ fun u => (MeasurableEquiv.piFinTwo (fun _ => ℝ)).measurable]
    congr 1
    funext u
    exact (measurePreserving_piFinTwo (fun a : Fin 2 => μ' u a)).map_eq
  have hcomp : (fun z : ℕ → ℝ => fun u : ℕ => (z (2 * u), z (2 * u + 1))) =
      (fun x : ℕ → Fin 2 → ℝ => fun u => MeasurableEquiv.piFinTwo (fun _ => ℝ) (x u)) ∘
        (MeasurableEquiv.curry ℕ (Fin 2) ℝ) ∘ pc.symm := by
    funext z u
    simp [pc, e, Nat.divModEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, mul_comm]
  have hm4 : Measurable fun x : ℕ → Fin 2 → ℝ => fun u => MeasurableEquiv.piFinTwo (fun _ => ℝ) (x u) :=
    measurable_pi_iff.2 fun u => (MeasurableEquiv.piFinTwo (fun _ => ℝ)).measurable.comp (measurable_pi_apply u)
  rw [hcomp, ← Measure.map_map hm4 ((MeasurableEquiv.curry ℕ (Fin 2) ℝ).measurable.comp pc.symm.measurable),
    ← Measure.map_map (MeasurableEquiv.curry ℕ (Fin 2) ℝ).measurable pc.symm.measurable, h1, h2]
  simp_rw [h3]
  rw [h4]
  congr 1
  funext u
  simp [μ', e, Nat.divModEquiv, mul_comm]

/-- The first `m` pairs of the noise: independent, with the laws `N (2k) ⊗ N (2k + 1)`. -/
theorem map_pairs_noiseOf (N : NoiseSeq) (m : ℕ) :
    (noiseOf N).map (fun z : ℕ → ℝ => fun k : Fin m => (z (2 * k), z (2 * k + 1))) =
      Measure.pi fun k : Fin m => (N (2 * k) : Measure ℝ).prod (N (2 * k + 1) : Measure ℝ) := by
  have hF : Measurable fun z : ℕ → ℝ => fun u : ℕ => (z (2 * u), z (2 * u + 1)) :=
    measurable_pi_iff.2 fun u => (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hR : Measurable fun w : ℕ → ℝ × ℝ => fun k : Fin m => w k :=
    measurable_pi_iff.2 fun k => measurable_pi_apply (k : ℕ)
  have h := Measure.map_map hR hF (μ := noiseOf N)
  rw [map_pairs_infinite_noiseOf, infinitePi_map_fin] at h
  exact h.symm

/-- A finite product of seeds, one per pair, with the noise read in pairs: the triples `(ω k, (z (2k), z (2k + 1)))`
are independent with the laws `ρ k ⊗ (N (2k) ⊗ N (2k + 1))`. -/
theorem map_seed_pairs_noiseOf {Ξ : Type} [MeasurableSpace Ξ] {m : ℕ} (ρ : Fin m → Measure Ξ)
    [∀ k, IsProbabilityMeasure (ρ k)] (N : NoiseSeq) :
    ((Measure.pi ρ).prod (noiseOf N)).map
        (fun p : (Fin m → Ξ) × (ℕ → ℝ) => fun k : Fin m => (p.1 k, (p.2 (2 * k), p.2 (2 * k + 1)))) =
      Measure.pi fun k : Fin m => (ρ k).prod ((N (2 * k) : Measure ℝ).prod (N (2 * k + 1) : Measure ℝ)) := by
  set P : (ℕ → ℝ) → Fin m → ℝ × ℝ := fun z k => (z (2 * k), z (2 * k + 1)) with hP
  have hPm : Measurable P := measurable_pi_iff.2 fun k => (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  set A := MeasurableEquiv.arrowProdEquivProdArrow Ξ (ℝ × ℝ) (Fin m) with hA
  have hcomp : (fun p : (Fin m → Ξ) × (ℕ → ℝ) => fun k : Fin m => (p.1 k, (p.2 (2 * k), p.2 (2 * k + 1)))) =
      A.symm ∘ Prod.map id P := by
    funext p k
    rfl
  have hpres := measurePreserving_arrowProdEquivProdArrow Ξ (ℝ × ℝ) (Fin m) ρ
    (fun k => (N (2 * k) : Measure ℝ).prod (N (2 * k + 1) : Measure ℝ))
  rw [hcomp, ← Measure.map_map A.symm.measurable (measurable_id.prodMap hPm),
    ← Measure.map_prod_map _ _ measurable_id hPm, Measure.map_id, map_pairs_noiseOf]
  rw [← hpres.map_eq, Measure.map_map A.symm.measurable A.measurable, A.symm_comp_self, Measure.map_id]

end BcoDim.Lib.Bandit
