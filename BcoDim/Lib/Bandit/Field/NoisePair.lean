/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.NoisePair
public import BcoDim.Lib.Bandit.Field.Run

/-!
# The parameters of a random oracle read in consecutive pairs

The field form of BcoDim/Lib/Bandit/NoisePair.lean. The parameters of the rounds against a random oracle `O` are a
sequence `θ : ℕ → O.Θ` of law `O.seqLaw = Measure.infinitePi (fun _ => O.P)`. Read in the pairs `2k, 2k + 1`, the
parameters of the pairs are independent, the pair `k` with the law `O.P ⊗ O.P`; with a finite product of seeds, one
per pair, the triples `(ω k, (θ (2k), θ (2k + 1)))` are independent with the laws `ρ k ⊗ (O.P ⊗ O.P)`
(`map_seed_pairs_seqLaw`).

The proof is that of `map_seed_pairs_noiseOf`, for an arbitrary sequence of probability measures `σ` (the noise
sequence there, the constant `O.P` here): `map_pairs_infinite_sigma`, `map_pairs_sigma`, `map_seed_pairs_sigma`.
The first `m` coordinates of a product, `infinitePi_map_fin`, is that of BcoDim/Lib/Bandit/NoisePair.lean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

/-- The consecutive pairs of an infinite product of probability measures: the pair `u` is `(z (2u), z (2u + 1))`, with
the law `σ (2u) ⊗ σ (2u + 1)`, the pairs independent. -/
theorem map_pairs_infinite_sigma {Y : Type} [MeasurableSpace Y] (σ : ℕ → Measure Y)
    [∀ t, IsProbabilityMeasure (σ t)] :
    (Measure.infinitePi σ).map (fun z : ℕ → Y => fun u : ℕ => (z (2 * u), z (2 * u + 1))) =
      Measure.infinitePi fun u : ℕ => (σ (2 * u)).prod (σ (2 * u + 1)) := by
  set e : ℕ × Fin 2 ≃ ℕ := (Nat.divModEquiv 2).symm with he
  set pc := MeasurableEquiv.piCongrLeft (fun _ : ℕ => Y) e with hpc
  set μ' : ℕ → Fin 2 → Measure Y := fun u a => σ (e (u, a)) with hμ'
  have h1 : (Measure.infinitePi σ).map pc.symm = Measure.infinitePi fun p : ℕ × Fin 2 => μ' p.1 p.2 := by
    have h := Measure.infinitePi_map_piCongrLeft (fun t : ℕ => σ t) e
    rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq] at h
    rw [← h]
  have h2 := Measure.infinitePi_map_curry μ'
  have h3 : ∀ u, Measure.infinitePi (fun a : Fin 2 => μ' u a) = Measure.pi (fun a : Fin 2 => μ' u a) :=
    fun u => Measure.infinitePi_eq_pi _
  have h4 : (Measure.infinitePi fun u : ℕ => Measure.pi fun a : Fin 2 => μ' u a).map
      (fun x : ℕ → Fin 2 → Y => fun u => MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Y) (x u)) =
      Measure.infinitePi fun u : ℕ => (μ' u 0).prod (μ' u 1) := by
    rw [Measure.infinitePi_map_pi _ fun u => (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Y)).measurable]
    congr 1
    funext u
    exact (measurePreserving_piFinTwo (fun a : Fin 2 => μ' u a)).map_eq
  have hcomp : (fun z : ℕ → Y => fun u : ℕ => (z (2 * u), z (2 * u + 1))) =
      (fun x : ℕ → Fin 2 → Y => fun u => MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Y) (x u)) ∘
        (MeasurableEquiv.curry ℕ (Fin 2) Y) ∘ pc.symm := by
    funext z u
    simp [pc, e, Nat.divModEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, mul_comm]
  have hm4 : Measurable fun x : ℕ → Fin 2 → Y => fun u => MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Y) (x u) :=
    measurable_pi_iff.2 fun u => (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Y)).measurable.comp
      (measurable_pi_apply u)
  rw [hcomp, ← Measure.map_map hm4 ((MeasurableEquiv.curry ℕ (Fin 2) Y).measurable.comp pc.symm.measurable),
    ← Measure.map_map (MeasurableEquiv.curry ℕ (Fin 2) Y).measurable pc.symm.measurable, h1, h2]
  simp_rw [h3]
  rw [h4]
  congr 1
  funext u
  simp [μ', e, Nat.divModEquiv, mul_comm]

/-- The first `m` consecutive pairs of an infinite product: independent, the pair `k` with the law
`σ (2k) ⊗ σ (2k + 1)`. -/
theorem map_pairs_sigma {Y : Type} [MeasurableSpace Y] (σ : ℕ → Measure Y) [∀ t, IsProbabilityMeasure (σ t)]
    (m : ℕ) :
    (Measure.infinitePi σ).map (fun z : ℕ → Y => fun k : Fin m => (z (2 * k), z (2 * k + 1))) =
      Measure.pi fun k : Fin m => (σ (2 * k)).prod (σ (2 * k + 1)) := by
  have hF : Measurable fun z : ℕ → Y => fun u : ℕ => (z (2 * u), z (2 * u + 1)) :=
    measurable_pi_iff.2 fun u => (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hR : Measurable fun w : ℕ → Y × Y => fun k : Fin m => w k :=
    measurable_pi_iff.2 fun k => measurable_pi_apply (k : ℕ)
  have h := Measure.map_map hR hF (μ := Measure.infinitePi σ)
  rw [map_pairs_infinite_sigma, infinitePi_map_fin] at h
  exact h.symm

/-- A finite product of seeds `ρ k`, one per pair, with the parameters of an infinite product read in pairs: the
triples `(ω k, (θ (2k), θ (2k + 1)))` are independent with the laws `ρ k ⊗ (σ (2k) ⊗ σ (2k + 1))`. -/
theorem map_seed_pairs_sigma {Ξ Y : Type} [MeasurableSpace Ξ] [MeasurableSpace Y] {m : ℕ} (ρ : Fin m → Measure Ξ)
    [∀ k, IsProbabilityMeasure (ρ k)] (σ : ℕ → Measure Y) [∀ t, IsProbabilityMeasure (σ t)] :
    ((Measure.pi ρ).prod (Measure.infinitePi σ)).map
        (fun p : (Fin m → Ξ) × (ℕ → Y) => fun k : Fin m => (p.1 k, (p.2 (2 * k), p.2 (2 * k + 1)))) =
      Measure.pi fun k : Fin m => (ρ k).prod ((σ (2 * k)).prod (σ (2 * k + 1))) := by
  set P : (ℕ → Y) → Fin m → Y × Y := fun z k => (z (2 * k), z (2 * k + 1)) with hP
  have hPm : Measurable P :=
    measurable_pi_iff.2 fun k => (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  set A := MeasurableEquiv.arrowProdEquivProdArrow Ξ (Y × Y) (Fin m) with hA
  have hcomp : (fun p : (Fin m → Ξ) × (ℕ → Y) => fun k : Fin m => (p.1 k, (p.2 (2 * k), p.2 (2 * k + 1)))) =
      A.symm ∘ Prod.map id P := by
    funext p k
    rfl
  have hpres := measurePreserving_arrowProdEquivProdArrow Ξ (Y × Y) (Fin m) ρ
    (fun k => (σ (2 * k)).prod (σ (2 * k + 1)))
  rw [hcomp, ← Measure.map_map A.symm.measurable (measurable_id.prodMap hPm),
    ← Measure.map_prod_map _ _ measurable_id hPm, Measure.map_id, map_pairs_sigma]
  rw [← hpres.map_eq, Measure.map_map A.symm.measurable A.measurable, A.symm_comp_self, Measure.map_id]

/-- The field form: the parameters of a random oracle `O`, of law `O.seqLaw`, read in pairs against a finite product
of seeds: the triples `(ω k, (θ (2k), θ (2k + 1)))` are independent with the laws `ρ k ⊗ (O.P ⊗ O.P)`. -/
theorem map_seed_pairs_seqLaw {Ξ X : Type} [MeasurableSpace Ξ] [MeasurableSpace X] (O : ROracle X) {m : ℕ}
    (ρ : Fin m → Measure Ξ) [∀ k, IsProbabilityMeasure (ρ k)] :
    ((Measure.pi ρ).prod O.seqLaw).map
        (fun p : (Fin m → Ξ) × (ℕ → O.Θ) => fun k : Fin m => (p.1 k, (p.2 (2 * k), p.2 (2 * k + 1)))) =
      Measure.pi fun k : Fin m => (ρ k).prod (O.P.prod O.P) :=
  map_seed_pairs_sigma ρ (fun _ : ℕ => O.P)

end BcoDim.Lib.Bandit
