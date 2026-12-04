/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Pi.SpecPi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Lemma

/-!
# Integrating over one coordinate of a finite product of probability measures

The map `(ω, p) ↦ update ω t p` carries `(pi μ).prod (μ t)` to `pi μ`: the coordinates other than `t` come from
`ω` and the coordinate `t` from `p`, so the mass of a box is the product of the masses of its factors. Hence an
integral against `pi μ` is the integral of the composite over the product measure, and Fubini gives the iterated
form with the inner integral integrable for almost every `ω`.
-/

public section

open MeasureTheory

namespace BcoDim.Lib

/-- The map `(ω, p) ↦ update ω t p` is measurable. -/
private lemma measurable_update_pair {ι : Type} [DecidableEq ι] {Ξ : Type} [MeasurableSpace Ξ] (t : ι) :
    Measurable (fun x : (ι → Ξ) × Ξ => Function.update x.1 t x.2) :=
  measurable_update'

/-- The preimage of a box under `(ω, p) ↦ update ω t p` is the product of the box with `univ` at `t` and
the factor `s t`. -/
private lemma preimage_update_box {ι : Type} [DecidableEq ι] {Ξ : Type} (t : ι) (s : ι → Set Ξ) :
    (fun x : (ι → Ξ) × Ξ => Function.update x.1 t x.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s t Set.univ)) ×ˢ s t := by
  ext ⟨ω, p⟩
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
  constructor
  · intro h
    refine ⟨fun k => ?_, by simpa using h t⟩
    by_cases hk : k = t
    · subst hk
      simp
    · rw [Function.update_of_ne hk]
      have := h k
      rwa [Function.update_of_ne hk] at this
  · rintro ⟨h1, h2⟩ k
    by_cases hk : k = t
    · subst hk
      simpa using h2
    · rw [Function.update_of_ne hk]
      have := h1 k
      rwa [Function.update_of_ne hk] at this

/-- The image of `(pi μ).prod (μ t)` under `(ω, p) ↦ update ω t p` gives a box the product of its masses. -/
private lemma map_update_box {ι : Type} [Fintype ι] [DecidableEq ι] {Ξ : Type} [MeasurableSpace Ξ]
    (μ : ι → Measure Ξ) [∀ k, IsProbabilityMeasure (μ k)] (t : ι) (s : ι → Set Ξ)
    (hs : ∀ k, MeasurableSet (s k)) :
    ((Measure.pi μ).prod (μ t)).map (fun x : (ι → Ξ) × Ξ => Function.update x.1 t x.2) (Set.univ.pi s)
      = ∏ k, μ k (s k) := by
  rw [Measure.map_apply (measurable_update_pair t) (MeasurableSet.univ_pi hs), preimage_update_box,
    Measure.prod_prod, Measure.pi_pi]
  have h1 : ∏ k, μ k (Function.update s t Set.univ k) = ∏ k ∈ Finset.univ.erase t, μ k (s k) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => μ k (Function.update s t Set.univ k)) (Finset.mem_univ t)]
    rw [Function.update_self, measure_univ, one_mul]
    exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have h2 : ∏ k, μ k (s k) = μ t (s t) * ∏ k ∈ Finset.univ.erase t, μ k (s k) :=
    (Finset.mul_prod_erase Finset.univ (fun k => μ k (s k)) (Finset.mem_univ t)).symm
  rw [h1, h2, mul_comm]

/-- The map `(ω, p) ↦ update ω t p` pushes `(pi μ).prod (μ t)` forward to `pi μ`. -/
private lemma measurePreserving_update_pair {ι : Type} [Fintype ι] [DecidableEq ι] {Ξ : Type}
    [MeasurableSpace Ξ] (μ : ι → Measure Ξ) [∀ k, IsProbabilityMeasure (μ k)] (t : ι) :
    MeasurePreserving (fun x : (ι → Ξ) × Ξ => Function.update x.1 t x.2)
      ((Measure.pi μ).prod (μ t)) (Measure.pi μ) := by
  refine ⟨measurable_update_pair t, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  exact map_update_box μ t s hs

/-- Integrating first over one coordinate of a finite product of probability measures. -/
theorem integral_pi_eq_integral_update : IntegralPiUpdateSpec := by
  intro ι _ _ Ξ _ μ _ E _ _ F t hF
  have hΦ := measurePreserving_update_pair μ t
  have hG : Integrable (fun x : (ι → Ξ) × Ξ => F (Function.update x.1 t x.2))
      ((Measure.pi μ).prod (μ t)) :=
    hΦ.integrable_comp_of_integrable hF
  refine ⟨hG.prod_right_ae, ?_⟩
  have hmap : ∫ ω, F ω ∂(Measure.pi μ) =
      ∫ x, F (Function.update x.1 t x.2) ∂((Measure.pi μ).prod (μ t)) := by
    have hF' : AEStronglyMeasurable F (((Measure.pi μ).prod (μ t)).map
        (fun x : (ι → Ξ) × Ξ => Function.update x.1 t x.2)) := by
      rw [hΦ.map_eq]
      exact hF.aestronglyMeasurable
    have := integral_map (μ := (Measure.pi μ).prod (μ t)) hΦ.measurable.aemeasurable hF'
    rw [hΦ.map_eq] at this
    exact this
  rw [hmap]
  exact integral_prod (fun x : (ι → Ξ) × Ξ => F (Function.update x.1 t x.2)) hG

/-- Integrating first over one coordinate of a finite product of probability measures, for a measurable function
with values in `[0, ∞]`. -/
theorem lintegral_pi_eq_lintegral_update : LintegralPiUpdateSpec := by
  intro ι _ _ Ξ _ μ _ F t hF
  have hΦ := measurePreserving_update_pair μ t
  rw [← hΦ.lintegral_comp hF]
  exact lintegral_prod (fun x : (ι → Ξ) × Ξ => F (Function.update x.1 t x.2))
    (hF.comp hΦ.measurable).aemeasurable

end BcoDim.Lib
