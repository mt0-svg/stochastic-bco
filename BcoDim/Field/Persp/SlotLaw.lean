/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Persp.Spec.Tele
public import BcoDim.Persp.SlotLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure

/-!
# The inputs of one class of the field schedule have the law of a run's inputs

The field form of BcoDim/Persp/SlotLaw.lean. The Gaussian directions of the class `r` sit on the slots `3n + r` and
the parameters of its two rounds on the slots `6n + 2r`, `6n + 2r + 1`: the two families are independent
(`psSlotF_aux_disjoint`), and every round has the one law `O.P`, so the zipped inputs have the law
`iLaw (psLawsF O)` (`psSlotLawF`). The zip lemma `psSlot_aux_zip` is generic and is reused.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

/-- A map into `ℕ → Θ` is measurable for a given σ-algebra on its domain when each coordinate is. -/
theorem psSlotF_aux_measurable_pi {Θ : Type*} [MeasurableSpace Θ] {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Ω → ℕ → Θ) (hF : ∀ n, Measurable fun ω => F ω n) : Measurable F :=
  measurable_pi_iff.mpr hF

/-- The σ-algebra of the coordinates `z (h n)`, `n : ℕ`, lies in the σ-algebra of the coordinates in the range of `h`. -/
theorem psSlotF_aux_block_comap_le {Θ : Type*} [MeasurableSpace Θ] (h : ℕ → ℕ) :
    MeasurableSpace.comap (fun z : ℕ → Θ => fun n => z (h n)) inferInstance ≤
      ⨆ i ∈ Set.range h, MeasurableSpace.comap (fun z : ℕ → Θ => z i) inferInstance := by
  have hF : ∀ n, Measurable[⨆ i ∈ Set.range h, MeasurableSpace.comap (fun z : ℕ → Θ => z i) inferInstance]
      (fun z : ℕ → Θ => z (h n)) := fun n =>
    Measurable.of_comap_le (le_iSup₂ (f := fun i (_ : i ∈ Set.range h) =>
      MeasurableSpace.comap (fun z : ℕ → Θ => z i) inferInstance) (h n) ⟨n, rfl⟩)
  exact (@psSlotF_aux_measurable_pi Θ _ (ℕ → Θ)
    (⨆ i ∈ Set.range h, MeasurableSpace.comap (fun z : ℕ → Θ => z i) inferInstance)
    (fun z n => z (h n)) hF).comap_le

/-- Two disjoint index blocks of an infinite product are independent: the pair of their restrictions has the
product of the two block laws. -/
theorem psSlotF_aux_disjoint {Θ : Type*} [MeasurableSpace Θ] (P : ℕ → Measure Θ) [∀ n, IsProbabilityMeasure (P n)]
    (f g : ℕ → ℕ) (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ n m, f n ≠ g m) :
    (Measure.infinitePi P).map (fun z : ℕ → Θ => (fun n => z (f n), fun n => z (g n))) =
      (Measure.infinitePi fun n => P (f n)).prod (Measure.infinitePi fun n => P (g n)) := by
  classical
  have hind : iIndep (fun i : ℕ => MeasurableSpace.comap (fun z : ℕ → Θ => z i) inferInstance)
      (Measure.infinitePi P) :=
    (iIndepFun_iff_iIndep (fun _ : ℕ => (inferInstance : MeasurableSpace Θ))
      (fun i (z : ℕ → Θ) => z i) (Measure.infinitePi P)).mp
      (iIndepFun_infinitePi (P := P) (X := fun _ => id) fun _ => measurable_id)
  have hle : ∀ i : ℕ, MeasurableSpace.comap (fun z : ℕ → Θ => z i) inferInstance ≤
      (inferInstance : MeasurableSpace (ℕ → Θ)) :=
    fun i => (measurable_pi_apply i).comap_le
  have hST : Disjoint (Set.range f) (Set.range g) :=
    Set.disjoint_left.2 fun x hx hy => by
      obtain ⟨n, rfl⟩ := hx
      obtain ⟨m, hm⟩ := hy
      exact hfg n m hm.symm
  have hindep := indep_iSup_of_disjoint hle hind hST
  have hUV : IndepFun (fun z : ℕ → Θ => fun n => z (f n)) (fun z : ℕ → Θ => fun n => z (g n))
      (Measure.infinitePi P) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hindep (psSlotF_aux_block_comap_le f))
      (psSlotF_aux_block_comap_le g)
  have hUmeas : Measurable (fun z : ℕ → Θ => fun n => z (f n)) := by fun_prop
  have hVmeas : Measurable (fun z : ℕ → Θ => fun n => z (g n)) := by fun_prop
  rw [(indepFun_iff_map_prod_eq_prod_map_map hUmeas.aemeasurable hVmeas.aemeasurable).mp hUV,
    Measure.map_infinitePi_infinitePi_of_inj (P := P) hf,
    Measure.map_infinitePi_infinitePi_of_inj (P := P) hg]

/-- The disjoint-block law in the zipped form: the pairs `(z (f n), z (g n))` are independent across `n`. -/
theorem psSlotF_aux_disjoint_zip {Θ : Type*} [MeasurableSpace Θ] (P : ℕ → Measure Θ)
    [∀ n, IsProbabilityMeasure (P n)] (f g : ℕ → ℕ) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ n m, f n ≠ g m) :
    (Measure.infinitePi P).map (fun z : ℕ → Θ => fun n => (z (f n), z (g n))) =
      Measure.infinitePi fun n => (P (f n)).prod (P (g n)) := by
  have hpair : Measurable (fun z : ℕ → Θ => (fun n => z (f n), fun n => z (g n))) := by fun_prop
  have hzip : Measurable (fun p : (ℕ → Θ) × (ℕ → Θ) => fun n => (p.1 n, p.2 n)) := by fun_prop
  calc (Measure.infinitePi P).map (fun z : ℕ → Θ => fun n => (z (f n), z (g n)))
      = (((Measure.infinitePi P).map (fun z : ℕ → Θ => (fun n => z (f n), fun n => z (g n)))).map
          (fun p : (ℕ → Θ) × (ℕ → Θ) => fun n => (p.1 n, p.2 n))) := by
        rw [Measure.map_map hzip hpair]
        rfl
    _ = ((Measure.infinitePi fun n => P (f n)).prod (Measure.infinitePi fun n => P (g n))).map
          (fun p : (ℕ → Θ) × (ℕ → Θ) => fun n => (p.1 n, p.2 n)) := by
        rw [psSlotF_aux_disjoint P f g hf hg hfg]
    _ = Measure.infinitePi fun n => (P (f n)).prod (P (g n)) :=
        psSlot_aux_zip (fun n => P (f n)) (fun n => P (g n))

/-- **Lemma "The telescoping sum"** of the field form: the inputs of the class `r` under `N(0, I)^ℕ ⊗ O.P^ℕ` have the law of a
run's step inputs, the one law `N(0, I) ⊗ O.P ⊗ O.P` at every step. -/
theorem psSlotLawF : PSSlotLawSpecF := by
  intro E _ _ _ _ _ O r
  have hf1 : Function.Injective (fun n : ℕ => 3 * n + (r : ℕ)) := fun a b h => by
    simp only at h
    omega
  have hf2 : Function.Injective (fun n : ℕ => 6 * n + 2 * (r : ℕ)) := fun a b h => by
    simp only at h
    omega
  have hf3 : Function.Injective (fun n : ℕ => 6 * n + 2 * (r : ℕ) + 1) := fun a b h => by
    simp only at h
    omega
  have hfg : ∀ n m : ℕ, 6 * n + 2 * (r : ℕ) ≠ 6 * m + 2 * (r : ℕ) + 1 := fun n m => by omega
  have hA : (Measure.infinitePi fun _ : ℕ => stdGaussian E).map
      (fun W : ℕ → E => fun n => W (3 * n + (r : ℕ))) =
        Measure.infinitePi fun _ : ℕ => stdGaussian E :=
    Measure.map_infinitePi_infinitePi_of_inj hf1
  have hB : (Measure.infinitePi fun _ : ℕ => O.P).map
      (fun z : ℕ → O.Θ => fun n => (z (6 * n + 2 * (r : ℕ)), z (6 * n + 2 * (r : ℕ) + 1))) =
        Measure.infinitePi fun _ : ℕ => O.P.prod O.P :=
    psSlotF_aux_disjoint_zip (fun _ : ℕ => O.P) (fun n => 6 * n + 2 * (r : ℕ))
      (fun n => 6 * n + 2 * (r : ℕ) + 1) hf2 hf3 hfg
  have hZ := psSlot_aux_zip (fun _ : ℕ => stdGaussian E) (fun _ : ℕ => O.P.prod O.P)
  have hpair : Measurable (Prod.map (fun W : ℕ → E => fun n => W (3 * n + (r : ℕ)))
      (fun z : ℕ → O.Θ => fun n => (z (6 * n + 2 * (r : ℕ)), z (6 * n + 2 * (r : ℕ) + 1)))) := by
    fun_prop
  have hzip : Measurable (fun q : (ℕ → E) × (ℕ → O.Θ × O.Θ) => fun n => (q.1 n, q.2 n)) := by fun_prop
  have hAm : Measurable (fun W : ℕ → E => fun n => W (3 * n + (r : ℕ))) := by fun_prop
  have hBm : Measurable (fun z : ℕ → O.Θ => fun n => (z (6 * n + 2 * (r : ℕ)), z (6 * n + 2 * (r : ℕ) + 1))) := by
    fun_prop
  change ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (Measure.infinitePi fun _ : ℕ => O.P)).map
    ((fun q : (ℕ → E) × (ℕ → O.Θ × O.Θ) => fun n => (q.1 n, q.2 n)) ∘
      Prod.map (fun W : ℕ → E => fun n => W (3 * n + (r : ℕ)))
        (fun z : ℕ → O.Θ => fun n => (z (6 * n + 2 * (r : ℕ)), z (6 * n + 2 * (r : ℕ) + 1)))) = _
  rw [← Measure.map_map hzip hpair, ← Measure.map_prod_map _ _ hAm hBm, hA, hB, hZ]
  rfl

end BcoDim.Persp
