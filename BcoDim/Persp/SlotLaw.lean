/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Tele
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure

/-!
# The inputs of one class of the interleaved schedule have the law of a run's inputs

The Gaussian directions of the class `r` and its noise rounds sit on disjoint index sets, so they are independent
(`psSlot_aux_disjoint`); zipping two independent sequences gives the infinite product of the zipped laws
(`psSlot_aux_zip`). Reindexing the directions with `Measure.map_infinitePi_infinitePi_of_inj` and zipping the three
blocks gives `iLaw (psLaws ...)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

/-- Zipping two independent infinite product families gives the infinite product of the zipped laws. -/
theorem psSlot_aux_zip {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : ℕ → Measure X)
    (ν : ℕ → Measure Y) [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
        (fun p : (ℕ → X) × (ℕ → Y) => fun n => (p.1 n, p.2 n)) =
      Measure.infinitePi (fun n => (μ n).prod (ν n)) := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  let T : Set (s → X × Y) := Set.pi Set.univ (fun i : s => t i)
  let G : (s → X) × (s → Y) → (s → X × Y) := fun q i => (q.1 i, q.2 i)
  let R : (ℕ → X) × (ℕ → Y) → (s → X) × (s → Y) := fun p => (s.restrict p.1, s.restrict p.2)
  have hz : Measurable (fun p : (ℕ → X) × (ℕ → Y) => fun n => (p.1 n, p.2 n)) := by fun_prop
  have hG : Measurable G := by fun_prop
  have hR : Measurable R := by fun_prop
  have hT : MeasurableSet T := MeasurableSet.univ_pi fun i => ht i
  have hGT : MeasurableSet (G ⁻¹' T) := hG hT
  have hSet : MeasurableSet (Set.pi (↑s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ => ht i
  have hpre : (fun p : (ℕ → X) × (ℕ → Y) => fun n => (p.1 n, p.2 n)) ⁻¹' Set.pi (↑s : Set ℕ) t =
      R ⁻¹' (G ⁻¹' T) := by
    ext p
    simp [R, G, T, Set.mem_pi]
  have hRmap : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map R =
      (Measure.pi fun i : s => μ i).prod (Measure.pi fun i : s => ν i) := by
    have h1 := Measure.infinitePi_map_restrict (μ := μ) (I := s)
    have h2 := Measure.infinitePi_map_restrict (μ := ν) (I := s)
    rw [← h1, ← h2]
    exact (Measure.map_prod_map _ _ (Finset.measurable_restrict s) (Finset.measurable_restrict s)).symm
  have hGmap : ((Measure.pi fun i : s => μ i).prod (Measure.pi fun i : s => ν i)).map G =
      Measure.pi fun i : s => (μ i).prod (ν i) := by
    have h := (measurePreserving_arrowProdEquivProdArrow X Y s (fun i : s => μ i)
      (fun i : s => ν i)).symm
    exact h.map_eq
  calc (((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
          (fun p : (ℕ → X) × (ℕ → Y) => fun n => (p.1 n, p.2 n))) (Set.pi (↑s : Set ℕ) t)
      = ((Measure.infinitePi μ).prod (Measure.infinitePi ν)) (R ⁻¹' (G ⁻¹' T)) := by
        rw [Measure.map_apply hz hSet, hpre]
    _ = (((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map R) (G ⁻¹' T) :=
        (Measure.map_apply hR hGT).symm
    _ = ((Measure.pi fun i : s => μ i).prod (Measure.pi fun i : s => ν i)) (G ⁻¹' T) := by
        rw [hRmap]
    _ = (((Measure.pi fun i : s => μ i).prod (Measure.pi fun i : s => ν i)).map G) T :=
        (Measure.map_apply hG hT).symm
    _ = (Measure.pi fun i : s => (μ i).prod (ν i)) T := by rw [hGmap]
    _ = ∏ i : s, (μ i).prod (ν i) (t i) := Measure.pi_pi _ _
    _ = ∏ n ∈ s, (μ n).prod (ν n) (t n) := Finset.prod_coe_sort s (fun n => (μ n).prod (ν n) (t n))

/-- A map into `ℕ → ℝ` is measurable for a given σ-algebra on its domain when each coordinate is. -/
theorem psSlot_aux_measurable_pi {Ω : Type*} [m : MeasurableSpace Ω] (F : Ω → ℕ → ℝ)
    (hF : ∀ n, Measurable fun ω => F ω n) : Measurable F :=
  measurable_pi_iff.mpr hF

/-- The σ-algebra of the coordinates `z (h n)`, `n : ℕ`, lies in the σ-algebra of the coordinates in the range of `h`. -/
theorem psSlot_aux_block_comap_le (h : ℕ → ℕ) :
    MeasurableSpace.comap (fun z : ℕ → ℝ => fun n => z (h n)) inferInstance ≤
      ⨆ i ∈ Set.range h, MeasurableSpace.comap (fun z : ℕ → ℝ => z i) inferInstance := by
  have hF : ∀ n, Measurable[⨆ i ∈ Set.range h, MeasurableSpace.comap (fun z : ℕ → ℝ => z i) inferInstance]
      (fun z : ℕ → ℝ => z (h n)) := fun n =>
    Measurable.of_comap_le (le_iSup₂ (f := fun i (_ : i ∈ Set.range h) =>
      MeasurableSpace.comap (fun z : ℕ → ℝ => z i) inferInstance) (h n) ⟨n, rfl⟩)
  exact (@psSlot_aux_measurable_pi (ℕ → ℝ)
    (⨆ i ∈ Set.range h, MeasurableSpace.comap (fun z : ℕ → ℝ => z i) inferInstance)
    (fun z n => z (h n)) hF).comap_le

/-- Two disjoint index blocks of an infinite product are independent: the pair of their restrictions has the
product of the two block laws. -/
theorem psSlot_aux_disjoint (P : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (P n)] (f g : ℕ → ℕ)
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ n m, f n ≠ g m) :
    (Measure.infinitePi P).map (fun z : ℕ → ℝ => (fun n => z (f n), fun n => z (g n))) =
      (Measure.infinitePi fun n => P (f n)).prod (Measure.infinitePi fun n => P (g n)) := by
  classical
  have hind : iIndep (fun i : ℕ => MeasurableSpace.comap (fun z : ℕ → ℝ => z i) inferInstance)
      (Measure.infinitePi P) :=
    (iIndepFun_iff_iIndep (fun _ : ℕ => (inferInstance : MeasurableSpace ℝ))
      (fun i (z : ℕ → ℝ) => z i) (Measure.infinitePi P)).mp
      (iIndepFun_infinitePi (P := P) (X := fun _ => id) fun _ => measurable_id)
  have hle : ∀ i : ℕ, MeasurableSpace.comap (fun z : ℕ → ℝ => z i) inferInstance ≤
      (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    fun i => (measurable_pi_apply i).comap_le
  have hST : Disjoint (Set.range f) (Set.range g) :=
    Set.disjoint_left.2 fun x hx hy => by
      obtain ⟨n, rfl⟩ := hx
      obtain ⟨m, hm⟩ := hy
      exact hfg n m hm.symm
  have hindep := indep_iSup_of_disjoint hle hind hST
  have hUV : IndepFun (fun z : ℕ → ℝ => fun n => z (f n)) (fun z : ℕ → ℝ => fun n => z (g n))
      (Measure.infinitePi P) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hindep (psSlot_aux_block_comap_le f))
      (psSlot_aux_block_comap_le g)
  have hUmeas : Measurable (fun z : ℕ → ℝ => fun n => z (f n)) := by fun_prop
  have hVmeas : Measurable (fun z : ℕ → ℝ => fun n => z (g n)) := by fun_prop
  rw [(indepFun_iff_map_prod_eq_prod_map_map hUmeas.aemeasurable hVmeas.aemeasurable).mp hUV,
    Measure.map_infinitePi_infinitePi_of_inj (P := P) hf,
    Measure.map_infinitePi_infinitePi_of_inj (P := P) hg]

/-- The disjoint-block law in the zipped form: the pairs `(z (f n), z (g n))` are independent across `n`. -/
theorem psSlot_aux_disjoint_zip (P : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (P n)] (f g : ℕ → ℕ)
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ n m, f n ≠ g m) :
    (Measure.infinitePi P).map (fun z : ℕ → ℝ => fun n => (z (f n), z (g n))) =
      Measure.infinitePi fun n => (P (f n)).prod (P (g n)) := by
  have hpair : Measurable (fun z : ℕ → ℝ => (fun n => z (f n), fun n => z (g n))) := by fun_prop
  have hzip : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) => fun n => (p.1 n, p.2 n)) := by fun_prop
  calc (Measure.infinitePi P).map (fun z : ℕ → ℝ => fun n => (z (f n), z (g n)))
      = (((Measure.infinitePi P).map (fun z : ℕ → ℝ => (fun n => z (f n), fun n => z (g n)))).map
          (fun p : (ℕ → ℝ) × (ℕ → ℝ) => fun n => (p.1 n, p.2 n))) := by
        rw [Measure.map_map hzip hpair]
        rfl
    _ = ((Measure.infinitePi fun n => P (f n)).prod (Measure.infinitePi fun n => P (g n))).map
          (fun p : (ℕ → ℝ) × (ℕ → ℝ) => fun n => (p.1 n, p.2 n)) := by
        rw [psSlot_aux_disjoint P f g hf hg hfg]
    _ = Measure.infinitePi fun n => (P (f n)).prod (P (g n)) :=
        psSlot_aux_zip (fun n => P (f n)) (fun n => P (g n))

/-- **Lemma "The telescoping sum"**: the inputs of the class `r` under `N(0, I)^ℕ ⊗ noiseOf N` have the law of a run's step
inputs with the noise laws `N (6n + 2r)`, `N (6n + 2r + 1)`. -/
theorem psSlot_law : PSSlotLawSpec := by
  intro E _ _ _ _ _ N r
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
  have hB : (noiseOf N).map
      (fun z : ℕ → ℝ => fun n => (z (6 * n + 2 * (r : ℕ)), z (6 * n + 2 * (r : ℕ) + 1))) =
        Measure.infinitePi fun n => ((N (6 * n + 2 * (r : ℕ)) : Measure ℝ).prod
          (N (6 * n + 2 * (r : ℕ) + 1) : Measure ℝ)) :=
    psSlot_aux_disjoint_zip (fun t => (N t : Measure ℝ)) (fun n => 6 * n + 2 * (r : ℕ))
      (fun n => 6 * n + 2 * (r : ℕ) + 1) hf2 hf3 hfg
  have hZ := psSlot_aux_zip (fun _ : ℕ => stdGaussian E) (fun n => ((N (6 * n + 2 * (r : ℕ)) : Measure ℝ).prod
    (N (6 * n + 2 * (r : ℕ) + 1) : Measure ℝ)))
  have hpair : Measurable (Prod.map (fun W : ℕ → E => fun n => W (3 * n + (r : ℕ)))
      (fun z : ℕ → ℝ => fun n => (z (6 * n + 2 * (r : ℕ)), z (6 * n + 2 * (r : ℕ) + 1)))) := by
    fun_prop
  have hzip : Measurable (fun q : (ℕ → E) × (ℕ → ℝ × ℝ) => fun n => (q.1 n, q.2 n)) := by fun_prop
  have hAm : Measurable (fun W : ℕ → E => fun n => W (3 * n + (r : ℕ))) := by fun_prop
  have hBm : Measurable (fun z : ℕ → ℝ => fun n => (z (6 * n + 2 * (r : ℕ)), z (6 * n + 2 * (r : ℕ) + 1))) := by
    fun_prop
  change ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)).map
    ((fun q : (ℕ → E) × (ℕ → ℝ × ℝ) => fun n => (q.1 n, q.2 n)) ∘
      Prod.map (fun W : ℕ → E => fun n => W (3 * n + (r : ℕ)))
        (fun z : ℕ → ℝ => fun n => (z (6 * n + 2 * (r : ℕ)), z (6 * n + 2 * (r : ℕ) + 1)))) = _
  rw [← Measure.map_map hzip hpair, ← Measure.map_prod_map _ _ hAm hBm, hA, hB, hZ]
  rfl

end BcoDim.Persp
