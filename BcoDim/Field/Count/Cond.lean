/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Cond
public import BcoDim.Lib.Bandit.Field.Run

@[expose] public section

/-!
# A conditional machine against a random oracle

Field port of BcoDim/Count/Cond.lean (N3), lemma for lemma. The conditional machine `condM` and its step, initial
state and halted states are noise-free: they are reused from the original module. What reads the semantics is
ported here against a random oracle `O : ROracle X` (BcoDim/Lib/Bandit/Field/Run.lean), with the parameter sequence
`θ : ℕ → O.Θ` in place of the noise `z`: the states and bills of `condM` against `O`, the expected bill and the law of
its output for an input in `A` and outside it. The law of the parameters is the same at every round, so no shift of
the oracle appears, and the oracle `O` carries the loss: the oracle argument `ℓ` of the original is not repeated.
-/

open MeasureTheory ProbabilityTheory

open BcoDim.Lib.Bandit

namespace BcoDim.Count

open BcoDim BcoDim.Lib.Bandit.Machine

variable {X ι α : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α]

section CondF

variable {A : Set ι} (M₁ M₂ : Machine X ι α) (hA : MeasurableSet A)

variable {b : X → ENNReal}

lemma condM_trajF_inl (O : ROracle X) (s : M₁.S) (θ : ℕ → O.Θ) :
    ∀ t, (condM M₁ M₂ hA).trajF O (Sum.inl s) θ t = Sum.inl (M₁.trajF O s θ t)
  | 0 => rfl
  | t + 1 => by
    have ih := condM_trajF_inl O s θ t
    by_cases h : M₁.trajF O s θ t ∈ M₁.halt
    · rw [trajF_succ_of_mem (by rw [ih]; exact (inl_mem_condHalt M₁ M₂).2 h), ih, trajF_succ_of_mem h]
    · rw [trajF_succ_of_not_mem (by rw [ih]; exact fun h' => h ((inl_mem_condHalt M₁ M₂).1 h')), ih,
        trajF_succ_of_not_mem h]
      rfl

lemma condM_trajF_inr (O : ROracle X) (s : M₂.S) (θ : ℕ → O.Θ) :
    ∀ t, (condM M₁ M₂ hA).trajF O (Sum.inr s) θ t = Sum.inr (M₂.trajF O s θ t)
  | 0 => rfl
  | t + 1 => by
    have ih := condM_trajF_inr O s θ t
    by_cases h : M₂.trajF O s θ t ∈ M₂.halt
    · rw [trajF_succ_of_mem (by rw [ih]; exact (inr_mem_condHalt M₁ M₂).2 h), ih, trajF_succ_of_mem h]
    · rw [trajF_succ_of_not_mem (by rw [ih]; exact fun h' => h ((inr_mem_condHalt M₁ M₂).1 h')), ih,
        trajF_succ_of_not_mem h]
      rfl

lemma condM_costF_inl (O : ROracle X) (b : X → ENNReal) (k : ℕ) (s : M₁.S) (θ : ℕ → O.Θ) :
    (condM M₁ M₂ hA).costF O b k (Sum.inl s) θ = M₁.costF O b k s θ := by
  unfold costF
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [condM_trajF_inl]
  by_cases h : M₁.trajF O s θ t ∈ M₁.halt
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 ((inl_mem_condHalt M₁ M₂).2 h)),
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 h)]
  · rw [Set.indicator_of_mem (show _ ∈ (condM M₁ M₂ hA).haltᶜ from fun h' => h ((inl_mem_condHalt M₁ M₂).1 h')),
      Set.indicator_of_mem (show _ ∈ M₁.haltᶜ from h)]
    rfl

lemma condM_costF_inr (O : ROracle X) (b : X → ENNReal) (k : ℕ) (s : M₂.S) (θ : ℕ → O.Θ) :
    (condM M₁ M₂ hA).costF O b k (Sum.inr s) θ = M₂.costF O b k s θ := by
  unfold costF
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [condM_trajF_inr]
  by_cases h : M₂.trajF O s θ t ∈ M₂.halt
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 ((inr_mem_condHalt M₁ M₂).2 h)),
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 h)]
  · rw [Set.indicator_of_mem (show _ ∈ (condM M₁ M₂ hA).haltᶜ from fun h' => h ((inr_mem_condHalt M₁ M₂).1 h')),
      Set.indicator_of_mem (show _ ∈ M₂.haltᶜ from h)]
    rfl

lemma condM_trajF_bound_inl {s : M₁.S} (hs : M₁.HaltsWithin s M₁.bound) (O : ROracle X) (θ : ℕ → O.Θ) :
    (condM M₁ M₂ hA).trajF O (Sum.inl s) θ (condM M₁ M₂ hA).bound = Sum.inl (M₁.trajF O s θ M₁.bound) := by
  rw [condM_trajF_inl, trajF_stays (hs.trajF_mem (O := O) (θ := θ)) _ (le_max_left _ _)]

lemma condM_trajF_bound_inr {s : M₂.S} (hs : M₂.HaltsWithin s M₂.bound) (O : ROracle X) (θ : ℕ → O.Θ) :
    (condM M₁ M₂ hA).trajF O (Sum.inr s) θ (condM M₁ M₂ hA).bound = Sum.inr (M₂.trajF O s θ M₂.bound) := by
  rw [condM_trajF_inr, trajF_stays (hs.trajF_mem (O := O) (θ := θ)) _ (le_max_right _ _)]

lemma condM_costF_bound_inl {s : M₁.S} (hs : M₁.HaltsWithin s M₁.bound) (O : ROracle X) (b : X → ENNReal)
    (θ : ℕ → O.Θ) :
    (condM M₁ M₂ hA).costF O b (condM M₁ M₂ hA).bound (Sum.inl s) θ = M₁.costF O b M₁.bound s θ := by
  rw [condM_costF_inl, costF_stable hs (le_max_left _ _)]

lemma condM_costF_bound_inr {s : M₂.S} (hs : M₂.HaltsWithin s M₂.bound) (O : ROracle X) (b : X → ENNReal)
    (θ : ℕ → O.Θ) :
    (condM M₁ M₂ hA).costF O b (condM M₁ M₂ hA).bound (Sum.inr s) θ = M₂.costF O b M₂.bound s θ := by
  rw [condM_costF_inr, costF_stable hs (le_max_right _ _)]

/-! ### Under a random oracle -/

/-- The marginal of the first seed and the parameters, for any law of the parameter sequence. -/
lemma map_seedF_fst {Θ : Type} [MeasurableSpace Θ] (ν : Measure (ℕ → Θ)) [IsProbabilityMeasure ν] :
    ((M₁.μ.prod M₂.μ).prod ν).map (fun p => (p.1.1, p.2)) = M₁.μ.prod ν := by
  rw [show (fun p : (M₁.Ω × M₂.Ω) × (ℕ → Θ) => (p.1.1, p.2)) = Prod.map Prod.fst id from rfl,
    ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_fst_prod, Measure.map_id,
    measure_univ, one_smul]

/-- The marginal of the second seed and the parameters, for any law of the parameter sequence. -/
lemma map_seedF_snd {Θ : Type} [MeasurableSpace Θ] (ν : Measure (ℕ → Θ)) [IsProbabilityMeasure ν] :
    ((M₁.μ.prod M₂.μ).prod ν).map (fun p => (p.1.2, p.2)) = M₂.μ.prod ν := by
  rw [show (fun p : (M₁.Ω × M₂.Ω) × (ℕ → Θ) => (p.1.2, p.2)) = Prod.map Prod.snd id from rfl,
    ← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_snd_prod, Measure.map_id,
    measure_univ, one_smul]

lemma measurable_seedF_fst {Θ : Type} [MeasurableSpace Θ] :
    Measurable fun p : (M₁.Ω × M₂.Ω) × (ℕ → Θ) => (p.1.1, p.2) :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd

lemma measurable_seedF_snd {Θ : Type} [MeasurableSpace Θ] :
    Measurable fun p : (M₁.Ω × M₂.Ω) × (ℕ → Θ) => (p.1.2, p.2) :=
  (measurable_snd.comp measurable_fst).prodMk measurable_snd

lemma ecostF_condM_of_mem (hb : Measurable b) (O : ROracle X) {i : ι} (hi : i ∈ A) :
    (condM M₁ M₂ hA).ecostF O b i = M₁.ecostF O b i := by
  have hG : Measurable fun q : M₁.Ω × (ℕ → O.Θ) => M₁.costF O b M₁.bound (M₁.init i q.1) q.2 :=
    (measurable_costF (M := M₁) (O := O) hb M₁.bound).comp ((M₁.measurable_init_left i).prodMap measurable_id)
  have e : (fun p : (M₁.Ω × M₂.Ω) × (ℕ → O.Θ) =>
      (condM M₁ M₂ hA).costF O b (condM M₁ M₂ hA).bound ((condM M₁ M₂ hA).init i p.1) p.2) =
      fun p => M₁.costF O b M₁.bound (M₁.init i p.1.1) p.2 := by
    funext p
    rw [condM_init_of_mem M₁ M₂ hA hi, condM_costF_bound_inl M₁ M₂ hA (M₁.haltsWithin_init i p.1.1)]
  unfold ecostF PF
  rw [e, ← map_seedF_fst M₁ M₂ O.seqLaw, lintegral_map hG (measurable_seedF_fst M₁ M₂)]

lemma ecostF_condM_of_not_mem (hb : Measurable b) (O : ROracle X) {i : ι} (hi : i ∉ A) :
    (condM M₁ M₂ hA).ecostF O b i = M₂.ecostF O b i := by
  have hG : Measurable fun q : M₂.Ω × (ℕ → O.Θ) => M₂.costF O b M₂.bound (M₂.init i q.1) q.2 :=
    (measurable_costF (M := M₂) (O := O) hb M₂.bound).comp ((M₂.measurable_init_left i).prodMap measurable_id)
  have e : (fun p : (M₁.Ω × M₂.Ω) × (ℕ → O.Θ) =>
      (condM M₁ M₂ hA).costF O b (condM M₁ M₂ hA).bound ((condM M₁ M₂ hA).init i p.1) p.2) =
      fun p => M₂.costF O b M₂.bound (M₂.init i p.1.2) p.2 := by
    funext p
    rw [condM_init_of_not_mem M₁ M₂ hA hi, condM_costF_bound_inr M₁ M₂ hA (M₂.haltsWithin_init i p.1.2)]
  unfold ecostF PF
  rw [e, ← map_seedF_snd M₁ M₂ O.seqLaw, lintegral_map hG (measurable_seedF_snd M₁ M₂)]

lemma olawF_condM_of_mem (O : ROracle X) {i : ι} (hi : i ∈ A) :
    (condM M₁ M₂ hA).olawF O i = M₁.olawF O i := by
  have e : (fun p : (M₁.Ω × M₂.Ω) × (ℕ → O.Θ) =>
      (condM M₁ M₂ hA).out ((condM M₁ M₂ hA).trajF O ((condM M₁ M₂ hA).init i p.1) p.2
        (condM M₁ M₂ hA).bound)) =
      (fun q : M₁.Ω × (ℕ → O.Θ) => M₁.out (M₁.trajF O (M₁.init i q.1) q.2 M₁.bound)) ∘ fun p => (p.1.1, p.2) := by
    funext p
    rw [condM_init_of_mem M₁ M₂ hA hi, condM_trajF_bound_inl M₁ M₂ hA (M₁.haltsWithin_init i p.1.1)]
    rfl
  unfold olawF PF
  rw [e, ← Measure.map_map (measurable_out_finalF (M := M₁) (O := O) i) (measurable_seedF_fst M₁ M₂),
    map_seedF_fst M₁ M₂ O.seqLaw]

lemma olawF_condM_of_not_mem (O : ROracle X) {i : ι} (hi : i ∉ A) :
    (condM M₁ M₂ hA).olawF O i = M₂.olawF O i := by
  have e : (fun p : (M₁.Ω × M₂.Ω) × (ℕ → O.Θ) =>
      (condM M₁ M₂ hA).out ((condM M₁ M₂ hA).trajF O ((condM M₁ M₂ hA).init i p.1) p.2
        (condM M₁ M₂ hA).bound)) =
      (fun q : M₂.Ω × (ℕ → O.Θ) => M₂.out (M₂.trajF O (M₂.init i q.1) q.2 M₂.bound)) ∘ fun p => (p.1.2, p.2) := by
    funext p
    rw [condM_init_of_not_mem M₁ M₂ hA hi, condM_trajF_bound_inr M₁ M₂ hA (M₂.haltsWithin_init i p.1.2)]
    rfl
  unfold olawF PF
  rw [e, ← Measure.map_map (measurable_out_finalF (M := M₂) (O := O) i) (measurable_seedF_snd M₁ M₂),
    map_seedF_snd M₁ M₂ O.seqLaw]

end CondF

end BcoDim.Count
