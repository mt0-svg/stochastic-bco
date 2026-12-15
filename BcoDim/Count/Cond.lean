/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Run

@[expose] public section

/-!
# A conditional machine

`condM A hA M₁ M₂` runs `M₁` from an input of the measurable set `A` and `M₂` from any other input; its seed is the
pair of seeds. Its expected bill and the law of its output are those of the machine it runs, for an input in `A`,
and their `not_mem` forms outside `A`; under any noise sequence `N`, the same in the noisy forms. With a machine
that halts at once as `M₁`, it skips a call on the inputs of `A`. Written for the peel of the accelerated method
of Section "The accelerated method" of version 1.2 of the paper, where an oracle call is skipped once the peel has stopped.
-/

open MeasureTheory ProbabilityTheory

open BcoDim.Lib.Bandit

namespace BcoDim.Count

open BcoDim BcoDim.Lib.Bandit.Machine

variable {X ι α : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α]

section Cond

variable (A : Set ι) (M₁ M₂ : Machine X ι α)

/-- The step of the conditional machine. -/
def condStep : M₁.S ⊕ M₂.S → ℝ → M₁.S ⊕ M₂.S
  | Sum.inl s, y => Sum.inl (M₁.step s y)
  | Sum.inr s, y => Sum.inr (M₂.step s y)

/-- The initial state of the conditional machine. -/
noncomputable def condInit (i : ι) (ω : M₁.Ω × M₂.Ω) : M₁.S ⊕ M₂.S := by
  classical
  exact if i ∈ A then Sum.inl (M₁.init i ω.1) else Sum.inr (M₂.init i ω.2)

/-- The halted states of the conditional machine. -/
def condHalt : Set (M₁.S ⊕ M₂.S) := Sum.inl '' M₁.halt ∪ Sum.inr '' M₂.halt

lemma inl_mem_condHalt {s : M₁.S} : (Sum.inl s : M₁.S ⊕ M₂.S) ∈ condHalt M₁ M₂ ↔ s ∈ M₁.halt := by
  constructor
  · rintro (⟨s', hs', h⟩ | ⟨s', _, h⟩)
    · cases h; exact hs'
    · cases h
  · intro h; exact Or.inl ⟨s, h, rfl⟩

lemma inr_mem_condHalt {s : M₂.S} : (Sum.inr s : M₁.S ⊕ M₂.S) ∈ condHalt M₁ M₂ ↔ s ∈ M₂.halt := by
  constructor
  · rintro (⟨s', _, h⟩ | ⟨s', hs', h⟩)
    · cases h
    · cases h; exact hs'
  · intro h; exact Or.inr ⟨s, h, rfl⟩

lemma measurable_condStep : Measurable fun p : (M₁.S ⊕ M₂.S) × ℝ => condStep M₁ M₂ p.1 p.2 := by
  let e := MeasurableEquiv.sumProdDistrib M₁.S M₂.S ℝ
  have h : Measurable ((fun p : (M₁.S ⊕ M₂.S) × ℝ => condStep M₁ M₂ p.1 p.2) ∘ e.symm) := by
    have heq : (fun p : (M₁.S ⊕ M₂.S) × ℝ => condStep M₁ M₂ p.1 p.2) ∘ e.symm =
        Sum.elim (fun q : M₁.S × ℝ => (Sum.inl (M₁.step q.1 q.2) : M₁.S ⊕ M₂.S))
          (fun q : M₂.S × ℝ => (Sum.inr (M₂.step q.1 q.2) : M₁.S ⊕ M₂.S)) := by
      funext q
      rcases q with ⟨s, y⟩ | ⟨s, y⟩ <;> rfl
    rw [heq]
    exact (measurable_inl.comp M₁.measurable_step).sumElim (measurable_inr.comp M₂.measurable_step)
  exact (MeasurableEquiv.measurable_comp_iff e.symm).1 h

lemma feed_condStep_inl (s : M₁.S) (y : ℕ → ℝ) :
    ∀ t, feed (condStep M₁ M₂) (condHalt M₁ M₂) (Sum.inl s) y t = Sum.inl (feed M₁.step M₁.halt s y t)
  | 0 => rfl
  | t + 1 => by
    have ih := feed_condStep_inl s y t
    by_cases h : feed M₁.step M₁.halt s y t ∈ M₁.halt
    · rw [feed_succ_of_mem (by rw [ih]; exact (inl_mem_condHalt M₁ M₂).2 h), ih, feed_succ_of_mem h]
    · rw [feed_succ_of_not_mem (by rw [ih]; exact fun h' => h ((inl_mem_condHalt M₁ M₂).1 h')), ih,
        feed_succ_of_not_mem h]
      rfl

lemma feed_condStep_inr (s : M₂.S) (y : ℕ → ℝ) :
    ∀ t, feed (condStep M₁ M₂) (condHalt M₁ M₂) (Sum.inr s) y t = Sum.inr (feed M₂.step M₂.halt s y t)
  | 0 => rfl
  | t + 1 => by
    have ih := feed_condStep_inr s y t
    by_cases h : feed M₂.step M₂.halt s y t ∈ M₂.halt
    · rw [feed_succ_of_mem (by rw [ih]; exact (inr_mem_condHalt M₁ M₂).2 h), ih, feed_succ_of_mem h]
    · rw [feed_succ_of_not_mem (by rw [ih]; exact fun h' => h ((inr_mem_condHalt M₁ M₂).1 h')), ih,
        feed_succ_of_not_mem h]
      rfl

variable {A} (hA : MeasurableSet A)

/-- Run `M₁` from an input of `A`, `M₂` from any other input. -/
@[reducible] noncomputable def condM : Machine X ι α where
  S := M₁.S ⊕ M₂.S
  Ω := M₁.Ω × M₂.Ω
  μ := M₁.μ.prod M₂.μ
  init := condInit A M₁ M₂
  act := Sum.elim M₁.act M₂.act
  step := condStep M₁ M₂
  halt := condHalt M₁ M₂
  out := Sum.elim M₁.out M₂.out
  bound := max M₁.bound M₂.bound
  measurable_init := by
    classical
    unfold condInit
    exact Measurable.ite (hA.preimage measurable_fst)
      (measurable_inl.comp (M₁.measurable_init.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
      (measurable_inr.comp (M₂.measurable_init.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  measurable_act := M₁.measurable_act.sumElim M₂.measurable_act
  measurable_step := measurable_condStep M₁ M₂
  measurableSet_halt := M₁.measurableSet_halt.inl_image.union M₂.measurableSet_halt.inr_image
  measurable_out := M₁.measurable_out.sumElim M₂.measurable_out
  halts i ω y := by
    classical
    unfold condInit
    split_ifs
    · rw [feed_condStep_inl, inl_mem_condHalt]
      have h := M₁.halts i ω.1 y
      rw [feed_stays h _ (le_max_left _ _)]; exact h
    · rw [feed_condStep_inr, inr_mem_condHalt]
      have h := M₂.halts i ω.2 y
      rw [feed_stays h _ (le_max_right _ _)]; exact h

variable {ℓ : X → ℝ} {b : X → ENNReal}

lemma condM_traj_inl (s : M₁.S) (z : ℕ → ℝ) :
    ∀ t, (condM M₁ M₂ hA).traj ℓ (Sum.inl s) z t = Sum.inl (M₁.traj ℓ s z t)
  | 0 => rfl
  | t + 1 => by
    have ih := condM_traj_inl s z t
    by_cases h : M₁.traj ℓ s z t ∈ M₁.halt
    · rw [traj_succ_of_mem (by rw [ih]; exact (inl_mem_condHalt M₁ M₂).2 h), ih, traj_succ_of_mem h]
    · rw [traj_succ_of_not_mem (by rw [ih]; exact fun h' => h ((inl_mem_condHalt M₁ M₂).1 h')), ih,
        traj_succ_of_not_mem h]
      rfl

lemma condM_traj_inr (s : M₂.S) (z : ℕ → ℝ) :
    ∀ t, (condM M₁ M₂ hA).traj ℓ (Sum.inr s) z t = Sum.inr (M₂.traj ℓ s z t)
  | 0 => rfl
  | t + 1 => by
    have ih := condM_traj_inr s z t
    by_cases h : M₂.traj ℓ s z t ∈ M₂.halt
    · rw [traj_succ_of_mem (by rw [ih]; exact (inr_mem_condHalt M₁ M₂).2 h), ih, traj_succ_of_mem h]
    · rw [traj_succ_of_not_mem (by rw [ih]; exact fun h' => h ((inr_mem_condHalt M₁ M₂).1 h')), ih,
        traj_succ_of_not_mem h]
      rfl

lemma condM_costN_inl (k : ℕ) (s : M₁.S) (z : ℕ → ℝ) :
    (condM M₁ M₂ hA).costN ℓ b k (Sum.inl s) z = M₁.costN ℓ b k s z := by
  unfold costN
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [condM_traj_inl]
  by_cases h : M₁.traj ℓ s z t ∈ M₁.halt
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 ((inl_mem_condHalt M₁ M₂).2 h)),
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 h)]
  · rw [Set.indicator_of_mem (show _ ∈ (condM M₁ M₂ hA).haltᶜ from fun h' => h ((inl_mem_condHalt M₁ M₂).1 h')),
      Set.indicator_of_mem (show _ ∈ M₁.haltᶜ from h)]
    rfl

lemma condM_costN_inr (k : ℕ) (s : M₂.S) (z : ℕ → ℝ) :
    (condM M₁ M₂ hA).costN ℓ b k (Sum.inr s) z = M₂.costN ℓ b k s z := by
  unfold costN
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [condM_traj_inr]
  by_cases h : M₂.traj ℓ s z t ∈ M₂.halt
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 ((inr_mem_condHalt M₁ M₂).2 h)),
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 h)]
  · rw [Set.indicator_of_mem (show _ ∈ (condM M₁ M₂ hA).haltᶜ from fun h' => h ((inr_mem_condHalt M₁ M₂).1 h')),
      Set.indicator_of_mem (show _ ∈ M₂.haltᶜ from h)]
    rfl

lemma measurable_seed_fst : Measurable fun p : (M₁.Ω × M₂.Ω) × (ℕ → ℝ) => (p.1.1, p.2) :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd

lemma measurable_seed_snd : Measurable fun p : (M₁.Ω × M₂.Ω) × (ℕ → ℝ) => (p.1.2, p.2) :=
  (measurable_snd.comp measurable_fst).prodMk measurable_snd

lemma condM_final_inl {s : M₁.S} (hs : M₁.HaltsWithin s M₁.bound) (z : ℕ → ℝ) :
    (condM M₁ M₂ hA).final ℓ (Sum.inl s) z = Sum.inl (M₁.final ℓ s z) := by
  unfold final
  rw [condM_traj_inl, traj_stays hs.traj_mem _ (le_max_left _ _)]

lemma condM_final_inr {s : M₂.S} (hs : M₂.HaltsWithin s M₂.bound) (z : ℕ → ℝ) :
    (condM M₁ M₂ hA).final ℓ (Sum.inr s) z = Sum.inr (M₂.final ℓ s z) := by
  unfold final
  rw [condM_traj_inr, traj_stays hs.traj_mem _ (le_max_right _ _)]

lemma condM_cost_inl {s : M₁.S} (hs : M₁.HaltsWithin s M₁.bound) (z : ℕ → ℝ) :
    (condM M₁ M₂ hA).cost ℓ b (Sum.inl s) z = M₁.cost ℓ b s z := by
  rw [cost_eq_costN, condM_costN_inl, costN_stable hs (le_max_left _ _), cost_eq_costN]

lemma condM_cost_inr {s : M₂.S} (hs : M₂.HaltsWithin s M₂.bound) (z : ℕ → ℝ) :
    (condM M₁ M₂ hA).cost ℓ b (Sum.inr s) z = M₂.cost ℓ b s z := by
  rw [cost_eq_costN, condM_costN_inr, costN_stable hs (le_max_right _ _), cost_eq_costN]

lemma condM_init_of_mem {i : ι} (hi : i ∈ A) (ω : M₁.Ω × M₂.Ω) :
    (condM M₁ M₂ hA).init i ω = Sum.inl (M₁.init i ω.1) := by
  classical
  simp only [condInit, hi, ↓reduceIte]

lemma condM_init_of_not_mem {i : ι} (hi : i ∉ A) (ω : M₁.Ω × M₂.Ω) :
    (condM M₁ M₂ hA).init i ω = Sum.inr (M₂.init i ω.2) := by
  classical
  simp only [condInit, hi, ↓reduceIte]

/-! ### Under any noise sequence -/

/-- The marginal of the first seed and the noise, for any law of the noise. -/
lemma map_seedN_fst (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν] :
    ((M₁.μ.prod M₂.μ).prod ν).map (fun p => (p.1.1, p.2)) = M₁.μ.prod ν := by
  rw [show (fun p : (M₁.Ω × M₂.Ω) × (ℕ → ℝ) => (p.1.1, p.2)) = Prod.map Prod.fst id from rfl,
    ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_fst_prod, Measure.map_id,
    measure_univ, one_smul]

/-- The marginal of the second seed and the noise, for any law of the noise. -/
lemma map_seedN_snd (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν] :
    ((M₁.μ.prod M₂.μ).prod ν).map (fun p => (p.1.2, p.2)) = M₂.μ.prod ν := by
  rw [show (fun p : (M₁.Ω × M₂.Ω) × (ℕ → ℝ) => (p.1.2, p.2)) = Prod.map Prod.snd id from rfl,
    ← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_snd_prod, Measure.map_id,
    measure_univ, one_smul]

lemma ecostN_condM_of_mem (hℓ : Measurable ℓ) (hb : Measurable b) (N : NoiseSeq) {i : ι} (hi : i ∈ A) :
    (condM M₁ M₂ hA).ecostN N ℓ b i = M₁.ecostN N ℓ b i := by
  have hG : Measurable fun q : M₁.Ω × (ℕ → ℝ) => M₁.cost ℓ b (M₁.init i q.1) q.2 :=
    (measurable_costN hℓ hb M₁.bound).comp ((M₁.measurable_init_left i).prodMap measurable_id)
  have e : (fun p : (M₁.Ω × M₂.Ω) × (ℕ → ℝ) => (condM M₁ M₂ hA).cost ℓ b ((condM M₁ M₂ hA).init i p.1) p.2) =
      fun p => M₁.cost ℓ b (M₁.init i p.1.1) p.2 := by
    funext p
    rw [condM_init_of_mem M₁ M₂ hA hi, condM_cost_inl M₁ M₂ hA (M₁.haltsWithin_init i p.1.1)]
  unfold ecostN PN
  rw [e, ← map_seedN_fst M₁ M₂, lintegral_map hG (measurable_seed_fst M₁ M₂)]

lemma ecostN_condM_of_not_mem (hℓ : Measurable ℓ) (hb : Measurable b) (N : NoiseSeq) {i : ι} (hi : i ∉ A) :
    (condM M₁ M₂ hA).ecostN N ℓ b i = M₂.ecostN N ℓ b i := by
  have hG : Measurable fun q : M₂.Ω × (ℕ → ℝ) => M₂.cost ℓ b (M₂.init i q.1) q.2 :=
    (measurable_costN hℓ hb M₂.bound).comp ((M₂.measurable_init_left i).prodMap measurable_id)
  have e : (fun p : (M₁.Ω × M₂.Ω) × (ℕ → ℝ) => (condM M₁ M₂ hA).cost ℓ b ((condM M₁ M₂ hA).init i p.1) p.2) =
      fun p => M₂.cost ℓ b (M₂.init i p.1.2) p.2 := by
    funext p
    rw [condM_init_of_not_mem M₁ M₂ hA hi, condM_cost_inr M₁ M₂ hA (M₂.haltsWithin_init i p.1.2)]
  unfold ecostN PN
  rw [e, ← map_seedN_snd M₁ M₂, lintegral_map hG (measurable_seed_snd M₁ M₂)]

lemma olawN_condM_of_mem (hℓ : Measurable ℓ) (N : NoiseSeq) {i : ι} (hi : i ∈ A) :
    (condM M₁ M₂ hA).olawN N ℓ i = M₁.olawN N ℓ i := by
  have e : (fun p : (M₁.Ω × M₂.Ω) × (ℕ → ℝ) =>
      (condM M₁ M₂ hA).out ((condM M₁ M₂ hA).final ℓ ((condM M₁ M₂ hA).init i p.1) p.2)) =
      (fun q : M₁.Ω × (ℕ → ℝ) => M₁.out (M₁.final ℓ (M₁.init i q.1) q.2)) ∘ fun p => (p.1.1, p.2) := by
    funext p
    rw [condM_init_of_mem M₁ M₂ hA hi, condM_final_inl M₁ M₂ hA (M₁.haltsWithin_init i p.1.1)]
    rfl
  unfold olawN PN
  rw [e, ← Measure.map_map (M₁.measurable_out_final hℓ i) (measurable_seed_fst M₁ M₂), map_seedN_fst]

lemma olawN_condM_of_not_mem (hℓ : Measurable ℓ) (N : NoiseSeq) {i : ι} (hi : i ∉ A) :
    (condM M₁ M₂ hA).olawN N ℓ i = M₂.olawN N ℓ i := by
  have e : (fun p : (M₁.Ω × M₂.Ω) × (ℕ → ℝ) =>
      (condM M₁ M₂ hA).out ((condM M₁ M₂ hA).final ℓ ((condM M₁ M₂ hA).init i p.1) p.2)) =
      (fun q : M₂.Ω × (ℕ → ℝ) => M₂.out (M₂.final ℓ (M₂.init i q.1) q.2)) ∘ fun p => (p.1.2, p.2) := by
    funext p
    rw [condM_init_of_not_mem M₁ M₂ hA hi, condM_final_inr M₁ M₂ hA (M₂.haltsWithin_init i p.1.2)]
    rfl
  unfold olawN PN
  rw [e, ← Measure.map_map (M₂.measurable_out_final hℓ i) (measurable_seed_snd M₁ M₂), map_seedN_snd]

end Cond

end BcoDim.Count
