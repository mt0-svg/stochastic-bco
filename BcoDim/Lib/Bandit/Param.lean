/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Chain
public import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Parametric machines

A procedure of the top stage reads data `θ` that the earlier phases of the same run compute at random (a level, a
frame), so it must be one machine with `θ` in its input, built before the loss and measurable in `θ` jointly. A
parametric machine `PMachine Θ X ι α` is a machine whose initial state, play, step, halted set and output read `θ`,
jointly measurably; its states, seeds, seed law and bound do not depend on `θ`.

* `M.freeze θ : Machine X ι α`, the machine at the parameter `θ`;
* `M.toMachine : Machine X (Θ × ι) α`, the parameter in the input and carried in the state;
* the transfer: `toMachine` from `(θ, i)` has the bill, the output law and the bill of the first `k` plays of
  `M.freeze θ` from `i`;
* the combinators, each with its `freeze` lemma, proved by `rfl` on variables: `const` (a machine that ignores `θ`),
  `ofInput` (a machine with `θ` in its input: frozen, it is its `comap` at `θ`), `comap` (a map of the input that
  may read `θ`), `pure`, `bind`, `andThen`, `iter`. The combinators `condM` and `iterM` are in
  `BcoDim/Count/ParamCount.lean`.

A procedure written with these combinators, frozen at `θ`, is the same procedure written with the combinators of
`Machine` from the frozen parts (rewrite with the `freeze_*` lemmas); its theorems at a fixed `θ` then transfer to
`toMachine` through the transfer above.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

/-- A machine that reads a parameter `θ : Θ` in its initial state, its play, its step, its halted set and its output,
jointly measurably in `θ`. -/
structure PMachine (Θ X ι α : Type) [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace ι]
    [MeasurableSpace α] : Type 1 where
  /-- The states. -/
  S : Type
  [instS : MeasurableSpace S]
  /-- The seeds. -/
  Ω : Type
  [instΩ : MeasurableSpace Ω]
  /-- The law of the seed. -/
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  /-- The state at the start, from the parameter, the input and the seed. -/
  init : Θ → ι → Ω → S
  /-- The point played in a state. -/
  act : Θ → S → X
  /-- The next state after an observation. -/
  step : Θ → S → ℝ → S
  /-- The halted states. -/
  halt : Θ → Set S
  /-- The output of a halted state. -/
  out : Θ → S → α
  /-- A bound on the number of plays of every run. -/
  bound : ℕ
  measurable_init : Measurable fun p : Θ × (ι × Ω) => init p.1 p.2.1 p.2.2
  measurable_act : Measurable fun p : Θ × S => act p.1 p.2
  measurable_step : Measurable fun p : Θ × (S × ℝ) => step p.1 p.2.1 p.2.2
  measurableSet_halt : MeasurableSet {p : Θ × S | p.2 ∈ halt p.1}
  measurable_out : Measurable fun p : Θ × S => out p.1 p.2
  halts : ∀ θ i ω (y : ℕ → ℝ), feed (step θ) (halt θ) (init θ i ω) y bound ∈ halt θ

attribute [instance] PMachine.instS PMachine.instΩ PMachine.prob

namespace PMachine

variable {Θ X ι ι' α β γ : Type} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace ι']
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-! ### Measurability on sums, with a parameter -/

section Sum

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

lemma measurable_param_sum {f : Θ × (A ⊕ B) → γ} (h1 : Measurable fun q : Θ × A => f (q.1, Sum.inl q.2))
    (h2 : Measurable fun q : Θ × B => f (q.1, Sum.inr q.2)) : Measurable f := by
  let e := MeasurableEquiv.prodSumDistrib Θ A B
  have h : Measurable (f ∘ e.symm) := by
    apply measurable_fun_sum
    · have he : (f ∘ e.symm) ∘ Sum.inl = fun q : Θ × A => f (q.1, Sum.inl q.2) := by funext q; rfl
      rw [he]; exact h1
    · have he : (f ∘ e.symm) ∘ Sum.inr = fun q : Θ × B => f (q.1, Sum.inr q.2) := by funext q; rfl
      rw [he]; exact h2
  exact (MeasurableEquiv.measurable_comp_iff e.symm).1 h

lemma measurable_param_sum_prod {f : Θ × ((A ⊕ B) × ℝ) → γ}
    (h1 : Measurable fun q : Θ × (A × ℝ) => f (q.1, (Sum.inl q.2.1, q.2.2)))
    (h2 : Measurable fun q : Θ × (B × ℝ) => f (q.1, (Sum.inr q.2.1, q.2.2))) : Measurable f := by
  let e : Θ × ((A ⊕ B) × ℝ) ≃ᵐ Θ × ((A × ℝ) ⊕ (B × ℝ)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl Θ) (MeasurableEquiv.sumProdDistrib A B ℝ)
  have h : Measurable (f ∘ e.symm) := by
    apply measurable_param_sum
    · have he : (fun q : Θ × (A × ℝ) => (f ∘ e.symm) (q.1, Sum.inl q.2)) =
          fun q : Θ × (A × ℝ) => f (q.1, (Sum.inl q.2.1, q.2.2)) := by funext q; rfl
      rw [he]; exact h1
    · have he : (fun q : Θ × (B × ℝ) => (f ∘ e.symm) (q.1, Sum.inr q.2)) =
          fun q : Θ × (B × ℝ) => f (q.1, (Sum.inr q.2.1, q.2.2)) := by funext q; rfl
      rw [he]; exact h2
  exact (MeasurableEquiv.measurable_comp_iff e.symm).1 h

lemma measurableSet_param_sum {T : Set (Θ × (A ⊕ B))}
    (h1 : MeasurableSet {q : Θ × A | (q.1, Sum.inl q.2) ∈ T})
    (h2 : MeasurableSet {q : Θ × B | (q.1, Sum.inr q.2) ∈ T}) : MeasurableSet T := by
  have h : Measurable fun p : Θ × (A ⊕ B) => p ∈ T :=
    measurable_param_sum (measurableSet_setOfPred.1 h1) (measurableSet_setOfPred.1 h2)
  exact measurableSet_setOfPred.2 h

end Sum

/-! ### The machine at a parameter, and the parameter in the input -/

/-- The machine at the parameter `θ`. -/
@[reducible] noncomputable def freeze (M : PMachine Θ X ι α) (θ : Θ) : Machine X ι α where
  S := M.S
  Ω := M.Ω
  μ := M.μ
  init := M.init θ
  act := M.act θ
  step := M.step θ
  halt := M.halt θ
  out := M.out θ
  bound := M.bound
  measurable_init := M.measurable_init.comp measurable_prodMk_left
  measurable_act := M.measurable_act.comp measurable_prodMk_left
  measurable_step := M.measurable_step.comp measurable_prodMk_left
  measurableSet_halt := measurable_prodMk_left M.measurableSet_halt
  measurable_out := M.measurable_out.comp measurable_prodMk_left
  halts := M.halts θ

lemma feed_param (M : PMachine Θ X ι α) (θ : Θ) (s : M.S) (y : ℕ → ℝ) :
    ∀ t, feed (fun s' a => (s'.1, M.step s'.1 s'.2 a)) {s' : Θ × M.S | s'.2 ∈ M.halt s'.1} (θ, s) y t =
      (θ, feed (M.step θ) (M.halt θ) s y t)
  | 0 => rfl
  | t + 1 => by
    have ih := feed_param M θ s y t
    by_cases h : feed (M.step θ) (M.halt θ) s y t ∈ M.halt θ
    · rw [feed_succ_of_mem (by rw [ih]; exact h), ih, feed_succ_of_mem h]
    · rw [feed_succ_of_not_mem (by rw [ih]; exact h), ih, feed_succ_of_not_mem h]

/-- The parametric machine with the parameter in its input, carried in its state. -/
@[reducible] noncomputable def toMachine (M : PMachine Θ X ι α) : Machine X (Θ × ι) α where
  S := Θ × M.S
  Ω := M.Ω
  μ := M.μ
  init p ω := (p.1, M.init p.1 p.2 ω)
  act s := M.act s.1 s.2
  step s a := (s.1, M.step s.1 s.2 a)
  halt := {s | s.2 ∈ M.halt s.1}
  out s := M.out s.1 s.2
  bound := M.bound
  measurable_init := measurable_fst.fst.prodMk
    (M.measurable_init.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  measurable_act := M.measurable_act
  measurable_step := measurable_fst.fst.prodMk
    (M.measurable_step.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  measurableSet_halt := M.measurableSet_halt
  measurable_out := M.measurable_out
  halts p ω y := by
    show feed (fun s' a => (s'.1, M.step s'.1 s'.2 a)) {s' : Θ × M.S | s'.2 ∈ M.halt s'.1}
      (p.1, M.init p.1 p.2 ω) y M.bound ∈ {s' : Θ × M.S | s'.2 ∈ M.halt s'.1}
    rw [feed_param]
    exact M.halts p.1 p.2 ω y

section Transfer

variable (M : PMachine Θ X ι α) {ℓ : X → ℝ} {b : X → ENNReal}

lemma traj_toMachine (θ : Θ) (s : M.S) (z : ℕ → ℝ) :
    ∀ t, M.toMachine.traj ℓ (θ, s) z t = (θ, (M.freeze θ).traj ℓ s z t)
  | 0 => rfl
  | t + 1 => by
    have ih := traj_toMachine θ s z t
    by_cases h : (M.freeze θ).traj ℓ s z t ∈ (M.freeze θ).halt
    · rw [Machine.traj_succ_of_mem (by rw [ih]; exact h), ih, Machine.traj_succ_of_mem h]
    · rw [Machine.traj_succ_of_not_mem (by rw [ih]; exact h), ih, Machine.traj_succ_of_not_mem h]

lemma cost_toMachine (θ : Θ) (s : M.S) (z : ℕ → ℝ) :
    M.toMachine.cost ℓ b (θ, s) z = (M.freeze θ).cost ℓ b s z := by
  unfold Machine.cost
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [traj_toMachine]
  by_cases h : (M.freeze θ).traj ℓ s z t ∈ (M.freeze θ).halt
  · have h1 : (θ, (M.freeze θ).traj ℓ s z t) ∉ M.toMachine.haltᶜ := fun h' => h' h
    have h2 : (M.freeze θ).traj ℓ s z t ∉ (M.freeze θ).haltᶜ := fun h' => h' h
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  · rw [Set.indicator_of_mem (show (θ, (M.freeze θ).traj ℓ s z t) ∈ M.toMachine.haltᶜ from h),
      Set.indicator_of_mem (show (M.freeze θ).traj ℓ s z t ∈ (M.freeze θ).haltᶜ from h)]

end Transfer

/-! ### Combinators -/

/-- A machine that ignores the parameter. -/
@[reducible] noncomputable def const (M : Machine X ι α) : PMachine Θ X ι α where
  S := M.S
  Ω := M.Ω
  μ := M.μ
  init _ := M.init
  act _ := M.act
  step _ := M.step
  halt _ := M.halt
  out _ := M.out
  bound := M.bound
  measurable_init := M.measurable_init.comp measurable_snd
  measurable_act := M.measurable_act.comp measurable_snd
  measurable_step := M.measurable_step.comp measurable_snd
  measurableSet_halt := M.measurableSet_halt.preimage measurable_snd
  measurable_out := M.measurable_out.comp measurable_snd
  halts _ := M.halts

lemma freeze_const (M : Machine X ι α) (θ : Θ) : (const M : PMachine Θ X ι α).freeze θ = M := rfl

/-- A machine with the parameter in its input. -/
@[reducible] noncomputable def ofInput (M : Machine X (Θ × ι) α) : PMachine Θ X ι α where
  S := M.S
  Ω := M.Ω
  μ := M.μ
  init θ i := M.init (θ, i)
  act _ := M.act
  step _ := M.step
  halt _ := M.halt
  out _ := M.out
  bound := M.bound
  measurable_init := M.measurable_init.comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  measurable_act := M.measurable_act.comp measurable_snd
  measurable_step := M.measurable_step.comp measurable_snd
  measurableSet_halt := M.measurableSet_halt.preimage measurable_snd
  measurable_out := M.measurable_out.comp measurable_snd
  halts θ i := M.halts (θ, i)

lemma freeze_ofInput (M : Machine X (Θ × ι) α) (θ : Θ) :
    (ofInput M).freeze θ = M.comap (Prod.mk θ) measurable_prodMk_left := rfl

/-- The input read through a map that may read the parameter. -/
@[reducible] noncomputable def comap (M : PMachine Θ X ι α) (h : Θ → ι' → ι)
    (hh : Measurable fun p : Θ × ι' => h p.1 p.2) : PMachine Θ X ι' α where
  S := M.S
  Ω := M.Ω
  μ := M.μ
  init θ i := M.init θ (h θ i)
  act := M.act
  step := M.step
  halt := M.halt
  out := M.out
  bound := M.bound
  measurable_init := M.measurable_init.comp
    (measurable_fst.prodMk ((hh.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd))
  measurable_act := M.measurable_act
  measurable_step := M.measurable_step
  measurableSet_halt := M.measurableSet_halt
  measurable_out := M.measurable_out
  halts θ i := M.halts θ (h θ i)

lemma freeze_comap (M : PMachine Θ X ι α) {h : Θ → ι' → ι} (hh : Measurable fun p : Θ × ι' => h p.1 p.2)
    (θ : Θ) : (M.comap h hh).freeze θ = (M.freeze θ).comap (h θ) (hh.comp measurable_prodMk_left) := rfl

/-- A deterministic map, with no play, that may read the parameter. -/
@[reducible] noncomputable def pure [Inhabited X] (g : Θ → ι → α) (hg : Measurable fun p : Θ × ι => g p.1 p.2) :
    PMachine Θ X ι α where
  S := ι
  Ω := Unit
  μ := Measure.dirac ()
  init _ i _ := i
  act _ _ := default
  step _ s _ := s
  halt _ := Set.univ
  out := g
  bound := 0
  measurable_init := measurable_snd.fst
  measurable_act := measurable_const
  measurable_step := measurable_snd.fst
  measurableSet_halt := by simp only [Set.mem_univ, Set.ofPred_true, MeasurableSet.univ]
  measurable_out := hg
  halts _ _ _ _ := Set.mem_univ _

lemma freeze_pure [Inhabited X] {g : Θ → ι → α} (hg : Measurable fun p : Θ × ι => g p.1 p.2) (θ : Θ) :
    (pure (X := X) g hg).freeze θ = Machine.pure (g θ) (hg.comp measurable_prodMk_left) := rfl

section Bind

variable (M₁ : PMachine Θ X ι β) (M₂ : PMachine Θ X (ι × β) γ)

/-- The normalisation of the composite's state, at the parameter `q.1`. -/
noncomputable def pBindNorm (q : Θ × (M₁.S × ι × M₂.Ω)) : (M₁.S × ι × M₂.Ω) ⊕ M₂.S :=
  Machine.bindNorm (M₁.freeze q.1) (M₂.freeze q.1) q.2

lemma measurable_bindNorm : Measurable (pBindNorm M₁ M₂) := by
  have h1 : Measurable fun q : Θ × (M₁.S × ι × M₂.Ω) =>
      (Sum.inr (M₂.init q.1 (q.2.2.1, M₁.out q.1 q.2.1) q.2.2.2) : (M₁.S × ι × M₂.Ω) ⊕ M₂.S) :=
    measurable_inr.comp (M₂.measurable_init.comp (measurable_fst.prodMk
      ((measurable_snd.snd.fst.prodMk (M₁.measurable_out.comp (measurable_fst.prodMk measurable_snd.fst))).prodMk
        measurable_snd.snd.snd)))
  unfold pBindNorm Machine.bindNorm
  exact Measurable.ite (M₁.measurableSet_halt.preimage (measurable_fst.prodMk measurable_snd.fst)) h1
    (measurable_inl.comp measurable_snd)

/-- Sequential composition: `M₁` from the input `i`, then `M₂` from `(i, y)`, `y` the output of `M₁`. -/
noncomputable def bind : PMachine Θ X ι γ where
  S := (M₁.S × ι × M₂.Ω) ⊕ M₂.S
  Ω := M₁.Ω × M₂.Ω
  μ := M₁.μ.prod M₂.μ
  init θ := (Machine.bind (M₁.freeze θ) (M₂.freeze θ)).init
  act θ := (Machine.bind (M₁.freeze θ) (M₂.freeze θ)).act
  step θ := (Machine.bind (M₁.freeze θ) (M₂.freeze θ)).step
  halt θ := (Machine.bind (M₁.freeze θ) (M₂.freeze θ)).halt
  out θ := (Machine.bind (M₁.freeze θ) (M₂.freeze θ)).out
  bound := M₁.bound + M₂.bound
  measurable_init := (measurable_bindNorm M₁ M₂).comp (measurable_fst.prodMk
    ((M₁.measurable_init.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))).prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.snd)))
  measurable_act := measurable_param_sum
    (M₁.measurable_act.comp (measurable_fst.prodMk measurable_snd.fst)) M₂.measurable_act
  measurable_step := measurable_param_sum_prod
    ((measurable_bindNorm M₁ M₂).comp (measurable_fst.prodMk
      ((M₁.measurable_step.comp (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd))).prodMk
        measurable_snd.fst.snd)))
    (measurable_inr.comp M₂.measurable_step)
  measurableSet_halt := by
    apply measurableSet_param_sum
    · convert MeasurableSet.empty using 1
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, h⟩
      cases h
    · convert M₂.measurableSet_halt using 1
      ext q
      exact Sum.inr_injective.mem_set_image
  measurable_out := measurable_param_sum
    (M₂.measurable_out.comp (measurable_fst.prodMk (M₂.measurable_init.comp (measurable_fst.prodMk
      ((measurable_snd.snd.fst.prodMk (M₁.measurable_out.comp (measurable_fst.prodMk measurable_snd.fst))).prodMk
        measurable_snd.snd.snd)))))
    M₂.measurable_out
  halts θ := (Machine.bind (M₁.freeze θ) (M₂.freeze θ)).halts

lemma freeze_bind (θ : Θ) : (bind M₁ M₂).freeze θ = Machine.bind (M₁.freeze θ) (M₂.freeze θ) := rfl

end Bind

/-- Run `M₁`, then `M₂` from the output of `M₁`. -/
noncomputable def andThen (M₁ : PMachine Θ X ι β) (M₂ : PMachine Θ X β α) : PMachine Θ X ι α :=
  bind M₁ (M₂.comap (fun _ => Prod.snd) measurable_snd.snd)

lemma freeze_andThen (M₁ : PMachine Θ X ι β) (M₂ : PMachine Θ X β α) (θ : Θ) :
    (andThen M₁ M₂).freeze θ = Machine.andThen (M₁.freeze θ) (M₂.freeze θ) := rfl

/-- `m` runs of `R` in sequence. -/
noncomputable def iter [Inhabited X] (R : PMachine Θ X β β) : ℕ → PMachine Θ X β β
  | 0 => pure (fun _ => id) measurable_snd
  | m + 1 => andThen R (iter R m)

end PMachine

end BcoDim.Lib.Bandit
