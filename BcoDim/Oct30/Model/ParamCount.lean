/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Param
public import BcoDim.Oct30.Count.Pot

@[expose] public section

/-!
# Parametric forms of the conditional machine and of the iteration

`condM M₁ M₂ hA` runs `M₁` from an input of `A θ` and `M₂` from any other input, the set `A θ` measurable jointly in
`(θ, i)`; `iterM M n` is `iter M n`. Frozen at `θ` they are `Count.condM` and `Count.iterM` of the frozen parts
(`freeze_condM`, `freeze_iterM`), so a procedure written with these combinators transfers its
theorems at a fixed `θ` to `toMachine` (Param.lean).
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Oct30.PMachine

variable {Θ X ι α β : Type} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α]
  [MeasurableSpace β]

section Cond

variable (M₁ M₂ : PMachine Θ X ι α) {A : Θ → Set ι} (hA : MeasurableSet {p : Θ × ι | p.2 ∈ A p.1})

omit [MeasurableSpace X] [MeasurableSpace α] [MeasurableSpace β] in
/-- The slice of a jointly measurable set at a parameter. -/
lemma measurableSet_slice {A : Θ → Set ι} (hA : MeasurableSet {p : Θ × ι | p.2 ∈ A p.1}) (θ : Θ) :
    MeasurableSet (A θ) :=
  measurable_prodMk_left hA

/-- The initial state of the conditional machine, at the parameter `p.1`. -/
noncomputable def pCondInit (p : Θ × (ι × (M₁.Ω × M₂.Ω))) : M₁.S ⊕ M₂.S :=
  Count.condInit (A p.1) (M₁.freeze p.1) (M₂.freeze p.1) p.2.1 p.2.2

include hA in
lemma measurable_pCondInit : Measurable (pCondInit M₁ M₂ (A := A)) := by
  classical
  unfold pCondInit Count.condInit
  exact Measurable.ite (MeasurableSet.preimage hA (measurable_fst.prodMk measurable_snd.fst))
    (measurable_inl.comp (M₁.measurable_init.comp (measurable_fst.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.fst))))
    (measurable_inr.comp (M₂.measurable_init.comp (measurable_fst.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.snd))))

/-- Run `M₁` from an input of `A θ`, `M₂` from any other input. -/
noncomputable def condM : PMachine Θ X ι α where
  S := M₁.S ⊕ M₂.S
  Ω := M₁.Ω × M₂.Ω
  μ := M₁.μ.prod M₂.μ
  init θ := (Count.condM (M₁.freeze θ) (M₂.freeze θ) (measurableSet_slice hA θ)).init
  act θ := (Count.condM (M₁.freeze θ) (M₂.freeze θ) (measurableSet_slice hA θ)).act
  step θ := (Count.condM (M₁.freeze θ) (M₂.freeze θ) (measurableSet_slice hA θ)).step
  halt θ := (Count.condM (M₁.freeze θ) (M₂.freeze θ) (measurableSet_slice hA θ)).halt
  out θ := (Count.condM (M₁.freeze θ) (M₂.freeze θ) (measurableSet_slice hA θ)).out
  bound := max M₁.bound M₂.bound
  measurable_init := measurable_pCondInit M₁ M₂ hA
  measurable_act := measurable_param_sum M₁.measurable_act M₂.measurable_act
  measurable_step := measurable_param_sum_prod (measurable_inl.comp M₁.measurable_step)
    (measurable_inr.comp M₂.measurable_step)
  measurableSet_halt := by
    apply measurableSet_param_sum
    · convert M₁.measurableSet_halt using 1
      ext q
      exact Count.inl_mem_condHalt (M₁.freeze q.1) (M₂.freeze q.1)
    · convert M₂.measurableSet_halt using 1
      ext q
      exact Count.inr_mem_condHalt (M₁.freeze q.1) (M₂.freeze q.1)
  measurable_out := measurable_param_sum M₁.measurable_out M₂.measurable_out
  halts θ := (Count.condM (M₁.freeze θ) (M₂.freeze θ) (measurableSet_slice hA θ)).halts

lemma freeze_condM (θ : Θ) :
    (condM M₁ M₂ hA).freeze θ = Count.condM (M₁.freeze θ) (M₂.freeze θ) (measurableSet_slice hA θ) := rfl

end Cond

/-- `n` runs of `M` in sequence. -/
noncomputable def iterM [Inhabited X] (M : PMachine Θ X β β) (n : ℕ) : PMachine Θ X β β := iter M n

lemma freeze_iterM [Inhabited X] (M : PMachine Θ X β β) (θ : Θ) :
    ∀ n, (iterM M n).freeze θ = Count.iterM (M.freeze θ) n
  | 0 => rfl
  | n + 1 => by
    have ih := freeze_iterM M θ n
    unfold iterM at ih ⊢
    rw [iter, freeze_andThen, ih]
    rfl

end BcoDim.Oct30.PMachine
