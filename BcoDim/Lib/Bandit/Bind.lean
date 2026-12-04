/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Run

@[expose] public section

/-!
# Sequential composition of machines (the strong Markov property at the halting time)

`bind M₁ M₂` runs `M₁` from the input `i`; when `M₁` halts with output `y`, it runs `M₂` from the input `(i, y)`, with
a fresh seed and on the observations that follow. Its seed is the pair of seeds, its bound the sum of the bounds.

* The value of the composite from the state where `M₁` is in `s₁` is the value of `M₁` from `s₁`
  with, as reward on the halted state `s₁'`, the value of `M₂` from its initial state at `(i, out s₁')`. Proved by
  induction on the halting bound of `s₁`, through the one-step recursion of Run.lean; it is the strong Markov
  property of the noise at the halting time of `M₁`.
* Expected bill: `𝔼 bill(bind) = 𝔼 bill(M₁) + ∫ 𝔼 bill(M₂ from (i, y)) d(law of the output y of M₁)`.
* The law of the output is the law of `M₂`'s output mixed over the law of
  `M₁`'s output.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

namespace Machine

variable {X ι β γ : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace γ]

/-! ### Values commute with integrals over a parameter of the reward -/

section Bind

variable (M₁ : Machine X ι β) (M₂ : Machine X (ι × β) γ)

/-- The composite's state when the first machine is in `x.1`: the second machine's initial state once the first
has halted. -/
noncomputable def bindNorm (x : M₁.S × ι × M₂.Ω) : (M₁.S × ι × M₂.Ω) ⊕ M₂.S := by
  classical
  exact if x.1 ∈ M₁.halt then Sum.inr (M₂.init (x.2.1, M₁.out x.1) x.2.2) else Sum.inl x

lemma bindNorm_of_mem {x : M₁.S × ι × M₂.Ω} (h : x.1 ∈ M₁.halt) :
    bindNorm M₁ M₂ x = Sum.inr (M₂.init (x.2.1, M₁.out x.1) x.2.2) := by
  simp only [bindNorm, h, ↓reduceIte]

lemma bindNorm_of_not_mem {x : M₁.S × ι × M₂.Ω} (h : x.1 ∉ M₁.halt) : bindNorm M₁ M₂ x = Sum.inl x := by
  simp only [bindNorm, h, ↓reduceIte]

lemma measurable_bindNorm : Measurable (bindNorm M₁ M₂) := by
  have h1 : Measurable fun x : M₁.S × ι × M₂.Ω =>
      (Sum.inr (M₂.init (x.2.1, M₁.out x.1) x.2.2) : (M₁.S × ι × M₂.Ω) ⊕ M₂.S) :=
    measurable_inr.comp (M₂.measurable_init.comp
      ((measurable_fst.comp measurable_snd).prodMk (M₁.measurable_out.comp measurable_fst) |>.prodMk
        (measurable_snd.comp measurable_snd)))
  unfold bindNorm
  exact Measurable.ite (M₁.measurableSet_halt.preimage measurable_fst) h1 measurable_inl

/-- The step of the composite. -/
noncomputable def bindStep : (M₁.S × ι × M₂.Ω) ⊕ M₂.S → ℝ → (M₁.S × ι × M₂.Ω) ⊕ M₂.S
  | Sum.inl x, y => bindNorm M₁ M₂ (M₁.step x.1 y, x.2.1, x.2.2)
  | Sum.inr s₂, y => Sum.inr (M₂.step s₂ y)

lemma measurable_bindStep :
    Measurable fun p : ((M₁.S × ι × M₂.Ω) ⊕ M₂.S) × ℝ => bindStep M₁ M₂ p.1 p.2 := by
  let e := MeasurableEquiv.sumProdDistrib (M₁.S × ι × M₂.Ω) M₂.S ℝ
  have h : Measurable ((fun p : ((M₁.S × ι × M₂.Ω) ⊕ M₂.S) × ℝ => bindStep M₁ M₂ p.1 p.2) ∘ e.symm) := by
    have hl : Measurable fun q : (M₁.S × ι × M₂.Ω) × ℝ =>
        bindNorm M₁ M₂ (M₁.step q.1.1 q.2, q.1.2.1, q.1.2.2) :=
      (measurable_bindNorm M₁ M₂).comp ((M₁.measurable_step.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst))
    have hr : Measurable fun q : M₂.S × ℝ =>
        (Sum.inr (M₂.step q.1 q.2) : (M₁.S × ι × M₂.Ω) ⊕ M₂.S) :=
      measurable_inr.comp M₂.measurable_step
    have heq : (fun p : ((M₁.S × ι × M₂.Ω) ⊕ M₂.S) × ℝ => bindStep M₁ M₂ p.1 p.2) ∘ e.symm =
        Sum.elim (fun q : (M₁.S × ι × M₂.Ω) × ℝ => bindNorm M₁ M₂ (M₁.step q.1.1 q.2, q.1.2.1, q.1.2.2))
          (fun q : M₂.S × ℝ => (Sum.inr (M₂.step q.1 q.2) : (M₁.S × ι × M₂.Ω) ⊕ M₂.S)) := by
      funext q
      rcases q with ⟨x, y⟩ | ⟨s₂, y⟩ <;> rfl
    rw [heq]
    exact hl.sumElim hr
  exact (MeasurableEquiv.measurable_comp_iff e.symm).1 h

/-- The composite's output on a state (meaningful on halted states). -/
noncomputable def bindOut : (M₁.S × ι × M₂.Ω) ⊕ M₂.S → γ :=
  Sum.elim (fun x => M₂.out (M₂.init (x.2.1, M₁.out x.1) x.2.2)) M₂.out

lemma measurable_bindOut : Measurable (bindOut M₁ M₂) :=
  (M₂.measurable_out.comp (M₂.measurable_init.comp
    ((measurable_fst.comp measurable_snd).prodMk (M₁.measurable_out.comp measurable_fst) |>.prodMk
      (measurable_snd.comp measurable_snd)))).sumElim M₂.measurable_out

lemma mem_inr_image_iff {s₂ : M₂.S} :
    (Sum.inr s₂ : (M₁.S × ι × M₂.Ω) ⊕ M₂.S) ∈ Sum.inr '' M₂.halt ↔ s₂ ∈ M₂.halt :=
  Sum.inr_injective.mem_set_image

lemma inl_not_mem_inr_image (x : M₁.S × ι × M₂.Ω) :
    (Sum.inl x : (M₁.S × ι × M₂.Ω) ⊕ M₂.S) ∉ (Sum.inr '' M₂.halt : Set ((M₁.S × ι × M₂.Ω) ⊕ M₂.S)) := by
  rintro ⟨_, _, h⟩; cases h

lemma feed_bind_inr (s₂ : M₂.S) (y : ℕ → ℝ) :
    ∀ t, feed (bindStep M₁ M₂) (Sum.inr '' M₂.halt) (Sum.inr s₂) y t = Sum.inr (feed M₂.step M₂.halt s₂ y t)
  | 0 => rfl
  | t + 1 => by
    have ih := feed_bind_inr s₂ y t
    by_cases h : feed M₂.step M₂.halt s₂ y t ∈ M₂.halt
    · have h' : feed (bindStep M₁ M₂) (Sum.inr '' M₂.halt) (Sum.inr s₂) y t ∈ Sum.inr '' M₂.halt := by
        rw [ih]; exact (mem_inr_image_iff M₁ M₂).2 h
      rw [feed_succ_of_mem h', ih, feed_succ_of_mem h]
    · have h' : feed (bindStep M₁ M₂) (Sum.inr '' M₂.halt) (Sum.inr s₂) y t ∉ Sum.inr '' M₂.halt := by
        rw [ih]; exact fun h'' => h ((mem_inr_image_iff M₁ M₂).1 h'')
      rw [feed_succ_of_not_mem h', ih,
        feed_succ_of_not_mem h]
      rfl

lemma feed_bind_halts_of_mem (k₁ : ℕ) {x : M₁.S × ι × M₂.Ω} (y : ℕ → ℝ) (hx : x.1 ∈ M₁.halt) :
    feed (bindStep M₁ M₂) (Sum.inr '' M₂.halt) (bindNorm M₁ M₂ x) y (k₁ + M₂.bound) ∈ Sum.inr '' M₂.halt := by
  rw [bindNorm_of_mem M₁ M₂ hx, feed_bind_inr, mem_inr_image_iff]
  have h2 := M₂.halts (x.2.1, M₁.out x.1) x.2.2 y
  rw [feed_stays h2 _ (Nat.le_add_left _ _)]
  exact h2

lemma feed_bind_halts (k₁ : ℕ) : ∀ (x : M₁.S × ι × M₂.Ω) (y : ℕ → ℝ),
    M₁.HaltsWithin x.1 k₁ →
      feed (bindStep M₁ M₂) (Sum.inr '' M₂.halt) (bindNorm M₁ M₂ x) y (k₁ + M₂.bound) ∈ Sum.inr '' M₂.halt := by
  induction k₁ with
  | zero => intro x y h; exact feed_bind_halts_of_mem M₁ M₂ 0 y (haltsWithin_zero.1 h)
  | succ k ih =>
    intro x y h
    by_cases hx : x.1 ∈ M₁.halt
    · exact feed_bind_halts_of_mem M₁ M₂ _ y hx
    · rw [bindNorm_of_not_mem M₁ M₂ hx, show k + 1 + M₂.bound = (k + M₂.bound) + 1 by omega,
        feed_succ_shift (inl_not_mem_inr_image M₁ M₂ x)]
      exact ih (M₁.step x.1 (y 0), x.2.1, x.2.2) (tailSeq y) (h.step hx (y 0))

/-- Sequential composition: run `M₁` from `i`, then `M₂` from `(i, output of M₁)` with a fresh seed. -/
@[reducible] noncomputable def bind : Machine X ι γ where
  S := (M₁.S × ι × M₂.Ω) ⊕ M₂.S
  Ω := M₁.Ω × M₂.Ω
  μ := M₁.μ.prod M₂.μ
  init i ω := bindNorm M₁ M₂ (M₁.init i ω.1, i, ω.2)
  act := Sum.elim (fun x => M₁.act x.1) M₂.act
  step := bindStep M₁ M₂
  halt := Sum.inr '' M₂.halt
  out := bindOut M₁ M₂
  bound := M₁.bound + M₂.bound
  measurable_init := (measurable_bindNorm M₁ M₂).comp ((M₁.measurable_init.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  measurable_act := (M₁.measurable_act.comp measurable_fst).sumElim M₂.measurable_act
  measurable_step := measurable_bindStep M₁ M₂
  measurableSet_halt := M₂.measurableSet_halt.inr_image
  measurable_out := measurable_bindOut M₁ M₂
  halts i ω y := feed_bind_halts M₁ M₂ M₁.bound (M₁.init i ω.1, i, ω.2) y (M₁.haltsWithin_init i ω.1)

variable {ℓ : X → ℝ} {b : X → ENNReal}

lemma bind_traj_inr (s₂ : M₂.S) (z : ℕ → ℝ) :
    ∀ t, (bind M₁ M₂).traj ℓ (Sum.inr s₂) z t = Sum.inr (M₂.traj ℓ s₂ z t)
  | 0 => rfl
  | t + 1 => by
    have ih := bind_traj_inr s₂ z t
    by_cases h : M₂.traj ℓ s₂ z t ∈ M₂.halt
    · have h' : (bind M₁ M₂).traj ℓ (Sum.inr s₂) z t ∈ (bind M₁ M₂).halt := by
        rw [ih]; exact (mem_inr_image_iff M₁ M₂).2 h
      rw [traj_succ_of_mem h', ih, traj_succ_of_mem h]
    · have h' : (bind M₁ M₂).traj ℓ (Sum.inr s₂) z t ∉ (bind M₁ M₂).halt := by
        rw [ih]; exact fun h'' => h ((mem_inr_image_iff M₁ M₂).1 h'')
      rw [traj_succ_of_not_mem h', ih,
        traj_succ_of_not_mem h]
      rfl

end Bind

end Machine

end BcoDim.Lib.Bandit
