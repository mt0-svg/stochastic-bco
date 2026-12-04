/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Bind

@[expose] public section

/-!
# A machine used as a learner: its plays over a horizon

A machine whose output is a point of `X` is a learner: it plays its action until it halts, then its output for ever
(`playPt`). `playN k s z` is the bill of its first `k` plays from `s`, `lval k s` its expectation, `elval k i` that
expectation from the input `i`.

* the one-step recursion; a halted state plays its output `k` times; more
  plays cost more.
* the first `k` plays of `bind M₁ M₂` cost at most the whole expected bill of `M₁` plus, over the law
  of `M₁`'s output `y`, the expected bill of the first `k` plays of `M₂` from `(i, y)`: the plays of `M₂` inside the
  composite are among its first `k`.
* `pure g` halts at once with output `g i`; `comap M h` reads its input through `h`.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

namespace Machine

variable {X ι : Type} [MeasurableSpace X] [MeasurableSpace ι]

section Play

variable (M : Machine X ι X) {ℓ : X → ℝ} {b : X → ENNReal} {s : M.S} {z : ℕ → ℝ}

/-- The point played from the state `s`: the action until the machine halts, then its output. -/
noncomputable def playPt (s : M.S) : X := by
  classical
  exact if s ∈ M.halt then M.out s else M.act s

lemma playPt_of_mem (hs : s ∈ M.halt) : M.playPt s = M.out s := by
  simp only [playPt, hs, ↓reduceIte]

lemma playPt_of_not_mem (hs : s ∉ M.halt) : M.playPt s = M.act s := by
  simp only [playPt, hs, ↓reduceIte]

lemma measurable_playPt : Measurable M.playPt := by
  unfold playPt
  exact Measurable.ite M.measurableSet_halt M.measurable_out M.measurable_act

/-- The bill of the first `k` plays from `s`. -/
noncomputable def playN (ℓ : X → ℝ) (b : X → ENNReal) (k : ℕ) (s : M.S) (z : ℕ → ℝ) : ENNReal :=
  ∑ t ∈ Finset.range k, b (M.playPt (M.traj ℓ s z t))

lemma measurable_playN (hℓ : Measurable ℓ) (hb : Measurable b) (k : ℕ) :
    Measurable fun p : M.S × (ℕ → ℝ) => M.playN ℓ b k p.1 p.2 :=
  Finset.measurable_sum _ fun t _ => (hb.comp M.measurable_playPt).comp (measurable_traj hℓ t)

lemma playN_zero : M.playN ℓ b 0 s z = 0 := by
  simp [playN]

lemma playN_of_mem (hs : s ∈ M.halt) (k : ℕ) : M.playN ℓ b k s z = k * b (M.out s) := by
  simp only [playN, traj_of_mem hs, playPt_of_mem M hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma playN_succ_shift (hs : s ∉ M.halt) (k : ℕ) :
    M.playN ℓ b (k + 1) s z = b (M.act s) + M.playN ℓ b k (M.step s (ℓ (M.act s) + z 0)) (tailSeq z) := by
  unfold playN
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · rw [traj_zero, playPt_of_not_mem M hs]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [traj_succ_shift hs]

lemma playN_mono {k k' : ℕ} (hk : k ≤ k') : M.playN ℓ b k s z ≤ M.playN ℓ b k' s z :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hk)

lemma playN_le {c : ENNReal} (hb : ∀ x, b x ≤ c) (k : ℕ) : M.playN ℓ b k s z ≤ k * c := by
  calc M.playN ℓ b k s z ≤ ∑ _t ∈ Finset.range k, c := Finset.sum_le_sum fun t _ => hb _
    _ = k * c := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Play

/-! ### The plays of a composite -/

section Bind

variable {β : Type} [MeasurableSpace β] (M₁ : Machine X ι β) (M₂ : Machine X (ι × β) X)
  {ℓ : X → ℝ} {b : X → ENNReal}

lemma bind_playPt_inr (s₂ : M₂.S) : (bind M₁ M₂).playPt (Sum.inr s₂) = M₂.playPt s₂ := by
  by_cases h : s₂ ∈ M₂.halt
  · rw [playPt_of_mem _ ((mem_inr_image_iff M₁ M₂).2 h), playPt_of_mem _ h]
    rfl
  · rw [playPt_of_not_mem _ (fun h' => h ((mem_inr_image_iff M₁ M₂).1 h')), playPt_of_not_mem _ h]
    rfl

end Bind

/-! ### Two elementary machines -/

section Pure

variable {α : Type} [MeasurableSpace α] [Inhabited X]

/-- The machine that halts at once with output `g i`. -/
noncomputable def pure (g : ι → α) (hg : Measurable g) : Machine X ι α where
  S := ι
  Ω := Unit
  μ := Measure.dirac ()
  init i _ := i
  act _ := default
  step s _ := s
  halt := Set.univ
  out := g
  bound := 0
  measurable_init := measurable_fst
  measurable_act := measurable_const
  measurable_step := measurable_fst
  measurableSet_halt := MeasurableSet.univ
  measurable_out := hg
  halts := fun _ _ _ => Set.mem_univ _

variable {g : ι → α} (hg : Measurable g) {ℓ : X → ℝ} {b : X → ENNReal}

end Pure

section Comap

variable {ι' α : Type} [MeasurableSpace ι'] [MeasurableSpace α]

/-- The machine `M` reading its input through `h`. -/
@[reducible] def comap (M : Machine X ι α) (h : ι' → ι) (hh : Measurable h) : Machine X ι' α where
  S := M.S
  Ω := M.Ω
  μ := M.μ
  init i ω := M.init (h i) ω
  act := M.act
  step := M.step
  halt := M.halt
  out := M.out
  bound := M.bound
  measurable_init := M.measurable_init.comp ((hh.comp measurable_fst).prodMk measurable_snd)
  measurable_act := M.measurable_act
  measurable_step := M.measurable_step
  measurableSet_halt := M.measurableSet_halt
  measurable_out := M.measurable_out
  halts := fun i ω y => M.halts (h i) ω y

variable (M : Machine X ι α) {h : ι' → ι} (hh : Measurable h) {ℓ : X → ℝ} {b : X → ENNReal}

lemma traj_comap (s : M.S) (z : ℕ → ℝ) : ∀ t, (M.comap h hh).traj ℓ s z t = M.traj ℓ s z t
  | 0 => rfl
  | t + 1 => by
    have ih := traj_comap s z t
    by_cases hm : M.traj ℓ s z t ∈ M.halt
    · have hm' : (M.comap h hh).traj ℓ s z t ∈ (M.comap h hh).halt := by rw [ih]; exact hm
      rw [traj_succ_of_mem hm', ih, traj_succ_of_mem hm]
    · have hm' : (M.comap h hh).traj ℓ s z t ∉ (M.comap h hh).halt := by rw [ih]; exact hm
      rw [traj_succ_of_not_mem hm', ih, traj_succ_of_not_mem hm]

end Comap

end Machine

end BcoDim.Lib.Bandit
