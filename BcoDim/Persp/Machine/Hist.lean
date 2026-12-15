/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Run

/-!
# A machine that keeps its history

`histM μ n pt hs g`: from the input `i` and a seed `ω` of law `μ`, the state in round `t` is `(t, ((i, ω), H))` with
`H u` the observation of round `u < t` (and `0` from round `t` on); the machine plays `pt t ((i, ω), H)`, halts on
the set `hs` (which holds every state of round `n`), and outputs `g` of its halted state. Every schedule whose plays
and stop are measurable functions of the input, the seed and the history is such a machine.

Against an oracle `ℓ` and the noise `z`, take a sequence `H` that is its own history,
`H u = ℓ (pt u ((i, ω), trunc u H)) + z u`, and a round `τ ≤ n` that is the first one with
`(τ, ((i, ω), trunc τ H)) ∈ hs`. Then the state of round `t ≤ τ` is `(t, ((i, ω), trunc t H))`
(`histM_traj`), the halted state is that of round `τ` (`histM_final`) and the bill of the run is
`Σ_{t < τ} b (pt t ((i, ω), trunc t H))` (`histM_cost`).
-/

@[expose] public section

open MeasureTheory

open BcoDim.Lib.Bandit

namespace BcoDim.Persp.MachineAux

/-- The history `H` truncated to the rounds before `t`. -/
def trunc (t : ℕ) (H : ℕ → ℝ) : ℕ → ℝ := fun u => if u < t then H u else 0

theorem trunc_zero (H : ℕ → ℝ) : trunc 0 H = 0 := by
  funext u
  simp [trunc]

theorem trunc_succ (t : ℕ) (H : ℕ → ℝ) : trunc (t + 1) H = Function.update (trunc t H) t (H t) := by
  funext u
  unfold trunc
  rcases lt_trichotomy u t with hu | rfl | hu
  · simp only [Function.update_of_ne hu.ne, hu, show u < t + 1 by omega, ↓reduceIte]
  · simp only [Function.update_self, show u < u + 1 by omega, ↓reduceIte]
  · simp only [Function.update_of_ne (show u ≠ t by omega), show ¬ u < t by omega,
      show ¬ u < t + 1 by omega, ↓reduceIte]

theorem trunc_apply_of_lt {t u : ℕ} (h : u < t) (H : ℕ → ℝ) : trunc t H u = H u := by
  simp [trunc, h]

/-- The states of a machine that keeps its history: the round, the input and seed, the observations so far. -/
abbrev HState (ι Ω : Type) : Type := ℕ × ((ι × Ω) × (ℕ → ℝ))

variable {X ι α Ω : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α] [MeasurableSpace Ω]

/-- The step of a machine that keeps its history: the round advances and the observation is written. -/
def histStep (s : HState ι Ω) (a : ℝ) : HState ι Ω := (s.1 + 1, (s.2.1, Function.update s.2.2 s.1 a))

theorem measurable_histStep : Measurable fun p : HState ι Ω × ℝ => histStep p.1 p.2 := by
  have hF : Measurable fun q : ℕ × (((ι × Ω) × (ℕ → ℝ)) × ℝ) =>
      ((q.1 + 1, (q.2.1.1, Function.update q.2.1.2 q.1 q.2.2)) : HState ι Ω) :=
    measurable_from_prod_countable_right fun t => by
      dsimp only
      have hu : Measurable fun y : ((ι × Ω) × (ℕ → ℝ)) × ℝ => Function.update y.1.2 t y.2 :=
        measurable_update'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      exact measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk hu)
  have hG : Measurable fun p : HState ι Ω × ℝ => (p.1.1, (p.1.2, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact hF.comp hG

omit [MeasurableSpace ι] [MeasurableSpace Ω] in
/-- Every sequence of observations reaches the halting set by round `n` when it holds every state of round `n`. -/
theorem feed_histStep_halts {hs : Set (HState ι Ω)} {n : ℕ} (hn : ∀ s : HState ι Ω, s.1 = n → s ∈ hs)
    (s₀ : (ι × Ω) × (ℕ → ℝ)) (y : ℕ → ℝ) : feed histStep hs (0, s₀) y n ∈ hs := by
  have key : ∀ t ≤ n, feed histStep hs (0, s₀) y t ∈ hs ∨ (feed histStep hs (0, s₀) y t).1 = t := by
    intro t ht
    induction t with
    | zero => exact Or.inr rfl
    | succ t ih =>
      rcases ih (by omega) with h | h
      · left
        rw [feed_succ_of_mem h]
        exact h
      · by_cases hm : feed histStep hs (0, s₀) y t ∈ hs
        · left
          rw [feed_succ_of_mem hm]
          exact hm
        · right
          rw [feed_succ_of_not_mem hm]
          show (feed histStep hs (0, s₀) y t).1 + 1 = t + 1
          rw [h]
  rcases key n le_rfl with h | h
  · exact h
  · exact hn _ h

/-- The machine that keeps its history, plays `pt t ((i, ω), H)` in round `t`, halts on `hs` and outputs `g`. -/
@[reducible] noncomputable def histM (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    {pt : ℕ → (ι × Ω) × (ℕ → ℝ) → X} (hpt : ∀ t, Measurable (pt t)) {hs : Set (HState ι Ω)}
    (hhs : MeasurableSet hs) (hn : ∀ s : HState ι Ω, s.1 = n → s ∈ hs) {g : HState ι Ω → α}
    (hg : Measurable g) : Machine X ι α where
  S := HState ι Ω
  Ω := Ω
  μ := μ
  init i ω := (0, ((i, ω), 0))
  act s := pt s.1 s.2
  step := histStep
  halt := hs
  out := g
  bound := n
  measurable_init := measurable_const.prodMk ((measurable_fst.prodMk measurable_snd).prodMk measurable_const)
  measurable_act := measurable_from_prod_countable_right fun t => hpt t
  measurable_step := measurable_histStep
  measurableSet_halt := hhs
  measurable_out := hg
  halts := fun _ _ y => feed_histStep_halts hn _ y

section Run

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) {pt : ℕ → (ι × Ω) × (ℕ → ℝ) → X}
  (hpt : ∀ t, Measurable (pt t)) {hs : Set (HState ι Ω)} (hhs : MeasurableSet hs)
  (hn : ∀ s : HState ι Ω, s.1 = n → s ∈ hs) {g : HState ι Ω → α} (hg : Measurable g)
  {ℓ : X → ℝ} {b : X → ENNReal} {i : ι} {ω : Ω} {z : ℕ → ℝ} {H : ℕ → ℝ}

/-- The state of round `t`, before the first round of the halting set: the history truncated at `t`. -/
theorem histM_traj (hH : ∀ u, H u = ℓ (pt u ((i, ω), trunc u H)) + z u) :
    ∀ t, (∀ u < t, ((u, ((i, ω), trunc u H)) : HState ι Ω) ∉ hs) →
      (histM μ n hpt hhs hn hg).traj ℓ ((histM μ n hpt hhs hn hg).init i ω) z t = (t, ((i, ω), trunc t H))
  | 0, _ => by
    rw [Machine.traj_zero, trunc_zero]
  | t + 1, ht => by
    have ih := histM_traj hH t fun u hu => ht u (by omega)
    have hnm : (histM μ n hpt hhs hn hg).traj ℓ ((histM μ n hpt hhs hn hg).init i ω) z t ∉
        (histM μ n hpt hhs hn hg).halt := by
      rw [ih]
      exact ht t (by omega)
    rw [Machine.traj_succ_of_not_mem hnm, ih]
    show histStep _ _ = _
    unfold histStep
    dsimp only
    rw [trunc_succ, hH t]

/-- The halted state: that of the first round `τ` of the halting set. -/
theorem histM_final (hH : ∀ u, H u = ℓ (pt u ((i, ω), trunc u H)) + z u) {τ : ℕ} (hτn : τ ≤ n)
    (hτ : ((τ, ((i, ω), trunc τ H)) : HState ι Ω) ∈ hs)
    (hlt : ∀ u < τ, ((u, ((i, ω), trunc u H)) : HState ι Ω) ∉ hs) :
    (histM μ n hpt hhs hn hg).final ℓ ((histM μ n hpt hhs hn hg).init i ω) z = (τ, ((i, ω), trunc τ H)) := by
  have hτ' := histM_traj μ n hpt hhs hn hg hH τ hlt
  unfold Machine.final
  rw [Machine.traj_stays (by rw [hτ']; exact hτ) _ hτn, hτ']

/-- The bill of the run: the plays of the rounds before `τ`. -/
theorem histM_cost (hH : ∀ u, H u = ℓ (pt u ((i, ω), trunc u H)) + z u) {τ : ℕ} (hτn : τ ≤ n)
    (hτ : ((τ, ((i, ω), trunc τ H)) : HState ι Ω) ∈ hs)
    (hlt : ∀ u < τ, ((u, ((i, ω), trunc u H)) : HState ι Ω) ∉ hs) :
    (histM μ n hpt hhs hn hg).cost ℓ b ((histM μ n hpt hhs hn hg).init i ω) z =
      ∑ t ∈ Finset.range τ, b (pt t ((i, ω), trunc t H)) := by
  have hτ' := histM_traj μ n hpt hhs hn hg hH τ hlt
  unfold Machine.cost
  show ∑ t ∈ Finset.range n, _ = _
  rw [← Finset.sum_range_add_sum_Ico _ hτn]
  rw [Finset.sum_eq_zero (s := Finset.Ico τ n) fun t ht => ?_, add_zero]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have htr := histM_traj μ n hpt hhs hn hg hH t fun u hu =>
      hlt u (lt_trans hu (Finset.mem_range.1 ht))
    have hnm : (histM μ n hpt hhs hn hg).traj ℓ ((histM μ n hpt hhs hn hg).init i ω) z t ∈
        (histM μ n hpt hhs hn hg).haltᶜ := by
      rw [htr]
      exact hlt t (Finset.mem_range.1 ht)
    rw [Set.indicator_of_mem hnm, htr]
  · have hst := Machine.traj_stays (M := histM μ n hpt hhs hn hg) (ℓ := ℓ) (z := z)
      (s := (histM μ n hpt hhs hn hg).init i ω) (by rw [hτ']; exact hτ) t (Finset.mem_Ico.1 ht).1
    rw [hst, hτ']
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hτ) _

end Run

end BcoDim.Persp.MachineAux
