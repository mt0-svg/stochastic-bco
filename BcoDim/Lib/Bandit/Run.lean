/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Machine
public import BcoDim.Lib.Bandit.Noise

@[expose] public section

/-!
# Runs of a machine: halting, measurability, and the one-step recursion

* `feed` and `traj` freeze in a halted state; from a state that is not halted, one step consumes the first
  observation and continues on the shifted sequence (`feed_succ_shift`, `traj_succ_shift`).
* `HaltsWithin s k`: from `s` every observation sequence halts within `k` steps; it holds at every initial state with
  `k = bound`, is monotone in `k`, and passes to every successor of a state that is not halted.
* `costN k`: the bill of the first `k` rounds; `cost = costN bound`.
* `val ℓ b F k s = 𝔼 [costN k + F (state after k rounds)]` from `s`. It satisfies the one-step recursion
  `val (k + 1) s = b (act s) + 𝔼_{a ~ N(0,1)} val k (step s (ℓ (act s) + a))` for `s` not halted, `val k s = F s` for
  `s` halted, and does not change past a halting bound. The expected bill and the integrals against the output law are
  `val` integrated over the seed.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

/-- Under a probability measure, a constant comes out of an integral of a sum. -/
lemma lintegral_const_add_prob {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    (c : ENNReal) (g : β → ENNReal) : ∫⁻ a, c + g a ∂ν = c + ∫⁻ a, g a ∂ν := by
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

section Feed

variable {S : Type} {step : S → ℝ → S} {halt : Set S} {s : S} {y : ℕ → ℝ}

lemma feed_succ_of_mem {t : ℕ} (h : feed step halt s y t ∈ halt) :
    feed step halt s y (t + 1) = feed step halt s y t := by
  simp only [feed, h, ↓reduceIte]

lemma feed_succ_of_not_mem {t : ℕ} (h : feed step halt s y t ∉ halt) :
    feed step halt s y (t + 1) = step (feed step halt s y t) (y t) := by
  simp only [feed, h, ↓reduceIte]

lemma feed_of_mem (hs : s ∈ halt) : ∀ t, feed step halt s y t = s
  | 0 => rfl
  | t + 1 => by rw [feed_succ_of_mem (by rw [feed_of_mem hs t]; exact hs), feed_of_mem hs t]

lemma feed_stays {t : ℕ} (h : feed step halt s y t ∈ halt) :
    ∀ u, t ≤ u → feed step halt s y u = feed step halt s y t := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => rfl
  | succ u _ ih => rw [feed_succ_of_mem (by rw [ih]; exact h), ih]

lemma feed_succ_shift (hs : s ∉ halt) :
    ∀ t, feed step halt s y (t + 1) = feed step halt (step s (y 0)) (tailSeq y) t
  | 0 => by rw [feed_succ_of_not_mem (by exact hs)]; rfl
  | t + 1 => by
    have ih := feed_succ_shift hs t
    by_cases h : feed step halt s y (t + 1) ∈ halt
    · rw [feed_succ_of_mem h, ih, feed_succ_of_mem (by rw [← ih]; exact h)]
    · rw [feed_succ_of_not_mem h, ih, feed_succ_of_not_mem (by rw [← ih]; exact h)]
      rfl

end Feed

namespace Machine

variable {X ι α : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α] (M : Machine X ι α)
variable {ℓ : X → ℝ} {b : X → ENNReal} {s : M.S} {z : ℕ → ℝ}

/-! ### Halting within a bound -/

/-- From `s`, every sequence of observations halts within `k` steps. -/
def HaltsWithin (s : M.S) (k : ℕ) : Prop := ∀ y : ℕ → ℝ, feed M.step M.halt s y k ∈ M.halt

lemma haltsWithin_init (i : ι) (ω : M.Ω) : M.HaltsWithin (M.init i ω) M.bound := M.halts i ω

variable {M}

lemma HaltsWithin.of_mem (hs : s ∈ M.halt) (k : ℕ) : M.HaltsWithin s k := fun y => by
  rw [feed_of_mem hs]; exact hs

lemma haltsWithin_zero : M.HaltsWithin s 0 ↔ s ∈ M.halt :=
  ⟨fun h => h 0, fun h => HaltsWithin.of_mem h 0⟩

lemma HaltsWithin.mono {k k' : ℕ} (h : M.HaltsWithin s k) (hk : k ≤ k') : M.HaltsWithin s k' := fun y => by
  rw [feed_stays (h y) k' hk]; exact h y

lemma HaltsWithin.step {k : ℕ} (h : M.HaltsWithin s (k + 1)) (hs : s ∉ M.halt) (a : ℝ) :
    M.HaltsWithin (M.step s a) k := fun y => by
  have := h (consSeq a y)
  rwa [feed_succ_shift hs] at this

/-! ### Trajectories -/

lemma traj_zero : M.traj ℓ s z 0 = s := rfl

lemma traj_succ_of_mem {t : ℕ} (h : M.traj ℓ s z t ∈ M.halt) : M.traj ℓ s z (t + 1) = M.traj ℓ s z t := by
  simp only [traj, h, ↓reduceIte]

lemma traj_succ_of_not_mem {t : ℕ} (h : M.traj ℓ s z t ∉ M.halt) :
    M.traj ℓ s z (t + 1) = M.step (M.traj ℓ s z t) (ℓ (M.act (M.traj ℓ s z t)) + z t) := by
  simp only [traj, h, ↓reduceIte]

lemma traj_eq_feed : ∀ t, M.traj ℓ s z t = feed M.step M.halt s (M.obs ℓ s z) t
  | 0 => rfl
  | t + 1 => by
    have ih := traj_eq_feed t
    by_cases h : M.traj ℓ s z t ∈ M.halt
    · rw [traj_succ_of_mem h, feed_succ_of_mem (by rw [← ih]; exact h), ih]
    · rw [traj_succ_of_not_mem h, feed_succ_of_not_mem (by rw [← ih]; exact h), ← ih]
      rfl

lemma traj_of_mem (hs : s ∈ M.halt) (t : ℕ) : M.traj ℓ s z t = s := by
  rw [traj_eq_feed, feed_of_mem hs]

lemma traj_stays {t : ℕ} (h : M.traj ℓ s z t ∈ M.halt) (u : ℕ) (hu : t ≤ u) :
    M.traj ℓ s z u = M.traj ℓ s z t := by
  rw [traj_eq_feed] at h ⊢
  rw [traj_eq_feed, feed_stays h u hu]

lemma HaltsWithin.traj_mem {k : ℕ} (h : M.HaltsWithin s k) : M.traj ℓ s z k ∈ M.halt := by
  rw [traj_eq_feed]; exact h _

lemma traj_succ_shift (hs : s ∉ M.halt) :
    ∀ t, M.traj ℓ s z (t + 1) = M.traj ℓ (M.step s (ℓ (M.act s) + z 0)) (tailSeq z) t
  | 0 => by rw [traj_succ_of_not_mem (by exact hs)]; rfl
  | t + 1 => by
    have ih := traj_succ_shift hs t
    by_cases h : M.traj ℓ s z (t + 1) ∈ M.halt
    · rw [traj_succ_of_mem h, ih, traj_succ_of_mem (by rw [← ih]; exact h)]
    · rw [traj_succ_of_not_mem h, ih, traj_succ_of_not_mem (by rw [← ih]; exact h)]
      rfl

lemma measurable_traj (hℓ : Measurable ℓ) :
    ∀ t, Measurable fun p : M.S × (ℕ → ℝ) => M.traj ℓ p.1 p.2 t
  | 0 => measurable_fst
  | t + 1 => by
    classical
    have ih := measurable_traj hℓ t
    have h2 : Measurable fun p : M.S × (ℕ → ℝ) =>
        M.step (M.traj ℓ p.1 p.2 t) (ℓ (M.act (M.traj ℓ p.1 p.2 t)) + p.2 t) :=
      M.measurable_step.comp (ih.prodMk ((hℓ.comp (M.measurable_act.comp ih)).add
        ((measurable_pi_apply t).comp measurable_snd)))
    have h3 : Measurable fun p : M.S × (ℕ → ℝ) => if M.traj ℓ p.1 p.2 t ∈ M.halt then M.traj ℓ p.1 p.2 t
        else M.step (M.traj ℓ p.1 p.2 t) (ℓ (M.act (M.traj ℓ p.1 p.2 t)) + p.2 t) :=
      Measurable.ite (M.measurableSet_halt.preimage ih) ih h2
    have heq : (fun p : M.S × (ℕ → ℝ) => M.traj ℓ p.1 p.2 (t + 1)) = fun p =>
        if M.traj ℓ p.1 p.2 t ∈ M.halt then M.traj ℓ p.1 p.2 t
        else M.step (M.traj ℓ p.1 p.2 t) (ℓ (M.act (M.traj ℓ p.1 p.2 t)) + p.2 t) := by
      funext p
      by_cases h : M.traj ℓ p.1 p.2 t ∈ M.halt
      · simp only [h, ↓reduceIte, traj_succ_of_mem h]
      · simp only [h, ↓reduceIte, traj_succ_of_not_mem h]
    rw [heq]; exact h3

/-! ### The bill of the first `k` rounds -/

variable (M) in
/-- The bill of the first `k` rounds. -/
noncomputable def costN (ℓ : X → ℝ) (b : X → ENNReal) (k : ℕ) (s : M.S) (z : ℕ → ℝ) : ENNReal :=
  ∑ t ∈ Finset.range k, M.haltᶜ.indicator (fun s' => b (M.act s')) (M.traj ℓ s z t)

lemma cost_eq_costN : M.cost ℓ b s z = M.costN ℓ b M.bound s z := rfl

lemma costN_of_mem (hs : s ∈ M.halt) (k : ℕ) : M.costN ℓ b k s z = 0 := by
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [traj_of_mem hs]
  exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hs) _

lemma costN_succ_shift (hs : s ∉ M.halt) (k : ℕ) :
    M.costN ℓ b (k + 1) s z = b (M.act s) + M.costN ℓ b k (M.step s (ℓ (M.act s) + z 0)) (tailSeq z) := by
  unfold costN
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · rw [traj_zero]; exact Set.indicator_of_mem (show s ∈ M.haltᶜ from hs) _
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [traj_succ_shift hs]

lemma costN_zero_bill (k : ℕ) : M.costN ℓ (fun _ => 0) k s z = 0 := by
  simp [costN]

lemma costN_stable {k k' : ℕ} (h : M.HaltsWithin s k) (hk : k ≤ k') :
    M.costN ℓ b k' s z = M.costN ℓ b k s z := by
  unfold costN
  rw [← Finset.sum_range_add_sum_Ico _ hk, Finset.sum_eq_zero (s := Finset.Ico k k') fun t ht => ?_, add_zero]
  rw [traj_stays h.traj_mem t (Finset.mem_Ico.1 ht).1]
  exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 h.traj_mem) _

lemma measurable_costN (hℓ : Measurable ℓ) (hb : Measurable b) (k : ℕ) :
    Measurable fun p : M.S × (ℕ → ℝ) => M.costN ℓ b k p.1 p.2 :=
  Finset.measurable_sum _ fun t _ =>
    ((hb.comp M.measurable_act).indicator M.measurableSet_halt.compl).comp (measurable_traj hℓ t)

/-! ### The value and its one-step recursion -/

variable {F : M.S → ENNReal}

/-! ### The semantics through `val` -/

lemma measurable_init_left (i : ι) : Measurable (M.init i) :=
  M.measurable_init.comp (measurable_const.prodMk measurable_id)

lemma measurable_out_final (hℓ : Measurable ℓ) (i : ι) :
    Measurable fun p : M.Ω × (ℕ → ℝ) => M.out (M.final ℓ (M.init i p.1) p.2) :=
  M.measurable_out.comp ((measurable_traj hℓ M.bound).comp ((measurable_init_left i).prodMap measurable_id))

end Machine

end BcoDim.Lib.Bandit
