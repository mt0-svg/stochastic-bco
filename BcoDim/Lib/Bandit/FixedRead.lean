/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Screen

@[expose] public section

/-!
# Machines with a fixed schedule of reads, and a potential along `iter`

`fixedRead ν n pt g`: from the input `i` and a seed `ω` of law `ν`, the machine plays `pt t (i, ω)` in round
`t < n` whatever it observes, then outputs `g (i, ω) H`, with `H u` the observation of round `u < n` (and `0` from
round `n` on). Against an oracle `ℓ` its history is `H u = ℓ (pt u (i, ω)) + z u` (`fixedRead_traj`), so:

* its expected bill is `∫ Σ_{t < n} b (pt t (i, ω)) dν(ω)`;
* the law of its output integrates `F` to
  `∫∫ F (g (i, ω) (fixedHist ℓ pt n (i, ω) z)) d noise(z) dν(ω)`.

A potential `Φ` that one run of `R` raises by at most `c` in expectation, together with the bill of
the run weighted by `a`, is raised by at most `m c` over `m` runs in sequence. This is the bookkeeping of a stochastic
descent whose bill and progress are both read on one quantity (the near stage, Near/Stage.lean).
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

/-! ### The history of a fixed schedule -/

/-- The observations of a fixed schedule `pt` of `n` reads against `ℓ` on the noise `z`. -/
noncomputable def fixedHist {X κ : Type} (ℓ : X → ℝ) (pt : ℕ → κ → X) (n : ℕ) (p : κ) (z : ℕ → ℝ) : ℕ → ℝ :=
  fun u => if u < n then ℓ (pt u p) + z u else 0

lemma measurable_fixedHist {X κ : Type} [MeasurableSpace X] [MeasurableSpace κ] {ℓ : X → ℝ} (hℓ : Measurable ℓ)
    {pt : ℕ → κ → X} (hpt : ∀ t, Measurable (pt t)) (n : ℕ) :
    Measurable fun q : κ × (ℕ → ℝ) => fixedHist ℓ pt n q.1 q.2 := by
  unfold fixedHist
  refine measurable_pi_iff.2 fun u => ?_
  by_cases hu : u < n
  · simp only [hu, ↓reduceIte]
    exact (hℓ.comp ((hpt u).comp measurable_fst)).add ((measurable_pi_apply u).comp measurable_snd)
  · simp only [hu, ↓reduceIte]
    exact measurable_const

variable {X ι α : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α]

/-- The machine that reads the fixed schedule `pt` for `n` rounds and outputs `g` of its input, seed and history. -/
@[reducible] noncomputable def fixedRead {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (n : ℕ) {pt : ℕ → ι × Ω → X} (hpt : ∀ t, Measurable (pt t)) {g : ι × Ω → (ℕ → ℝ) → α}
    (hg : Measurable fun p : (ι × Ω) × (ℕ → ℝ) => g p.1 p.2) : Machine X ι α where
  S := ℕ × ((ι × Ω) × (ℕ → ℝ))
  Ω := Ω
  μ := ν
  init i ω := (0, ((i, ω), 0))
  act s := pt s.1 s.2.1
  step s a := (s.1 + 1, (s.2.1, Function.update s.2.2 s.1 a))
  halt := {s | n ≤ s.1}
  out s := g s.2.1 s.2.2
  bound := n
  measurable_init := measurable_const.prodMk ((measurable_fst.prodMk measurable_snd).prodMk measurable_const)
  measurable_act := measurable_from_prod_countable_right fun t => (hpt t).comp measurable_fst
  measurable_step := by
    have hF : Measurable fun q : ℕ × (((ι × Ω) × (ℕ → ℝ)) × ℝ) =>
        ((q.1 + 1, (q.2.1.1, Function.update q.2.1.2 q.1 q.2.2)) : ℕ × ((ι × Ω) × (ℕ → ℝ))) :=
      measurable_from_prod_countable_right fun t => by
        dsimp only
        have hu : Measurable fun y : ((ι × Ω) × (ℕ → ℝ)) × ℝ => Function.update y.1.2 t y.2 :=
          measurable_update'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        exact measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk hu)
    have hG : Measurable fun p : (ℕ × ((ι × Ω) × (ℕ → ℝ))) × ℝ => (p.1.1, (p.1.2, p.2)) :=
      (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact hF.comp hG
  measurableSet_halt := by
    have h : MeasurableSet ((Prod.fst : ℕ × ((ι × Ω) × (ℕ → ℝ)) → ℕ) ⁻¹' {t | n ≤ t}) :=
      measurable_fst MeasurableSet.of_discrete
    rwa [Set.preimage_ofPred_eq] at h
  measurable_out := hg.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
  halts := fun i ω y => by
    show n ≤ _
    rw [feed_fst_of_counter n (fun _ _ => rfl) ((i, ω), 0) y n le_rfl]

namespace Machine

section FixedRead

variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ)
  {pt : ℕ → ι × Ω → X} (hpt : ∀ t, Measurable (pt t)) {g : ι × Ω → (ℕ → ℝ) → α}
  (hg : Measurable fun p : (ι × Ω) × (ℕ → ℝ) => g p.1 p.2) {ℓ : X → ℝ} {b : X → ENNReal}

/-- The state of a fixed schedule in round `t ≤ n`: the round, the input and seed, the observations so far. -/
lemma fixedRead_traj (i : ι) (ω : Ω) (z : ℕ → ℝ) : ∀ t ≤ n,
    (fixedRead ν n hpt hg).traj ℓ ((fixedRead ν n hpt hg).init i ω) z t =
      (t, ((i, ω), fun u => if u < t then ℓ (pt u (i, ω)) + z u else 0))
  | 0, _ => by
    refine Prod.ext rfl (Prod.ext rfl (funext fun u => ?_))
    simp only [traj_zero, not_lt_zero, ite_false]
    rfl
  | t + 1, ht => by
    have ih := fixedRead_traj i ω z t (by omega)
    have hnm : (fixedRead ν n hpt hg).traj ℓ ((fixedRead ν n hpt hg).init i ω) z t ∉
        (fixedRead ν n hpt hg).halt := by
      rw [ih]; show ¬ n ≤ t; omega
    rw [traj_succ_of_not_mem hnm, ih]
    refine Prod.ext rfl (Prod.ext rfl (funext fun u => ?_))
    show Function.update _ t _ u = _
    dsimp only
    rcases lt_trichotomy u t with hu | rfl | hu
    · simp only [Function.update_of_ne hu.ne, hu, show u < t + 1 by omega, ↓reduceIte]
    · simp only [Function.update_self, show u < u + 1 by omega, ↓reduceIte]
    · simp only [Function.update_of_ne (show u ≠ t by omega), show ¬ u < t by omega,
        show ¬ u < t + 1 by omega, ↓reduceIte]

/-- The final state of a fixed schedule. -/
lemma fixedRead_final (i : ι) (ω : Ω) (z : ℕ → ℝ) :
    (fixedRead ν n hpt hg).traj ℓ ((fixedRead ν n hpt hg).init i ω) z n =
      (n, ((i, ω), fixedHist ℓ pt n (i, ω) z)) :=
  fixedRead_traj ν n hpt hg i ω z n le_rfl

/-- The bill of a run: the bill of the scheduled points. -/
lemma fixedRead_cost (i : ι) (ω : Ω) (z : ℕ → ℝ) :
    (fixedRead ν n hpt hg).cost ℓ b ((fixedRead ν n hpt hg).init i ω) z =
      ∑ t ∈ Finset.range n, b (pt t (i, ω)) := by
  unfold cost
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  have hnm : (fixedRead ν n hpt hg).traj ℓ ((fixedRead ν n hpt hg).init i ω) z t ∈
      (fixedRead ν n hpt hg).haltᶜ := by
    rw [fixedRead_traj ν n hpt hg i ω z t ht.le]; show ¬ n ≤ t; omega
  rw [Set.indicator_of_mem hnm, fixedRead_traj ν n hpt hg i ω z t ht.le]

end FixedRead

end Machine

end BcoDim.Lib.Bandit
