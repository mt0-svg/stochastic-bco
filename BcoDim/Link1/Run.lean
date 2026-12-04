/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Alone

@[expose] public section

/-!
# Link 1, first phase: the anchor run with the record of its clouds

The first phase of the link-1 machine: the anchor `A(1/2, d^{1/2})` run for
`T` rounds as in `Alone.machine` (BcoDim/Anchor/Alone.lean), reading `(2/5)(y + β(max(1, |x|)))` of a physical read `y` at
its play `x`, which keeps the record of its state before each round. Its input (the point `v` of link 1) is ignored;
its output is the record, the tuples `(μ_u, A_u, S_u, Y_u)` of the clouds `u < T` (`recOf`), from which the second
phase (BcoDim/Link1/Sel.lean) selects a cloud.

* `traj_recMachine`: before the halt the state is the round, the seed, the anchor's run on `anchorLoss f` with the
  noise `(2/5) z`, and the record of the rounds before it.
* `cost_recMachine`, `ecostN_recMachine_le`: the bill is the regret of the `T` plays of the anchor, at most
  `(5/2) F_max/η + 12` in expectation by Lemma 4.3 of the paper under every noise of the class N3, and in particular
  at the standard Gaussian noise.
* `olawN_recMachine`: the law of the output under the noise laws `nz` is the image of the anchor's probability
  setting `Alone.settingN` by the record of the run.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim

open Anchor

namespace Link1

variable {D : ℕ}

/-- The states: the round, the exploration vectors (the seed), the anchor's tuple, the record of the tuples of the
rounds before. -/
abbrev RState (D : ℕ) := ℕ × ((ℕ → Euc D) × (Alone.Tup D × (ℕ → Alone.Tup D)))

/-- The play of a state: `μ + A w_t`. -/
def rAct (s : RState D) : Euc D := s.2.2.1.1 + s.2.2.1.2.1 (s.2.1 s.1)

/-- One step: the anchor reads the corrected observation, the record keeps the tuple of the round. -/
noncomputable def rStep (p : LGPar D) (s : RState D) (y : ℝ) : RState D :=
  (s.1 + 1, (s.2.1, (Alone.aStep p s.1 ((s.2.2.1, s.2.1 s.1), Alone.aRead (rAct s) y),
    Function.update s.2.2.2 s.1 s.2.2.1)))

lemma measurable_rAct : Measurable (rAct (D := D)) := by
  refine measurable_from_prod_countable_right fun t => ?_
  show Measurable fun y : (ℕ → Euc D) × (Alone.Tup D × (ℕ → Alone.Tup D)) => y.2.1.1 + y.2.1.2.1 (y.1 t)
  exact measurable_snd.fst.fst.add ((continuous_fst.clm_apply continuous_snd).measurable.comp
    (measurable_snd.fst.snd.fst.prodMk ((measurable_pi_apply t).comp measurable_fst)))

lemma measurable_rStep (p : LGPar D) : Measurable fun q : RState D × ℝ => rStep p q.1 q.2 := by
  have hF : Measurable fun q : ℕ × (((ℕ → Euc D) × (Alone.Tup D × (ℕ → Alone.Tup D))) × ℝ) =>
      rStep p (q.1, q.2.1) q.2.2 := by
    refine measurable_from_prod_countable_right fun t => ?_
    have hx : Measurable fun y : ((ℕ → Euc D) × (Alone.Tup D × (ℕ → Alone.Tup D))) × ℝ => rAct (t, y.1) :=
      measurable_rAct.comp (measurable_const.prodMk measurable_fst)
    have hm : Measurable fun y : ((ℕ → Euc D) × (Alone.Tup D × (ℕ → Alone.Tup D))) × ℝ =>
        max (1 : ℝ) ‖rAct (t, y.1)‖ :=
      measurable_const.max hx.norm
    have hr : Measurable fun y : ((ℕ → Euc D) × (Alone.Tup D × (ℕ → Alone.Tup D))) × ℝ =>
        Alone.aRead (rAct (t, y.1)) y.2 :=
      measurable_const.mul (measurable_snd.add (measurable_betaR.comp hm))
    have hs : Measurable fun y : ((ℕ → Euc D) × (Alone.Tup D × (ℕ → Alone.Tup D))) × ℝ =>
        Alone.aStep p t ((y.1.2.1, y.1.1 t), Alone.aRead (rAct (t, y.1)) y.2) :=
      (Alone.measurable_aStep p t).comp
        ((measurable_fst.snd.fst.prodMk ((measurable_pi_apply t).comp measurable_fst.fst)).prodMk hr)
    have hu : Measurable fun y : ((ℕ → Euc D) × (Alone.Tup D × (ℕ → Alone.Tup D))) × ℝ =>
        Function.update y.1.2.2 t y.1.2.1 :=
      measurable_update'.comp (measurable_fst.snd.snd.prodMk measurable_fst.snd.fst)
    show Measurable fun y : ((ℕ → Euc D) × (Alone.Tup D × (ℕ → Alone.Tup D))) × ℝ =>
      ((t + 1, (y.1.1, (Alone.aStep p t ((y.1.2.1, y.1.1 t), Alone.aRead (rAct (t, y.1)) y.2),
        Function.update y.1.2.2 t y.1.2.1))) : RState D)
    exact measurable_const.prodMk (measurable_fst.fst.prodMk (hs.prodMk hu))
  exact hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

/-- The anchor with the record: it ignores its input, runs `p` for `T` rounds on the physical reads corrected by
`aRead`, and outputs the record of the tuples of the rounds `u < T`. -/
@[reducible] noncomputable def recMachine (p : LGPar D) (T : ℕ) : Machine (Euc D) (Euc D) (ℕ → Alone.Tup D) where
  S := RState D
  Ω := ℕ → Euc D
  μ := Measure.infinitePi fun _ => gam D
  init _ w := (0, (w, (Alone.toTup p.init, fun _ => Alone.toTup p.init)))
  act := rAct
  step := rStep p
  halt := {s | T ≤ s.1}
  out s := s.2.2.2
  bound := T
  measurable_init := measurable_const.prodMk (measurable_snd.prodMk measurable_const)
  measurable_act := measurable_rAct
  measurable_step := measurable_rStep p
  measurableSet_halt := measurable_fst (MeasurableSet.of_discrete (s := {n : ℕ | T ≤ n}))
  measurable_out := measurable_snd.snd.snd
  halts := fun _ w y => by
    rcases VTestPar.feed_halted_or (Y := (ℕ → Euc D) × (Alone.Tup D × (ℕ → Alone.Tup D))) (step := rStep p)
      (H := {s : RState D | T ≤ s.1}) (fun _ _ => rfl)
      (w, (Alone.toTup p.init, fun _ => Alone.toTup p.init)) y T with h | h
    · exact h
    · exact h.ge

section Run

variable (p : LGPar D) (T : ℕ) (f : Euc D → ℝ)

/-- The record before round `t`: the anchor's tuples of the rounds `u < t`, the first tuple elsewhere. -/
noncomputable def recOf (w : ℕ → Euc D) (z : ℕ → ℝ) (t : ℕ) : ℕ → Alone.Tup D :=
  fun u => if u < t then Alone.toTup (p.run (anchorLoss f) (2 / 5) w z u) else Alone.toTup p.init

/-- Before the halt, the machine's state is the round, the seed, the anchor's run on `anchorLoss f` with the noise
`(2/5) z`, and the record of the rounds before. -/
lemma traj_recMachine (c : Euc D) (w : ℕ → Euc D) (z : ℕ → ℝ) :
    ∀ t ≤ T, (recMachine p T).traj (physOracle f) ((recMachine p T).init c w) z t =
      (t, (w, (Alone.toTup (p.run (anchorLoss f) (2 / 5) w z t), recOf p f w z t)))
  | 0, _ => by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun u => ?_)))
    simp only [recOf, not_lt_zero, ↓reduceIte]
    rfl
  | t + 1, ht => by
    have ih := traj_recMachine c w z t (by omega)
    have hnm : (recMachine p T).traj (physOracle f) ((recMachine p T).init c w) z t ∉ (recMachine p T).halt := by
      rw [ih]
      show ¬ T ≤ t
      omega
    rw [Machine.traj_succ_of_not_mem hnm, ih]
    have hy : Alone.aRead (p.runPlay (anchorLoss f) (2 / 5) w z t)
        (physOracle f (p.runPlay (anchorLoss f) (2 / 5) w z t) + z t) =
        anchorLoss f (p.runPlay (anchorLoss f) (2 / 5) w z t) + 2 / 5 * z t := by
      unfold Alone.aRead physOracle anchorLoss Bandit.ext
      ring
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (funext fun u => ?_)))
    · show Alone.toTup (p.step t (p.run (anchorLoss f) (2 / 5) w z t) (w t)
          (Alone.aRead (p.runPlay (anchorLoss f) (2 / 5) w z t)
            (physOracle f (p.runPlay (anchorLoss f) (2 / 5) w z t) + z t))) = _
      rw [hy]
      rfl
    · show Function.update (recOf p f w z t) t (Alone.toTup (p.run (anchorLoss f) (2 / 5) w z t)) u =
        recOf p f w z (t + 1) u
      unfold recOf
      rcases lt_trichotomy u t with hu | rfl | hu
      · simp only [Function.update_of_ne hu.ne, hu, show u < t + 1 by omega, ↓reduceIte]
      · simp only [Function.update_self, show u < u + 1 by omega, ↓reduceIte]
      · simp only [Function.update_of_ne (show u ≠ t by omega), show ¬ u < t by omega,
          show ¬ u < t + 1 by omega, ↓reduceIte]

/-- The output of a run is the record of the `T` rounds. -/
lemma out_final_recMachine (c : Euc D) (w : ℕ → Euc D) (z : ℕ → ℝ) :
    (recMachine p T).out ((recMachine p T).final (physOracle f) ((recMachine p T).init c w) z) =
      recOf p f w z T := by
  unfold Machine.final
  rw [show (recMachine p T).bound = T from rfl, traj_recMachine p T f c w z T le_rfl]

/-- The bill of a run is the regret of the anchor's `T` plays. -/
lemma cost_recMachine (hf : f ∈ LossB D) (c : Euc D) (w : ℕ → Euc D) (z : ℕ → ℝ) :
    (recMachine p T).cost (physOracle f) (physBill f) ((recMachine p T).init c w) z =
      ENNReal.ofReal (∑ t ∈ range T, excess f (p.runPlay (anchorLoss f) (2 / 5) w z t)) := by
  unfold Machine.cost
  rw [ENNReal.ofReal_sum_of_nonneg fun t _ => LossB.excess_nonneg hf _]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htT : t < T := Finset.mem_range.1 ht
  rw [traj_recMachine p T f c w z t htT.le,
    Set.indicator_of_mem (show _ ∈ (recMachine p T).haltᶜ from fun h => (show ¬ T ≤ t by omega) h)]
  rfl

/-- The law of the output under the noise laws `nz ∈ noiseN3`: the image of the anchor's probability setting
`Alone.settingN` by the record of the run. -/
lemma olawN_recMachine {nz : NoiseSeq} (hnz : nz ∈ noiseN3) (c : Euc D) :
    (recMachine p T).olawN nz (physOracle f) c = (Alone.settingN D nz hnz).P.map fun ω => recOf p f ω.1 ω.2 T := by
  unfold Machine.olawN Machine.PN
  congr 1
  funext ω
  exact out_final_recMachine p T f c ω.1 ω.2

lemma measurable_recOf (hf : f ∈ LossB D) : Measurable fun ω : (ℕ → Euc D) × (ℕ → ℝ) => recOf p f ω.1 ω.2 T := by
  have h := (recMachine p T).measurable_out_final (LossB.measurable_physOracle hf) (0 : Euc D)
  have e : (fun q : (recMachine p T).Ω × (ℕ → ℝ) =>
      (recMachine p T).out ((recMachine p T).final (physOracle f) ((recMachine p T).init 0 q.1) q.2)) =
      fun ω => recOf p f ω.1 ω.2 T :=
    funext fun ω => out_final_recMachine p T f 0 ω.1 ω.2
  rw [e] at h
  exact h

end Run

variable {k : LGConst} {T : ℕ}

/-- Lemma 4.3 of the paper bounds the expected bill of the first phase under the noise laws
`nz ∈ noiseN3` by `(5/2) F_max/η + 12`. -/
lemma ecostN_recMachine_le (hR : LemmaREGTN) (hk : k.Valid) (hD : 1 ≤ D) (hT : 2 ≤ T)
    (hS : (anchorPar k D T).SizeOK) {f : Euc D → ℝ} (hf : f ∈ LossB D) {nz : NoiseSeq} (hnz : nz ∈ noiseN3)
    (c : Euc D) :
    (recMachine (anchorPar k D T) T).ecostN nz (physOracle f) (physBill f) c ≤
      ENNReal.ofReal ((5 / 2) * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) + 12) := by
  refine le_trans (le_of_eq ?_) (Alone.lintegral_regret_leN hR hk hD hT hS hf hnz)
  unfold Machine.ecostN
  exact lintegral_congr fun ω => cost_recMachine (anchorPar k D T) T f hf c ω.1 ω.2

end Link1

end BcoDim
