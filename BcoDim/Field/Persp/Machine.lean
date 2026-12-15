/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Machine.Main
public import BcoDim.Field.Persp.Spec.Tele
public import BcoDim.Field.Persp.Seed

/-!
# The machine of Theorem "The solve" against a random oracle

The field form of BcoDim/Persp/Machine/{Hist,Defs,Bill,Main}.lean. The machine `svM` is the N3 one: it keeps its
history (`histM`), replays the three runs from it and plays `svPlay`; it is built before the loss and reused as it
is. What changes is the semantics: in round `t` the machine observes `O.ev (θ t) x` at its play `x`, with `θ` the
sequence of the rounds' parameters (`Machine.trajF`).

* `histM_trajF`, `histM_outF`, `histM_costF`: a sequence `H` that is its own history against the oracle,
  `H u = O.ev (θ u) (pt u ((i, ω), trunc u H))`, gives the states up to the first round of the halting set, the halted
  state and the bill.
* `trueXF`, `trueActF`, `decPlayF`, `decHistF`: the runs on the inputs `psClassInF r W θ`, the schedule they play and
  its observations `O.ev (θ t) (decPlayF t)`; `decHistF` is the machine's own history (`decHistF_eq`).
* `halt_atF`, `not_halt_beforeF`: the first round of the halting set is `6 max_r T_r`; there the output is `psHatF`
  (`svOut_finalF`) and the bill of the plays before it is `psBillHatF` (`bill_finalF`).
* `psMachineF_spec_of : PSProjMeasSpec → PSMachineSpecF`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp.MachineAuxF

open MachineAux

/-! ### A machine that keeps its history, against a random oracle -/

section Hist

variable {X ι α Ω : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α] [MeasurableSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) {pt : ℕ → (ι × Ω) × (ℕ → ℝ) → X}
  (hpt : ∀ t, Measurable (pt t)) {hs : Set (HState ι Ω)} (hhs : MeasurableSet hs)
  (hn : ∀ s : HState ι Ω, s.1 = n → s ∈ hs) {g : HState ι Ω → α} (hg : Measurable g)
  {O : ROracle X} {b : X → ℝ≥0∞} {i : ι} {ω : Ω} {θ : ℕ → O.Θ} {H : ℕ → ℝ}

/-- The state of round `t`, before the first round of the halting set: the history truncated at `t`. -/
theorem histM_trajF (hH : ∀ u, H u = O.ev (θ u) (pt u ((i, ω), trunc u H))) :
    ∀ t, (∀ u < t, ((u, ((i, ω), trunc u H)) : HState ι Ω) ∉ hs) →
      (histM μ n hpt hhs hn hg).trajF O ((histM μ n hpt hhs hn hg).init i ω) θ t = (t, ((i, ω), trunc t H))
  | 0, _ => by
    rw [Machine.trajF_zero, trunc_zero]
  | t + 1, ht => by
    have ih := histM_trajF hH t fun u hu => ht u (by omega)
    have hnm : (histM μ n hpt hhs hn hg).trajF O ((histM μ n hpt hhs hn hg).init i ω) θ t ∉
        (histM μ n hpt hhs hn hg).halt := by
      rw [ih]
      exact ht t (by omega)
    rw [Machine.trajF_succ_of_not_mem hnm, ih]
    show histStep _ _ = _
    unfold histStep
    dsimp only
    rw [trunc_succ, hH t]

/-- The state of round `n`: that of the first round `τ ≤ n` of the halting set. -/
theorem histM_outF (hH : ∀ u, H u = O.ev (θ u) (pt u ((i, ω), trunc u H))) {τ : ℕ} (hτn : τ ≤ n)
    (hτ : ((τ, ((i, ω), trunc τ H)) : HState ι Ω) ∈ hs)
    (hlt : ∀ u < τ, ((u, ((i, ω), trunc u H)) : HState ι Ω) ∉ hs) :
    (histM μ n hpt hhs hn hg).trajF O ((histM μ n hpt hhs hn hg).init i ω) θ n = (τ, ((i, ω), trunc τ H)) := by
  have hτ' := histM_trajF μ n hpt hhs hn hg hH τ hlt
  rw [Machine.trajF_stays (by rw [hτ']; exact hτ) _ hτn, hτ']

/-- The bill of the run: the plays of the rounds before `τ`. -/
theorem histM_costF (hH : ∀ u, H u = O.ev (θ u) (pt u ((i, ω), trunc u H))) {τ : ℕ} (hτn : τ ≤ n)
    (hτ : ((τ, ((i, ω), trunc τ H)) : HState ι Ω) ∈ hs)
    (hlt : ∀ u < τ, ((u, ((i, ω), trunc u H)) : HState ι Ω) ∉ hs) :
    (histM μ n hpt hhs hn hg).costF O b n ((histM μ n hpt hhs hn hg).init i ω) θ =
      ∑ t ∈ Finset.range τ, b (pt t ((i, ω), trunc t H)) := by
  have hτ' := histM_trajF μ n hpt hhs hn hg hH τ hlt
  unfold Machine.costF
  rw [← Finset.sum_range_add_sum_Ico _ hτn]
  rw [Finset.sum_eq_zero (s := Finset.Ico τ n) fun t ht => ?_, add_zero]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have htr := histM_trajF μ n hpt hhs hn hg hH t fun u hu =>
      hlt u (lt_trans hu (Finset.mem_range.1 ht))
    have hnm : (histM μ n hpt hhs hn hg).trajF O ((histM μ n hpt hhs hn hg).init i ω) θ t ∈
        (histM μ n hpt hhs hn hg).haltᶜ := by
      rw [htr]
      exact hlt t (Finset.mem_range.1 ht)
    rw [Set.indicator_of_mem hnm, htr]
  · have hst := Machine.trajF_stays (M := histM μ n hpt hhs hn hg) (O := O) (θ := θ)
      (s := (histM μ n hpt hhs hn hg).init i ω) (by rw [hτ']; exact hτ) t (Finset.mem_Ico.1 ht).1
    rw [hst, hτ']
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hτ) _

end Hist

/-! ### The runs against the oracle -/

section Defs

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The state of the run of class `r` at step `n` on the inputs `psClassInF r W θ`. -/
noncomputable def trueXF (P : PSParams) (O : ROracle E) (i : PSIn E F) (ω : Seed E) (θ : ℕ → O.Θ) (r : Fin 3)
    (n : ℕ) : E × ℝ × ℝ :=
  psStateF P O i (svLev P ω.1 ω.2.1 r) (psClassInF r ω.2.2 θ) n

/-- The run of class `r` reads at its step `n` on the inputs `psClassInF r W θ`. -/
def trueActF (P : PSParams) (O : ROracle E) (i : PSIn E F) (ω : Seed E) (θ : ℕ → O.Θ) (r : Fin 3) (n : ℕ) :
    Prop :=
  n < P.Nst (svLev P ω.1 ω.2.1 r) ∧ svAlive P i (trueXF P O i ω θ r n)

/-- The play of round `t` of the schedule of the runs on the inputs `psClassInF r W θ`. -/
noncomputable def decPlayF (P : PSParams) (O : ROracle E) (i : PSIn E F) (ω : Seed E) (θ : ℕ → O.Θ) (t : ℕ) :
    E := by
  classical
  exact if trueActF P O i ω θ (rdCls t) (t / 6) then
    svPt P (trueXF P O i ω θ (rdCls t) (t / 6)) (ω.2.2 (3 * (t / 6) + rdCls t)) (t % 2) else 0

/-- The observations of that schedule against the oracle: round `t` reads `O.ev (θ t)` at its play. -/
noncomputable def decHistF (P : PSParams) (O : ROracle E) (i : PSIn E F) (ω : Seed E) (θ : ℕ → O.Θ) (t : ℕ) : ℝ :=
  O.ev (θ t) (decPlayF P O i ω θ t)

end Defs

section Lemmas

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (P : PSParams) (O : ROracle E) (i : PSIn E F) (ω : Seed E) (θ : ℕ → O.Θ)

/-- A transition of a run is the transition from the observations `O.ev θ± (R w ± W/2)`. -/
theorem psNextF_eq_svNext (j : ℕ) (x : E × ℝ × ℝ) (ξ : E × O.Θ × O.Θ) :
    psNextF P O i j x ξ =
      svNext P i j x (ξ.1, O.ev ξ.2.1 (svPt P x ξ.1 0), O.ev ξ.2.2 (svPt P x ξ.1 1)) := by
  simp only [psNextF, svNext, sadNext, psEstF, svEst, psReadF, svPt, ite_true, one_ne_zero, ite_false]

/-- A run that is not alive at step `n` is frozen from then on. -/
theorem psStateF_frozen (j : ℕ) (ξ : ℕ → E × O.Θ × O.Θ) {n : ℕ} (hn : ¬ svAlive P i (psStateF P O i j ξ n)) :
    ∀ m, n ≤ m → psStateF P O i j ξ m = psStateF P O i j ξ n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    show psNextF P O i j (psStateF P O i j ξ m) (ξ m) = _
    rw [ih, psNextF_eq_svNext, svNext_of_not_alive P i j hn]

/-- A run that does not read at step `n` does not read at step `n + 1`. -/
theorem trueActF_succ {r : Fin 3} {n : ℕ} (h : ¬ trueActF P O i ω θ r n) : ¬ trueActF P O i ω θ r (n + 1) := by
  intro h1
  apply h
  refine ⟨by have := h1.1; omega, ?_⟩
  by_contra hd
  have := psStateF_frozen P O i _ _ hd (n + 1) (by omega)
  exact hd (by have h2 := h1.2; unfold trueXF at h2; rwa [this] at h2)

theorem trueActF_mono {r : Fin 3} {n m : ℕ} (h : ¬ trueActF P O i ω θ r n) (hm : n ≤ m) :
    ¬ trueActF P O i ω θ r m := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact trueActF_succ P O i ω θ ih

open Classical in
/-- The play of the read `ph` of the step `n` of the class `r`. -/
theorem decPlayF_slot (n : ℕ) (r : Fin 3) {ph : ℕ} (hph : ph < 2) :
    decPlayF P O i ω θ (6 * n + 2 * r + ph) =
      if trueActF P O i ω θ r n then svPt P (trueXF P O i ω θ r n) (ω.2.2 (3 * n + r)) ph else 0 := by
  simp only [decPlayF, rdCls_slot n r hph, div_six_slot n r hph, mod_two_slot n r hph]

/-- The run replayed from `decHistF` is the run on the inputs `psClassInF r W θ`, up to its length. -/
theorem iChain_decHistF (r : Fin 3) :
    ∀ n ≤ P.Nst (svLev P ω.1 ω.2.1 r),
      iChain (svNext P i (svLev P ω.1 ω.2.1 r)) (sadStart P.lam) (psClassIn r ω.2.2 (decHistF P O i ω θ)) n =
        trueXF P O i ω θ r n
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := iChain_decHistF r n (by omega)
    show svNext P i _ (iChain _ _ _ n) (psClassIn r ω.2.2 (decHistF P O i ω θ) n) =
      psNextF P O i _ (trueXF P O i ω θ r n) (psClassInF r ω.2.2 θ n)
    rw [ih, psNextF_eq_svNext]
    by_cases ha : svAlive P i (trueXF P O i ω θ r n)
    · have hact : trueActF P O i ω θ r n := ⟨by omega, ha⟩
      have h0 := decPlayF_slot P O i ω θ n r (ph := 0) (by norm_num)
      have h1 := decPlayF_slot P O i ω θ n r (ph := 1) (by norm_num)
      rw [ite_eq_left hact, add_zero] at h0
      rw [ite_eq_left hact] at h1
      simp only [psClassIn, psClassInF, decHistF, h0, h1]
    · rw [svNext_of_not_alive P i _ ha, svNext_of_not_alive P i _ ha]

/-- The replay from `decHistF` at a step `n` is the true run at the step `n` capped at its length. -/
theorem svX_decHistF (r : Fin 3) (n : ℕ) :
    svX P i ω (decHistF P O i ω θ) r n = trueXF P O i ω θ r (min n (P.Nst (svLev P ω.1 ω.2.1 r))) :=
  iChain_decHistF P O i ω θ r _ (min_le_right _ _)

/-- At its step `n`, the replay from the truncation at `t ≥ 6n` reads as the true run. -/
theorem svAct_trunc_decHistF (r : Fin 3) {n t : ℕ} (ht : 6 * n ≤ t) :
    svAct P i ω (trunc t (decHistF P O i ω θ)) r n ↔ trueActF P O i ω θ r n := by
  unfold svAct trueActF
  rw [svX_trunc P i ω _ r ht, svX_decHistF]
  constructor
  · rintro ⟨h1, h2⟩
    rw [min_eq_left h1.le] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [min_eq_left h1.le]
    exact ⟨h1, h2⟩

/-- The play of the machine on the truncated `decHistF` is `decPlayF`. -/
theorem svPlay_trunc_decHistF (t : ℕ) :
    svPlay P t ((i, ω), trunc t (decHistF P O i ω θ)) = decPlayF P O i ω θ t := by
  have ht : 6 * (t / 6) ≤ t := Nat.mul_div_le t 6
  have hA := svAct_trunc_decHistF P O i ω θ (rdCls t) ht
  unfold svPlay decPlayF
  dsimp only
  by_cases h : trueActF P O i ω θ (rdCls t) (t / 6)
  · rw [ite_eq_left (hA.2 h), ite_eq_left h, svX_trunc P i ω _ _ ht, svX_decHistF, min_eq_left h.1.le]
  · rw [ite_eq_right (fun h' => h (hA.1 h')), ite_eq_right h]

/-- `decHistF` is its own history: each observation is the oracle's realisation at the machine's play. -/
theorem decHistF_eq (t : ℕ) :
    decHistF P O i ω θ t = O.ev (θ t) (svPlay P t ((i, ω), trunc t (decHistF P O i ω θ))) := by
  rw [svPlay_trunc_decHistF]
  rfl

/-- The truncated `decHistF` at round `t` is in the halting set iff `t = 6n` and no run reads at step `n`. -/
theorem mem_svHalt_iffF (t : ℕ) :
    ((t, ((i, ω), trunc t (decHistF P O i ω θ))) : HState (PSIn E F) (Seed E)) ∈ svHalt P ↔
      t % 6 = 0 ∧ ∀ r, ¬ trueActF P O i ω θ r (t / 6) := by
  have ht : 6 * (t / 6) ≤ t := Nat.mul_div_le t 6
  show (t % 6 = 0 ∧ ∀ r, ¬ svAct P i ω (trunc t (decHistF P O i ω θ)) r (t / 6)) ↔ _
  simp only [svAct_trunc_decHistF P O i ω θ _ ht]

/-! ### The halting round, the output and the bill -/

theorem exists_not_trueActF (r : Fin 3) : ∃ n, ¬ trueActF P O i ω θ r n :=
  ⟨P.Nst (svLev P ω.1 ω.2.1 r), fun h => lt_irrefl _ h.1⟩

/-- The number of steps at which the run of class `r` reads: its first step without a read. -/
noncomputable def turnsNF (r : Fin 3) : ℕ := by
  classical
  exact Nat.find (exists_not_trueActF P O i ω θ r)

theorem trueActF_iff (r : Fin 3) (n : ℕ) : trueActF P O i ω θ r n ↔ n < turnsNF P O i ω θ r := by
  classical
  unfold turnsNF
  constructor
  · intro h
    by_contra hle
    exact trueActF_mono P O i ω θ (Nat.find_spec (exists_not_trueActF P O i ω θ r)) (not_lt.1 hle) h
  · intro h
    have := Nat.find_min (exists_not_trueActF P O i ω θ r) h
    exact not_not.1 this

theorem turnsNF_le (r : Fin 3) : turnsNF P O i ω θ r ≤ P.Nst (svLev P ω.1 ω.2.1 r) := by
  by_contra h
  exact lt_irrefl _ ((trueActF_iff P O i ω θ r _).2 (not_le.1 h)).1

/-- The number of steps of the schedule: the largest number of reads of a class. -/
noncomputable def haltNF : ℕ := Finset.univ.sup (turnsNF P O i ω θ)

theorem turnsNF_le_haltNF (r : Fin 3) : turnsNF P O i ω θ r ≤ haltNF P O i ω θ :=
  Finset.le_sup (f := turnsNF P O i ω θ) (Finset.mem_univ r)

theorem haltNF_le {M : ℕ} (hM : ∀ r, P.Nst (svLev P ω.1 ω.2.1 r) ≤ M) : haltNF P O i ω θ ≤ M :=
  Finset.sup_le fun r _ => (turnsNF_le P O i ω θ r).trans (hM r)

/-- The decoded history is in the halting set at the round `6 n_h`. -/
theorem halt_atF :
    ((6 * haltNF P O i ω θ, ((i, ω), trunc (6 * haltNF P O i ω θ) (decHistF P O i ω θ))) :
      HState (PSIn E F) (Seed E)) ∈ svHalt P := by
  rw [mem_svHalt_iffF]
  refine ⟨by omega, fun r h => ?_⟩
  rw [show 6 * haltNF P O i ω θ / 6 = haltNF P O i ω θ by omega, trueActF_iff] at h
  exact absurd (turnsNF_le_haltNF P O i ω θ r) (not_le.2 h)

/-- ... and in no round before. -/
theorem not_halt_beforeF :
    ∀ t < 6 * haltNF P O i ω θ, ((t, ((i, ω), trunc t (decHistF P O i ω θ))) : HState (PSIn E F) (Seed E)) ∉
      svHalt P := by
  intro t ht hmem
  rw [mem_svHalt_iffF] at hmem
  have hlt : t / 6 < haltNF P O i ω θ := by omega
  obtain ⟨r, -, hr⟩ := Finset.lt_sup_iff.1 hlt
  exact hmem.2 r ((trueActF_iff P O i ω θ r _).2 hr)

/-- A run that does not read at step `n` has at step `n` capped at its length the state at its length. -/
theorem trueXF_min_of_not (r : Fin 3) {n : ℕ} (h : ¬ trueActF P O i ω θ r n) :
    trueXF P O i ω θ r (min n (P.Nst (svLev P ω.1 ω.2.1 r))) =
      trueXF P O i ω θ r (P.Nst (svLev P ω.1 ω.2.1 r)) := by
  rcases le_or_gt (P.Nst (svLev P ω.1 ω.2.1 r)) n with hn | hn
  · rw [min_eq_right hn]
  · rw [min_eq_left hn.le]
    have hd : ¬ svAlive P i (trueXF P O i ω θ r n) := fun ha => h ⟨hn, ha⟩
    exact (psStateF_frozen P O i _ _ hd _ hn.le).symm

/-- The output of a replayed run at the halting step is the output of the run at its length. -/
theorem svRunOut_finalF (r : Fin 3) :
    svRunOut P i ω (trunc (6 * haltNF P O i ω θ) (decHistF P O i ω θ)) r (haltNF P O i ω θ) =
      psRunOutF P O i (svLev P ω.1 ω.2.1 r) (psClassInF r ω.2.2 θ) := by
  have hnot : ¬ trueActF P O i ω θ r (haltNF P O i ω θ) := by
    rw [trueActF_iff]
    exact not_lt.2 (turnsNF_le_haltNF P O i ω θ r)
  unfold svRunOut
  rw [svX_trunc P i ω _ r le_rfl, svX_decHistF, trueXF_min_of_not P O i ω θ r hnot]
  rfl

/-- The output at the halting round is the decoded output. -/
theorem svOut_finalF (hJ : ω.1 ≤ P.j1) :
    svOut P ((6 * haltNF P O i ω θ, ((i, ω), trunc (6 * haltNF P O i ω θ) (decHistF P O i ω θ))) :
      HState (PSIn E F) (Seed E)) = psHatF P O i (ω, θ) := by
  unfold svOut psHatF
  dsimp only
  rw [show 6 * haltNF P O i ω θ / 6 = haltNF P O i ω θ by omega, svRunOut_finalF, svRunOut_finalF,
    svRunOut_finalF, svLev_eq_psLev P hJ, svLev_eq_psLev P hJ, svLev_eq_psLev P hJ, psLev_self, psLev_one,
    psLev_two]

/-- The number of steps at which a run is alive, below its length, is its number of reads. -/
theorem psTurnsF_eq (hJ : ω.1 ≤ P.j1) (r : Fin 3) :
    psTurnsF P O i ω.1 ω.2.1 r ω.2.2 θ = (turnsNF P O i ω θ r : ℝ) := by
  unfold psTurnsF
  rw [← svLev_eq_psLev P hJ]
  rw [sum_range_of_ite_lt (turnsNF_le P O i ω θ r) _ (fun _ => (1 : ℝ)) fun n hn => ?_]
  · simp
  · show sadLive _ _ _ _ _ (trueXF P O i ω θ r n) = _
    by_cases ha : svAlive P i (trueXF P O i ω θ r n)
    · rw [(sadLive_eq_one_iff P i _).2 ha, ite_eq_left ((trueActF_iff P O i ω θ r n).1 ⟨hn, ha⟩)]
    · rw [sadLive_eq_zero_of_not P i _ ha,
        ite_eq_right fun h => ha ((trueActF_iff P O i ω θ r n).2 h).2]

/-- The reads of a run, billed by `b`. -/
noncomputable def readBillF (b : E → ℝ≥0∞) (r : Fin 3) (n : ℕ) : ℝ≥0∞ :=
  b (svPt P (trueXF P O i ω θ r n) (ω.2.2 (3 * n + r)) 0) + b (svPt P (trueXF P O i ω θ r n) (ω.2.2 (3 * n + r)) 1)

theorem psRunBillF_eq (hJ : ω.1 ≤ P.j1) (b : E → ℝ≥0∞) (r : Fin 3) :
    psRunBillF P O b i (psLev P ω.1 ω.2.1 r) (psClassInF r ω.2.2 θ) =
      ∑ n ∈ Finset.range (turnsNF P O i ω θ r), readBillF P O i ω θ b r n := by
  unfold psRunBillF
  rw [← svLev_eq_psLev P hJ]
  refine sum_range_of_ite_lt (turnsNF_le P O i ω θ r) _ _ fun n hn => ?_
  have hl : psLiveF P O i (svLev P ω.1 ω.2.1 r) (psClassInF r ω.2.2 θ) n =
      sadLive (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.lam P.σ P.Δ0 (trueXF P O i ω θ r n) := rfl
  rw [hl]
  by_cases ha : svAlive P i (trueXF P O i ω θ r n)
  · rw [(sadLive_eq_one_iff P i _).2 ha, ite_eq_left ((trueActF_iff P O i ω θ r n).1 ⟨hn, ha⟩),
      ENNReal.ofReal_one, one_mul]
    simp only [readBillF, svPt, trueXF, psClassInF, ite_true, one_ne_zero, ite_false]
  · rw [sadLive_eq_zero_of_not P i _ ha, ite_eq_right fun h => ha ((trueActF_iff P O i ω θ r n).2 h).2,
      ENNReal.ofReal_zero, zero_mul]

/-- The bill of the plays before the halting round is the decoded bill. -/
theorem bill_finalF (hJ : ω.1 ≤ P.j1) (b : E → ℝ≥0∞) :
    ∑ t ∈ Finset.range (6 * haltNF P O i ω θ), b (svPlay P t ((i, ω), trunc t (decHistF P O i ω θ))) =
      psBillHatF P O b i (ω, θ) := by
  simp_rw [svPlay_trunc_decHistF]
  rw [sum_range_six_mul]
  have hslot : ∀ n (r : Fin 3), b (decPlayF P O i ω θ (6 * n + 2 * r)) +
      b (decPlayF P O i ω θ (6 * n + 2 * r + 1)) =
        if n < turnsNF P O i ω θ r then readBillF P O i ω θ b r n else b 0 + b 0 := by
    intro n r
    have h0 := decPlayF_slot P O i ω θ n r (ph := 0) (by norm_num)
    have h1 := decPlayF_slot P O i ω θ n r (ph := 1) (by norm_num)
    rw [add_zero] at h0
    rw [h0, h1]
    by_cases h : trueActF P O i ω θ r n
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left ((trueActF_iff P O i ω θ r n).1 h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right fun h' => h ((trueActF_iff P O i ω θ r n).2 h')]
  simp_rw [hslot]
  rw [sum_slots_ite _ _ (turnsNF_le_haltNF P O i ω θ)]
  unfold psBillHatF
  dsimp only
  simp_rw [psRunBillF_eq P O i ω θ hJ b, psTurnsF_eq P O i ω θ hJ]
  congr 1
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 => (turnsNF P O i ω θ r : ℝ)) =
      (haltNF P O i ω θ : ℝ) := by
    refine le_antisymm (Finset.sup'_le _ _ fun r _ => by exact_mod_cast turnsNF_le_haltNF P O i ω θ r) ?_
    obtain ⟨r0, -, hr0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (turnsNF P O i ω θ)
    unfold haltNF
    rw [hr0]
    exact Finset.le_sup' (fun r : Fin 3 => (turnsNF P O i ω θ r : ℝ)) (Finset.mem_univ r0)
  rw [hsup]
  have hreal : 6 * (haltNF P O i ω θ : ℝ) - 2 * ∑ r : Fin 3, (turnsNF P O i ω θ r : ℝ) =
      ((∑ r : Fin 3, 2 * (haltNF P O i ω θ - turnsNF P O i ω θ r) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (turnsNF_le_haltNF P O i ω θ _)]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    ring
  rw [hreal, ENNReal.ofReal_natCast, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [nsmul_eq_mul]
  push_cast
  ring

end Lemmas

/-! ### The machine -/

/-- Almost surely under the seed law and the parameters, the level lies in `(j₀, j₁]`. -/
theorem ae_levelF (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (P : PSParams) (O : ROracle E) :
    ∀ᵐ p ∂(psSeedLaw (E := E) P).prod O.seqLaw, p.1.1 ∈ Finset.Ioc P.j0 P.j1 := by
  rw [ae_iff]
  have hS : MeasurableSet {p : (ℕ × Fin 3 × (ℕ → E)) × (ℕ → O.Θ) | ¬ p.1.1 ∈ Finset.Ioc P.j0 P.j1} :=
    (measurable_fst.comp measurable_fst) (MeasurableSet.of_discrete (s := {j : ℕ | ¬ j ∈ Finset.Ioc P.j0 P.j1}))
  rw [← lintegral_indicator_one hS, psSeed_lintegralF E (ℕ → O.Θ) P O.seqLaw _ (measurable_one.indicator hS)]
  refine Finset.sum_eq_zero fun j hj => ?_
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ ?_)
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun q => ?_)
  exact Set.indicator_of_notMem (fun h : ¬ j ∈ Finset.Ioc P.j0 P.j1 => h hj) _

section Machine

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]
  (P : PSParams) (hV : P.Valid) (hR : P.Regime) (hproj : PSProjMeasSpec) (O : ROracle E) (i : PSIn E F)
  (ω : Seed E) (θ : ℕ → O.Θ)

omit [FiniteDimensional ℝ E] [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
include hV hR in
theorem haltNF_le_bound : 6 * haltNF P O i ω θ ≤ 6 * P.Nst P.j1 :=
  Nat.mul_le_mul_left 6 (haltNF_le P O i ω θ fun r => nst_svLev_le P hV hR _ _ r)

/-- The output of the machine on the seed `ω` and the parameters `θ` is the output at the halting round. -/
theorem svM_out_finalF :
    (svM (E := E) (F := F) P hV hR hproj).out
        ((svM (E := E) (F := F) P hV hR hproj).trajF O ((svM (E := E) (F := F) P hV hR hproj).init i ω) θ
          (svM (E := E) (F := F) P hV hR hproj).bound) =
      svOut P ((6 * haltNF P O i ω θ, ((i, ω), trunc (6 * haltNF P O i ω θ) (decHistF P O i ω θ))) :
        HState (PSIn E F) (Seed E)) := by
  have := psSeedLaw_isProb E P hR
  have h := histM_outF (psSeedLaw P) (6 * P.Nst P.j1) (measurable_svPlay P hproj hV)
    (measurableSet_svHalt P hproj hV) (svHalt_bound P hV hR) (measurable_svOut P hproj hV)
    (O := O) (i := i) (ω := ω) (θ := θ) (H := decHistF P O i ω θ) (fun t => decHistF_eq P O i ω θ t)
    (haltNF_le_bound P hV hR O i ω θ) (halt_atF P O i ω θ) (not_halt_beforeF P O i ω θ)
  show svOut P ((svM (E := E) (F := F) P hV hR hproj).trajF O ((svM (E := E) (F := F) P hV hR hproj).init i ω) θ
    (6 * P.Nst P.j1)) = _
  rw [← h]
  rfl

/-- The bill of the machine on the seed `ω` and the parameters `θ` is the bill of the plays before the halting
round. -/
theorem svM_costF (b : E → ℝ≥0∞) :
    (svM (E := E) (F := F) P hV hR hproj).costF O b (svM (E := E) (F := F) P hV hR hproj).bound
        ((svM (E := E) (F := F) P hV hR hproj).init i ω) θ =
      ∑ t ∈ Finset.range (6 * haltNF P O i ω θ), b (svPlay P t ((i, ω), trunc t (decHistF P O i ω θ))) := by
  have := psSeedLaw_isProb E P hR
  exact histM_costF (psSeedLaw P) (6 * P.Nst P.j1) (measurable_svPlay P hproj hV)
    (measurableSet_svHalt P hproj hV) (svHalt_bound P hV hR) (measurable_svOut P hproj hV)
    (O := O) (b := b) (i := i) (ω := ω) (θ := θ) (H := decHistF P O i ω θ) (fun t => decHistF_eq P O i ω θ t)
    (haltNF_le_bound P hV hR O i ω θ) (halt_atF P O i ω θ) (not_halt_beforeF P O i ω θ)

end Machine

end BcoDim.Persp.MachineAuxF

namespace BcoDim.Persp

open MachineAux MachineAuxF

/-- **The machine of Theorem "The solve"** against random oracles, from the measurability of the run's projection: at most
`6 N_{j₁}` plays on every path; against every random oracle, its output has the law of the decoded output and its
expected bill is the mean of the decoded bill. -/
theorem psMachineF_spec_of (hproj : PSProjMeasSpec) : PSMachineSpecF := by
  intro E F _ _ _ _ _ _ _ _ _ _ P hV hR
  refine ⟨svM P hV hR hproj, (svM_bound P hV hR hproj).le, fun O b i _ => ⟨?_, ?_⟩⟩
  · unfold Machine.olawF Machine.PF
    rw [svM_mu]
    refine Measure.map_congr ?_
    filter_upwards [ae_levelF E P O] with p hp
    exact (svM_out_finalF P hV hR hproj O i p.1 p.2).trans
      (svOut_finalF P O i p.1 p.2 (Finset.mem_Ioc.1 hp).2)
  · unfold Machine.ecostF Machine.PF
    rw [svM_mu]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_levelF E P O] with p hp
    exact (svM_costF P hV hR hproj O i p.1 p.2 b).trans
      (bill_finalF P O i p.1 p.2 (Finset.mem_Ioc.1 hp).2 b)

end BcoDim.Persp
