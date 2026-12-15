/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Machine.Defs

/-!
# The halting round, the output and the bill of the schedule on the decoded history

Against the oracle `φ` and the noise `z`, at a seed `(J, u, W)` with `J ≤ j₁`:

* the run of class `r` reads exactly at its steps `n < T_r` (`turnsN`, `trueAct_iff`), with `T_r ≤ N_r`, and
  `T_r = Σ_{n < N_r} 1{alive at n}` (`psTurns_eq`);
* the first round of the halting set along the decoded history is `6 n_h` with `n_h = max_r T_r` (`halt_at`,
  `not_halt_before`);
* the output there is the decoded output `psHat` (`svOut_final`): a run that stopped before its length is frozen;
* the bill of the plays before `6 n_h` is the decoded bill `psBillHat` (`bill_final`): each run's reads at its steps
  `n < T_r`, and `2 (n_h - T_r)` fillers at `0` for each class, `6 max_r T_r - 2 Σ_r T_r` in all.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp.MachineAux

/-! ### Sums over initial segments and over slots -/

/-- A sum over `n < N` of terms that vanish from `T ≤ N` on is the sum over `n < T`. -/
theorem sum_range_of_ite_lt {M : Type*} [AddCommMonoid M] {N T : ℕ} (hT : T ≤ N) (g a : ℕ → M)
    (hg : ∀ n < N, g n = if n < T then a n else 0) :
    ∑ n ∈ Finset.range N, g n = ∑ n ∈ Finset.range T, a n := by
  rw [← Finset.sum_range_add_sum_Ico _ hT]
  rw [Finset.sum_eq_zero (s := Finset.Ico T N) fun n hn => ?_, add_zero]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_range.1 hn
    rw [hg n (by omega), ite_eq_left hn']
  · have hn' := Finset.mem_Ico.1 hn
    rw [hg n hn'.2, ite_eq_right (by omega)]

/-- The rounds `t < 6m` are the two reads of the slots of the three classes at the steps `n < m`. -/
theorem sum_range_six_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ m, ∑ t ∈ Finset.range (6 * m), f t =
      ∑ n ∈ Finset.range m, ∑ r : Fin 3, (f (6 * n + 2 * r) + f (6 * n + 2 * r + 1))
  | 0 => by simp
  | m + 1 => by
    rw [show 6 * (m + 1) = 6 * m + 6 by ring, Finset.sum_range_add, sum_range_six_mul f m,
      Finset.sum_range_succ _ m, Fin.sum_univ_three]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.val_zero, Fin.val_one, Fin.val_two]
    simp only [mul_zero, add_zero, zero_add, mul_one, add_assoc]

/-- Each class reads at its steps `n < T r` and fills at the others: the sum over the slots of the steps
`n < n_h` splits into the reads and `n_h - T r` fillers for each class. -/
theorem sum_slots_ite {M : Type*} [AddCommMonoid M] (T : Fin 3 → ℕ) (nh : ℕ) (hT : ∀ r, T r ≤ nh)
    (c : Fin 3 → ℕ → M) (f0 : M) :
    ∑ n ∈ Finset.range nh, ∑ r : Fin 3, (if n < T r then c r n else f0) =
      ∑ r : Fin 3, ∑ n ∈ Finset.range (T r), c r n + ∑ r : Fin 3, (nh - T r) • f0 := by
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_range_add_sum_Ico _ (hT r)]
  congr 1
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [ite_eq_left (Finset.mem_range.1 hn)]
  · rw [Finset.sum_congr rfl fun n hn => ite_eq_right (by have := (Finset.mem_Ico.1 hn).1; omega),
      Finset.sum_const, Nat.card_Ico]

section Run

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (ω : Seed E) (z : ℕ → ℝ)

theorem exists_not_trueAct (r : Fin 3) : ∃ n, ¬ trueAct P φ i ω z r n :=
  ⟨P.Nst (svLev P ω.1 ω.2.1 r), fun h => lt_irrefl _ h.1⟩

/-- The number of steps at which the run of class `r` reads: its first step without a read. -/
noncomputable def turnsN (r : Fin 3) : ℕ := by
  classical
  exact Nat.find (exists_not_trueAct P φ i ω z r)

theorem trueAct_iff (r : Fin 3) (n : ℕ) : trueAct P φ i ω z r n ↔ n < turnsN P φ i ω z r := by
  classical
  unfold turnsN
  constructor
  · intro h
    by_contra hle
    exact trueAct_mono P φ i ω z (Nat.find_spec (exists_not_trueAct P φ i ω z r)) (not_lt.1 hle) h
  · intro h
    have := Nat.find_min (exists_not_trueAct P φ i ω z r) h
    exact not_not.1 this

theorem turnsN_le (r : Fin 3) : turnsN P φ i ω z r ≤ P.Nst (svLev P ω.1 ω.2.1 r) := by
  by_contra h
  exact lt_irrefl _ ((trueAct_iff P φ i ω z r _).2 (not_le.1 h)).1

/-- The number of steps of the schedule: the largest number of reads of a class. -/
noncomputable def haltN : ℕ := Finset.univ.sup (turnsN P φ i ω z)

theorem turnsN_le_haltN (r : Fin 3) : turnsN P φ i ω z r ≤ haltN P φ i ω z :=
  Finset.le_sup (f := turnsN P φ i ω z) (Finset.mem_univ r)

theorem haltN_le {M : ℕ} (hM : ∀ r, P.Nst (svLev P ω.1 ω.2.1 r) ≤ M) : haltN P φ i ω z ≤ M :=
  Finset.sup_le fun r _ => (turnsN_le P φ i ω z r).trans (hM r)

/-- The decoded history is in the halting set at the round `6 n_h`. -/
theorem halt_at :
    ((6 * haltN P φ i ω z, ((i, ω), trunc (6 * haltN P φ i ω z) (decHist P φ i ω z))) :
      HState (PSIn E F) (Seed E)) ∈ svHalt P := by
  rw [mem_svHalt_iff]
  refine ⟨by omega, fun r h => ?_⟩
  rw [show 6 * haltN P φ i ω z / 6 = haltN P φ i ω z by omega, trueAct_iff] at h
  exact absurd (turnsN_le_haltN P φ i ω z r) (not_le.2 h)

/-- ... and in no round before. -/
theorem not_halt_before :
    ∀ t < 6 * haltN P φ i ω z, ((t, ((i, ω), trunc t (decHist P φ i ω z))) : HState (PSIn E F) (Seed E)) ∉
      svHalt P := by
  intro t ht hmem
  rw [mem_svHalt_iff] at hmem
  have hlt : t / 6 < haltN P φ i ω z := by omega
  obtain ⟨r, -, hr⟩ := Finset.lt_sup_iff.1 hlt
  exact hmem.2 r ((trueAct_iff P φ i ω z r _).2 hr)

/-- A run that does not read at step `n` has at step `n` capped at its length the state at its length. -/
theorem trueX_min_of_not (r : Fin 3) {n : ℕ} (h : ¬ trueAct P φ i ω z r n) :
    trueX P φ i ω z r (min n (P.Nst (svLev P ω.1 ω.2.1 r))) =
      trueX P φ i ω z r (P.Nst (svLev P ω.1 ω.2.1 r)) := by
  rcases le_or_gt (P.Nst (svLev P ω.1 ω.2.1 r)) n with hn | hn
  · rw [min_eq_right hn]
  · rw [min_eq_left hn.le]
    have hd : ¬ svAlive P i (trueX P φ i ω z r n) := fun ha => h ⟨hn, ha⟩
    exact (psState_frozen P φ i _ _ hd _ hn.le).symm

theorem svLev_eq_psLev {J : ℕ} (hJ : J ≤ P.j1) (u r : Fin 3) : svLev P J u r = psLev P J u r := by
  rw [svLev, min_eq_left hJ]

theorem psLev_self (J : ℕ) (u : Fin 3) : psLev P J u u = P.j0 := by
  simp [psLev]

theorem psLev_one (J : ℕ) (u : Fin 3) : psLev P J u (u + 1) = J := by
  have : u + 1 ≠ u := by fin_cases u <;> decide
  simp [psLev, this]

theorem psLev_two (J : ℕ) (u : Fin 3) : psLev P J u (u + 2) = J - 1 := by
  have h1 : u + 2 ≠ u := by fin_cases u <;> decide
  have h2 : u + 2 ≠ u + 1 := by fin_cases u <;> decide
  simp [psLev, h1, h2]

/-- The output of a replayed run at the halting step is the output of the run at its length. -/
theorem svRunOut_final (r : Fin 3) :
    svRunOut P i ω (trunc (6 * haltN P φ i ω z) (decHist P φ i ω z)) r (haltN P φ i ω z) =
      psRunOut P φ i (svLev P ω.1 ω.2.1 r) (psClassIn r ω.2.2 z) := by
  have hnot : ¬ trueAct P φ i ω z r (haltN P φ i ω z) := by
    rw [trueAct_iff]
    exact not_lt.2 (turnsN_le_haltN P φ i ω z r)
  unfold svRunOut
  rw [svX_trunc P i ω _ r le_rfl, svX_decHist, trueX_min_of_not P φ i ω z r hnot]
  rfl

/-- The output at the halting round is the decoded output. -/
theorem svOut_final (hJ : ω.1 ≤ P.j1) :
    svOut P ((6 * haltN P φ i ω z, ((i, ω), trunc (6 * haltN P φ i ω z) (decHist P φ i ω z))) :
      HState (PSIn E F) (Seed E)) = psHat P φ i (ω, z) := by
  unfold svOut psHat
  dsimp only
  rw [show 6 * haltN P φ i ω z / 6 = haltN P φ i ω z by omega, svRunOut_final, svRunOut_final, svRunOut_final,
    svLev_eq_psLev P hJ, svLev_eq_psLev P hJ, svLev_eq_psLev P hJ, psLev_self, psLev_one, psLev_two]

/-- The number of steps at which a run is alive, below its length, is its number of reads. -/
theorem psTurns_eq (hJ : ω.1 ≤ P.j1) (r : Fin 3) :
    psTurns P φ i ω.1 ω.2.1 r ω.2.2 z = (turnsN P φ i ω z r : ℝ) := by
  unfold psTurns
  rw [← svLev_eq_psLev P hJ]
  rw [sum_range_of_ite_lt (turnsN_le P φ i ω z r) _ (fun _ => (1 : ℝ)) fun n hn => ?_]
  · simp
  · show sadLive _ _ _ _ _ (trueX P φ i ω z r n) = _
    by_cases ha : svAlive P i (trueX P φ i ω z r n)
    · rw [(sadLive_eq_one_iff P i _).2 ha, ite_eq_left ((trueAct_iff P φ i ω z r n).1 ⟨hn, ha⟩)]
    · rw [sadLive_eq_zero_of_not P i _ ha,
        ite_eq_right fun h => ha ((trueAct_iff P φ i ω z r n).2 h).2]

/-- The reads of a run, billed by `b`. -/
noncomputable def readBill (b : E → ℝ≥0∞) (r : Fin 3) (n : ℕ) : ℝ≥0∞ :=
  b (svPt P (trueX P φ i ω z r n) (ω.2.2 (3 * n + r)) 0) + b (svPt P (trueX P φ i ω z r n) (ω.2.2 (3 * n + r)) 1)

theorem psRunBill_eq (hJ : ω.1 ≤ P.j1) (b : E → ℝ≥0∞) (r : Fin 3) :
    psRunBill P φ b i (psLev P ω.1 ω.2.1 r) (psClassIn r ω.2.2 z) =
      ∑ n ∈ Finset.range (turnsN P φ i ω z r), readBill P φ i ω z b r n := by
  unfold psRunBill
  rw [← svLev_eq_psLev P hJ]
  refine sum_range_of_ite_lt (turnsN_le P φ i ω z r) _ _ fun n hn => ?_
  have hl : psLive P φ i (svLev P ω.1 ω.2.1 r) (psClassIn r ω.2.2 z) n =
      sadLive (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.lam P.σ P.Δ0 (trueX P φ i ω z r n) := rfl
  rw [hl]
  by_cases ha : svAlive P i (trueX P φ i ω z r n)
  · rw [(sadLive_eq_one_iff P i _).2 ha, ite_eq_left ((trueAct_iff P φ i ω z r n).1 ⟨hn, ha⟩),
      ENNReal.ofReal_one, one_mul]
    simp only [readBill, svPt, trueX, psClassIn, ite_true, one_ne_zero, ite_false]
  · rw [sadLive_eq_zero_of_not P i _ ha, ite_eq_right fun h => ha ((trueAct_iff P φ i ω z r n).2 h).2,
      ENNReal.ofReal_zero, zero_mul]

/-- The bill of the plays before the halting round is the decoded bill. -/
theorem bill_final (hJ : ω.1 ≤ P.j1) (b : E → ℝ≥0∞) :
    ∑ t ∈ Finset.range (6 * haltN P φ i ω z), b (svPlay P t ((i, ω), trunc t (decHist P φ i ω z))) =
      psBillHat P φ b i (ω, z) := by
  simp_rw [svPlay_trunc_decHist]
  rw [sum_range_six_mul]
  have hslot : ∀ n (r : Fin 3), b (decPlay P φ i ω z (6 * n + 2 * r)) + b (decPlay P φ i ω z (6 * n + 2 * r + 1)) =
      if n < turnsN P φ i ω z r then readBill P φ i ω z b r n else b 0 + b 0 := by
    intro n r
    have h0 := decPlay_slot P φ i ω z n r (ph := 0) (by norm_num)
    have h1 := decPlay_slot P φ i ω z n r (ph := 1) (by norm_num)
    rw [add_zero] at h0
    rw [h0, h1]
    by_cases h : trueAct P φ i ω z r n
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left ((trueAct_iff P φ i ω z r n).1 h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right fun h' => h ((trueAct_iff P φ i ω z r n).2 h')]
  simp_rw [hslot]
  rw [sum_slots_ite _ _ (turnsN_le_haltN P φ i ω z)]
  unfold psBillHat
  dsimp only
  simp_rw [psRunBill_eq P φ i ω z hJ b, psTurns_eq P φ i ω z hJ]
  congr 1
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 => (turnsN P φ i ω z r : ℝ)) =
      (haltN P φ i ω z : ℝ) := by
    refine le_antisymm (Finset.sup'_le _ _ fun r _ => by exact_mod_cast turnsN_le_haltN P φ i ω z r) ?_
    obtain ⟨r0, -, hr0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (turnsN P φ i ω z)
    unfold haltN
    rw [hr0]
    exact Finset.le_sup' (fun r : Fin 3 => (turnsN P φ i ω z r : ℝ)) (Finset.mem_univ r0)
  rw [hsup]
  have hreal : 6 * (haltN P φ i ω z : ℝ) - 2 * ∑ r : Fin 3, (turnsN P φ i ω z r : ℝ) =
      ((∑ r : Fin 3, 2 * (haltN P φ i ω z - turnsN P φ i ω z r) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (turnsN_le_haltN P φ i ω z _)]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    ring
  rw [hreal, ENNReal.ofReal_natCast, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [nsmul_eq_mul]
  push_cast
  ring

end Run

end BcoDim.Persp.MachineAux
