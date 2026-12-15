/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Tele
public import BcoDim.Persp.Machine.Hist

/-!
# The interleaved schedule Theorem "The solve" read from a history

The machine of Theorem "The solve" keeps its history `H` (`histM`) and replays the three runs from it. Round `t` is read `t mod 2`
of slot `t / 2`, which belongs to the class `r = (t / 2) mod 3` (`rdCls`) as its step `n = t / 6`; the run of class `r`
at that step reads the direction `W (3n + r)` and the observations `H (6n + 2r)`, `H (6n + 2r + 1)`, that is its input
`psClassIn r W H n` with the observations in place of the noise.

* `svNext`: the transition of a run from the direction and the two observations, the read `psReadObs` at `w = p/z`;
  `psNext` is `svNext` at the observations `φ (R w ± W/2) + ζ±` (`psNext_eq_svNext`).
* `svLev`: the level of the class `r` at the level `J` clamped to `j₁` (so that every run fits in `6 N_{j₁}` plays).
* `svX`, `svAct`: the state of the run of class `r` replayed from `H` at its step `n` (capped at its length), and
  whether it reads at that step (before its length and alive); `svPlay`: the play of round `t`, `R w ± W/2` if the run
  of its slot reads, the frame point `0` otherwise; `svHalt`: the rounds `6n` at which no run reads at step `n`;
  `svOut`: `v_base + (v_fine - v_coarse)/π_J` from the three replayed runs.
* Against the oracle `φ` and the noise `z`: `trueX`, `trueAct` (the runs on the inputs `psClassIn r W z`),
  `decPlay` (the schedule played by them) and `decHist` (its observations `φ (decPlay t) + z t`). The replay from
  `decHist` is the true run (`iChain_decHist`), the replay from its truncation at `t` sees only the steps before
  `t` (`svX_trunc`), so the play of the machine is `decPlay` (`svPlay_trunc_decHist`) and `decHist` is its own history
  (`decHist_eq`).

Junk values: `x.2.1⁻¹ • x.1` is read at `z ≥ λ > 0` on the runs; off the cone it is a measurable junk point.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp.MachineAux

/-- The seed of the solve: the level `J`, the shift `u` and the directions `W`. -/
abbrev Seed (E : Type) : Type := ℕ × Fin 3 × (ℕ → E)

/-- The chain driven by the inputs `ξ` sees only its inputs before step `n`. -/
theorem iChain_congr_lt {S Ξ : Type*} (G : S → Ξ → S) (x : S) {ξ ξ' : ℕ → Ξ} :
    ∀ n, (∀ m < n, ξ m = ξ' m) → iChain G x ξ n = iChain G x ξ' n
  | 0, _ => rfl
  | n + 1, h => by
    show G (iChain G x ξ n) (ξ n) = G (iChain G x ξ' n) (ξ' n)
    rw [iChain_congr_lt G x n fun m hm => h m (by omega), h n (by omega)]

/-- The class of round `t`: its slot `t / 2` modulo `3`. -/
def rdCls (t : ℕ) : Fin 3 := ⟨t / 2 % 3, Nat.mod_lt _ (by norm_num)⟩

theorem rdCls_slot (n : ℕ) (r : Fin 3) {ph : ℕ} (hph : ph < 2) : rdCls (6 * n + 2 * r + ph) = r := by
  have := r.isLt
  exact Fin.ext (by simp only [rdCls]; omega)

theorem div_six_slot (n : ℕ) (r : Fin 3) {ph : ℕ} (hph : ph < 2) : (6 * n + 2 * r + ph) / 6 = n := by
  have := r.isLt
  omega

theorem mod_two_slot (n : ℕ) (r : Fin 3) {ph : ℕ} (hph : ph < 2) : (6 * n + 2 * r + ph) % 2 = ph := by
  omega

theorem slot_decomp (t : ℕ) : t = 6 * (t / 6) + 2 * (rdCls t : ℕ) + t % 2 := by
  simp only [rdCls]
  omega

section Defs

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A state of a run is alive: within `3Δ₀` of the start in the metric. -/
def svAlive (P : PSParams) (i : PSIn E F) (x : E × ℝ × ℝ) : Prop :=
  sadNormSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ (x - sadStart P.lam) ≤ (3 * P.Δ0) ^ 2

/-- The read of a run at the state `x` from the direction and the two observations `η = (W, Y₊, Y₋)`. -/
noncomputable def svEst (P : PSParams) (i : PSIn E F) (x : E × ℝ × ℝ) (η : E × ℝ × ℝ) : ℝ × E :=
  psReadObs P i.2.2.1 i.2.2.2.2 (x.2.1⁻¹ • x.1) η.1 η.2.1 η.2.2

/-- One transition of the run at level `j` from the direction and the two observations. -/
noncomputable def svNext (P : PSParams) (i : PSIn E F) (j : ℕ) (x η : E × ℝ × ℝ) : E × ℝ × ℝ :=
  sadNext (Submodule.span ℝ {i.2.2.2.2}) (psProj P i) (svEst P i) P.pen (psDP P) P.B P.b P.ρ P.ω P.lam P.σ
    (P.η j) P.Δ0 i.2.2.2.1 x η

/-- The point of the read `ph` of a step (`R w + W/2` for `ph = 0`, `R w - W/2` otherwise) at the state `x`. -/
noncomputable def svPt (P : PSParams) (x : E × ℝ × ℝ) (W : E) (ph : ℕ) : E :=
  if ph = 0 then P.R • (x.2.1⁻¹ • x.1) + (1 / 2 : ℝ) • W else P.R • (x.2.1⁻¹ • x.1) - (1 / 2 : ℝ) • W

/-- The level of the run of class `r` under the shift `u`, at the level `J` clamped to `j₁`. -/
noncomputable def svLev (P : PSParams) (J : ℕ) (u r : Fin 3) : ℕ := psLev P (min J P.j1) u r

/-- The state of the run of class `r` at its step `n`, capped at its length, replayed from the history `H`. -/
noncomputable def svX (P : PSParams) (i : PSIn E F) (ω : Seed E) (H : ℕ → ℝ) (r : Fin 3) (n : ℕ) :
    E × ℝ × ℝ :=
  iChain (svNext P i (svLev P ω.1 ω.2.1 r)) (sadStart P.lam) (psClassIn r ω.2.2 H)
    (min n (P.Nst (svLev P ω.1 ω.2.1 r)))

/-- The run of class `r` reads at its step `n`: the step is before its length and the run is alive. -/
def svAct (P : PSParams) (i : PSIn E F) (ω : Seed E) (H : ℕ → ℝ) (r : Fin 3) (n : ℕ) : Prop :=
  n < P.Nst (svLev P ω.1 ω.2.1 r) ∧ svAlive P i (svX P i ω H r n)

/-- The play of round `t` from the input, the seed and the history. -/
noncomputable def svPlay (P : PSParams) (t : ℕ) (p : (PSIn E F × Seed E) × (ℕ → ℝ)) : E := by
  classical
  exact if svAct P p.1.1 p.1.2 p.2 (rdCls t) (t / 6) then
    svPt P (svX P p.1.1 p.1.2 p.2 (rdCls t) (t / 6)) (p.1.2.2.2 (3 * (t / 6) + rdCls t)) (t % 2) else 0

/-- The halting set: the rounds `6n` at which no run reads at its step `n`. -/
def svHalt (P : PSParams) : Set (HState (PSIn E F) (Seed E)) :=
  {s | s.1 % 6 = 0 ∧ ∀ r, ¬ svAct P s.2.1.1 s.2.1.2 s.2.2 r (s.1 / 6)}

/-- The output of the run of class `r` replayed from `H` at its step `n`. -/
noncomputable def svRunOut (P : PSParams) (i : PSIn E F) (ω : Seed E) (H : ℕ → ℝ) (r : Fin 3) (n : ℕ) : E :=
  sadOut (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.lam P.σ P.Δ0 i.2.2.2.1 (svX P i ω H r n)

/-- The output of the machine: `v_base + (v_fine - v_coarse)/π_J` from the runs replayed at the step `t / 6`. -/
noncomputable def svOut (P : PSParams) (s : HState (PSIn E F) (Seed E)) : E :=
  svRunOut P s.2.1.1 s.2.1.2 s.2.2 s.2.1.2.2.1 (s.1 / 6) +
    (P.πJ s.2.1.2.1)⁻¹ • (svRunOut P s.2.1.1 s.2.1.2 s.2.2 (s.2.1.2.2.1 + 1) (s.1 / 6) -
      svRunOut P s.2.1.1 s.2.1.2 s.2.2 (s.2.1.2.2.1 + 2) (s.1 / 6))

/-! ### The runs against the oracle and the noise -/

/-- The state of the run of class `r` at step `n` on the inputs `psClassIn r W z`. -/
noncomputable def trueX (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (ω : Seed E) (z : ℕ → ℝ) (r : Fin 3) (n : ℕ) :
    E × ℝ × ℝ :=
  psState P φ i (svLev P ω.1 ω.2.1 r) (psClassIn r ω.2.2 z) n

/-- The run of class `r` reads at its step `n` on the inputs `psClassIn r W z`. -/
def trueAct (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (ω : Seed E) (z : ℕ → ℝ) (r : Fin 3) (n : ℕ) : Prop :=
  n < P.Nst (svLev P ω.1 ω.2.1 r) ∧ svAlive P i (trueX P φ i ω z r n)

/-- The play of round `t` of the schedule of the runs on the inputs `psClassIn r W z`. -/
noncomputable def decPlay (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (ω : Seed E) (z : ℕ → ℝ) (t : ℕ) : E := by
  classical
  exact if trueAct P φ i ω z (rdCls t) (t / 6) then
    svPt P (trueX P φ i ω z (rdCls t) (t / 6)) (ω.2.2 (3 * (t / 6) + rdCls t)) (t % 2) else 0

/-- The observations of that schedule. -/
noncomputable def decHist (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (ω : Seed E) (z : ℕ → ℝ) (t : ℕ) : ℝ :=
  φ (decPlay P φ i ω z t) + z t

end Defs

section Lemmas

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (ω : Seed E) (z : ℕ → ℝ)

/-- A transition of a run is the transition from the observations `φ (R w ± W/2) + ζ±`. -/
theorem psNext_eq_svNext (j : ℕ) (x ξ : E × ℝ × ℝ) :
    psNext P φ i j x ξ =
      svNext P i j x (ξ.1, φ (svPt P x ξ.1 0) + ξ.2.1, φ (svPt P x ξ.1 1) + ξ.2.2) := by
  simp only [psNext, svNext, sadNext, psEst, svEst, psRead, svPt, ite_true, one_ne_zero, ite_false]

theorem svNext_of_not_alive (j : ℕ) {x : E × ℝ × ℝ} (hx : ¬ svAlive P i x) (η : E × ℝ × ℝ) :
    svNext P i j x η = x := by
  simp only [svNext, sadNext]
  exact ite_eq_right hx

theorem sadLive_eq_one_iff (x : E × ℝ × ℝ) :
    sadLive (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.lam P.σ P.Δ0 x = 1 ↔ svAlive P i x := by
  unfold sadLive svAlive
  split_ifs with h <;> simp [h]

theorem sadLive_eq_zero_of_not (x : E × ℝ × ℝ) (hx : ¬ svAlive P i x) :
    sadLive (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.lam P.σ P.Δ0 x = 0 := by
  unfold sadLive
  exact ite_eq_right hx

/-- A run that is not alive at step `n` is frozen from then on. -/
theorem psState_frozen (j : ℕ) (ξ : ℕ → E × ℝ × ℝ) {n : ℕ} (hn : ¬ svAlive P i (psState P φ i j ξ n)) :
    ∀ m, n ≤ m → psState P φ i j ξ m = psState P φ i j ξ n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    show psNext P φ i j (psState P φ i j ξ m) (ξ m) = _
    rw [ih, psNext_eq_svNext, svNext_of_not_alive P i j hn]

/-- A run that does not read at step `n` does not read at step `n + 1`. -/
theorem trueAct_succ {r : Fin 3} {n : ℕ} (h : ¬ trueAct P φ i ω z r n) : ¬ trueAct P φ i ω z r (n + 1) := by
  intro h1
  apply h
  refine ⟨by have := h1.1; omega, ?_⟩
  by_contra hd
  have := psState_frozen P φ i _ _ hd (n + 1) (by omega)
  exact hd (by have h2 := h1.2; unfold trueX at h2; rwa [this] at h2)

theorem trueAct_mono {r : Fin 3} {n m : ℕ} (h : ¬ trueAct P φ i ω z r n) (hm : n ≤ m) :
    ¬ trueAct P φ i ω z r m := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact trueAct_succ P φ i ω z ih

open Classical in
/-- The play of the read `ph` of the step `n` of the class `r`. -/
theorem decPlay_slot (n : ℕ) (r : Fin 3) {ph : ℕ} (hph : ph < 2) :
    decPlay P φ i ω z (6 * n + 2 * r + ph) =
      if trueAct P φ i ω z r n then svPt P (trueX P φ i ω z r n) (ω.2.2 (3 * n + r)) ph else 0 := by
  simp only [decPlay, rdCls_slot n r hph, div_six_slot n r hph, mod_two_slot n r hph]

/-- The run replayed from `decHist` is the run on the inputs `psClassIn r W z`, up to its length. -/
theorem iChain_decHist (r : Fin 3) :
    ∀ n ≤ P.Nst (svLev P ω.1 ω.2.1 r),
      iChain (svNext P i (svLev P ω.1 ω.2.1 r)) (sadStart P.lam) (psClassIn r ω.2.2 (decHist P φ i ω z)) n =
        trueX P φ i ω z r n
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := iChain_decHist r n (by omega)
    show svNext P i _ (iChain _ _ _ n) (psClassIn r ω.2.2 (decHist P φ i ω z) n) =
      psNext P φ i _ (trueX P φ i ω z r n) (psClassIn r ω.2.2 z n)
    rw [ih, psNext_eq_svNext]
    by_cases ha : svAlive P i (trueX P φ i ω z r n)
    · have hact : trueAct P φ i ω z r n := ⟨by omega, ha⟩
      have h0 := decPlay_slot P φ i ω z n r (ph := 0) (by norm_num)
      have h1 := decPlay_slot P φ i ω z n r (ph := 1) (by norm_num)
      rw [ite_eq_left hact, add_zero] at h0
      rw [ite_eq_left hact] at h1
      simp only [psClassIn, decHist, h0, h1]
    · rw [svNext_of_not_alive P i _ ha, svNext_of_not_alive P i _ ha]

/-- The replay from `decHist` at a step `n` is the true run at the step `n` capped at its length. -/
theorem svX_decHist (r : Fin 3) (n : ℕ) :
    svX P i ω (decHist P φ i ω z) r n = trueX P φ i ω z r (min n (P.Nst (svLev P ω.1 ω.2.1 r))) :=
  iChain_decHist P φ i ω z r _ (min_le_right _ _)

/-- The replay at step `n` sees only the history before round `6n`. -/
theorem svX_trunc (H : ℕ → ℝ) (r : Fin 3) {n t : ℕ} (ht : 6 * n ≤ t) :
    svX P i ω (trunc t H) r n = svX P i ω H r n := by
  unfold svX
  refine iChain_congr_lt _ _ _ fun m hm => ?_
  have hm' : m < n := lt_of_lt_of_le hm (min_le_left _ _)
  have := r.isLt
  simp only [psClassIn]
  rw [trunc_apply_of_lt (by omega), trunc_apply_of_lt (by omega)]

/-- At its step `n`, the replay from the truncation at `t ≥ 6n` reads as the true run. -/
theorem svAct_trunc_decHist (r : Fin 3) {n t : ℕ} (ht : 6 * n ≤ t) :
    svAct P i ω (trunc t (decHist P φ i ω z)) r n ↔ trueAct P φ i ω z r n := by
  unfold svAct trueAct
  rw [svX_trunc P i ω _ r ht, svX_decHist]
  constructor
  · rintro ⟨h1, h2⟩
    rw [min_eq_left h1.le] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [min_eq_left h1.le]
    exact ⟨h1, h2⟩

/-- The play of the machine on the truncated `decHist` is `decPlay`. -/
theorem svPlay_trunc_decHist (t : ℕ) :
    svPlay P t ((i, ω), trunc t (decHist P φ i ω z)) = decPlay P φ i ω z t := by
  have ht : 6 * (t / 6) ≤ t := Nat.mul_div_le t 6
  have hA := svAct_trunc_decHist P φ i ω z (rdCls t) ht
  unfold svPlay decPlay
  dsimp only
  by_cases h : trueAct P φ i ω z (rdCls t) (t / 6)
  · rw [ite_eq_left (hA.2 h), ite_eq_left h, svX_trunc P i ω _ _ ht, svX_decHist, min_eq_left h.1.le]
  · rw [ite_eq_right (fun h' => h (hA.1 h')), ite_eq_right h]

/-- `decHist` is its own history: each observation is the oracle at the machine's play plus the noise. -/
theorem decHist_eq (t : ℕ) :
    decHist P φ i ω z t = φ (svPlay P t ((i, ω), trunc t (decHist P φ i ω z))) + z t := by
  rw [svPlay_trunc_decHist]
  rfl

/-- The truncated `decHist` at round `t` is in the halting set iff `t = 6n` and no run reads at step `n`. -/
theorem mem_svHalt_iff (t : ℕ) :
    ((t, ((i, ω), trunc t (decHist P φ i ω z))) : HState (PSIn E F) (Seed E)) ∈ svHalt P ↔
      t % 6 = 0 ∧ ∀ r, ¬ trueAct P φ i ω z r (t / 6) := by
  have ht : 6 * (t / 6) ≤ t := Nat.mul_div_le t 6
  show (t % 6 = 0 ∧ ∀ r, ¬ svAct P i ω (trunc t (decHist P φ i ω z)) r (t / 6)) ↔ _
  simp only [svAct_trunc_decHist P φ i ω z _ ht]

end Lemmas

end BcoDim.Persp.MachineAux
