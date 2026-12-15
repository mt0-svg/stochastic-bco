/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.PRun.LoopPot
public import BcoDim.Field.PRun.Spec.Run
public import BcoDim.PRun.LoopInv
public import BcoDim.PRun.LoopPath

/-!
# A property kept by every update holds at the loop's end, against a random oracle (PATH at the output, `LoopPathSpecF`)

The field form of BcoDim/PRun/LoopPath.lean. A property of the states that holds at the start, is kept by the stage's
update for every answer from a live state before stage `N`, and by the solve's update for every answer from such a
state, holds at the state after the `N` stages off a null set (`stagesM_invF`), against the one oracle `O`. With the
bounds `InvB` (BcoDim/PRun/LoopInv.lean) it gives PATH (b) at the output, `‖ξ - ū‖ ≤ C_ξ K` on almost every path
(`loopPathF : LoopPathSpecF`).

The noise-free `topOff`, `topOff_of`, `topOff_of_not`, `sk_setA` (BcoDim/PRun/LoopPath.lean) and the invariant
`InvB` with its lemmas (BcoDim/PRun/LoopInv.lean) are used by name.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.PRun

variable {Θ E X : Type} [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [Inhabited X] {P : PSParams} {St : Machine X E E}
  {Sv : Machine X (Θ × (E × E)) E}

/-- A property kept by every update holds at the state after the `N` stages, off a null set, against the oracle `O`. -/
theorem stagesM_invF {I : PState Θ E → Prop}
    (hA : ∀ s a, I s → sdead s = false → sk s < P.N → I (setA P (s, a)))
    (hS : ∀ s v, I s → sdead s = false → sk s < P.N → I (stepUpd P (s, v)))
    {O : ROracle X} (s0 : PState Θ E) (h0 : I s0) :
    ∀ B : Set (PState Θ E), MeasurableSet B → (∀ s ∈ B, ¬ I s) → (stagesM P St Sv P.N).olawF O s0 B = 0 := by
  classical
  have hb : Measurable (fun _ : X => (0 : ℝ≥0∞)) := measurable_const
  set I1 : PState Θ E → Prop := fun s => I s ∧ (sdead s = false → sk s < P.N) with hI1
  have hstep : ∀ j < P.N, ∀ s, (stageM P St Sv).ecostF O (fun _ => 0) s +
      ∫⁻ s', (fun _ : ℕ => topOff I) (j + 1) s' ∂((stageM P St Sv).olawF O s) ≤
        (fun _ : ℕ => topOff I) j s := by
    intro j _ s
    show _ + ∫⁻ s', topOff I s' ∂_ ≤ topOff I s
    by_cases hs : I s
    swap
    · rw [topOff_of_not hs]; exact le_top
    by_cases hskip : sdead s = true ∨ P.N ≤ sk s
    · exact stageM_pot_skipF P St Sv hb _ O hskip
    rw [stageM_pot_liveF P St Sv hb _ O hskip]
    have hal : sdead s = false := by simpa using (not_or.1 hskip).1
    have hk : sk s < P.N := not_le.1 (not_or.1 hskip).2
    have h₁ : ∀ t, (solveQ P Sv).ecostF O (fun _ => 0) t +
        ∫⁻ s', topOff I s' ∂((solveQ P Sv).olawF O t) ≤ topOff I1 t := by
      intro t
      by_cases ht : I1 t
      swap
      · rw [topOff_of_not ht]; exact le_top
      rw [topOff_of ht]
      by_cases htd : sdead t = true
      · refine (solveQ_pot_deadF P Sv hb _ O htd).trans (le_of_eq ?_)
        exact topOff_of ht.1
      have hta : sdead t = false := by simpa using htd
      refine (solveQ_pot_liveF P Sv hb _ O hta).trans (le_of_eq ?_)
      rw [ecostF_zero_bill', zero_add]
      have : ∀ v, topOff I (stepUpd P (t, v)) = 0 := fun v => topOff_of (hS t v ht.1 hta (ht.2 hta))
      simp_rw [this, lintegral_zero]
    refine (liveM_pot_leF P St Sv hb h₁ s).trans (le_of_eq ?_)
    rw [ecostF_zero_bill', zero_add, topOff_of hs]
    have : ∀ a, topOff I1 (setA P (s, a)) = 0 := fun a =>
      topOff_of ⟨hA s a hs hal hk, fun _ => by rw [sk_setA]; exact hk⟩
    simp_rw [this, lintegral_zero]
  -- the potential at the start of the stages: `stagesM` from `s0` directly
  have hseq := Machine.seqM_pot_leF (O := O) hb (fun _ => stageM P St Sv) (Ψ := fun _ => topOff I) 0 s0 P.N
    fun j _ hj s => hstep j (by omega) s
  simp only [zero_add] at hseq
  have h0' : (Machine.seqM (fun _ => stageM P St Sv) 0).ecostF O (fun _ => 0) s0 +
      ∫⁻ s, topOff I s ∂((Machine.seqM (fun _ => stageM P St Sv) 0).olawF O s0) ≤ 0 := by
    rw [Machine.seqM, Machine.ecostF_pure, Machine.olawF_pure, zero_add, ← topOff_of h0]
    exact lintegral_dirac_le'' _ _
  have hfin : ∫⁻ s, topOff I s ∂((stagesM P St Sv P.N).olawF O s0) = 0 :=
    le_antisymm (le_add_self.trans (hseq.trans h0')) zero_le
  intro B hB hBI
  refine le_antisymm ?_ zero_le
  calc (stagesM P St Sv P.N).olawF O s0 B
      = ∫⁻ s, B.indicator 1 s ∂((stagesM P St Sv P.N).olawF O s0) := (lintegral_indicator_one hB).symm
    _ ≤ ∫⁻ s, topOff I s ∂((stagesM P St Sv P.N).olawF O s0) := by
        refine lintegral_mono fun s => ?_
        by_cases hs : s ∈ B
        · rw [topOff_of_not (hBI s hs)]; exact le_top
        · rw [Set.indicator_of_notMem hs]; exact zero_le
    _ = 0 := hfin

/-- PATH (b) at the output against a random oracle: the final iterate, frozen after an abort, lies within `C_ξ K` of `ū`
on almost every path. -/
theorem loopPathF : LoopPathSpecF := by
  intro P X Θ E _ _ _ _ _ _ _ _ hv St Sv θ O J gJ S ub xi0 hF
  rw [olawF_loopM P St Sv O (θ, xi0)]
  have hset : MeasurableSet {o : E × Bool | ¬ (‖o.1 - ub‖ ≤ P.Cxi * P.K)} :=
    (measurableSet_le ((measurable_fst.sub_const ub).norm) measurable_const).compl
  rw [ae_iff, Measure.map_apply measurable_outS hset]
  refine stagesM_invF (I := InvB P θ ub) (fun s a hs _ _ => invB_setA hs a)
    (fun s v hs _ hk => invB_stepUpd hv hF hs hk v) _ (invB_initS hv hF θ) _ (measurable_outS hset) ?_
  intro s hs hI
  exact hs (invB_xi_le hv hI)

end BcoDim.PRun
