/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.LoopPot
public import BcoDim.PRun.LoopInv

/-!
# A property kept by every update holds at the loop's end (PATH at the output, `LoopPathSpec`)

A property of the states that holds at the start, is kept by the stage's update for every answer from a live state
before stage `N`, and by the solve's update for every answer from such a state, holds at the state after the `N`
stages off a null set (`stagesM_inv`): the potential `0` on the property and `⊤` off it runs through the machine. With
the bounds `InvB` (LoopInv.lean) it gives PATH (b) at the output, `‖ξ - ū‖ ≤ C_ξ K` on almost every path
(`loopPath : LoopPathSpec`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.PRun

variable {Θ E X : Type} [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [Inhabited X] {P : PSParams} {St : Machine X E E}
  {Sv : Machine X (Θ × (E × E)) E} {ℓ : X → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Θ] [InnerProductSpace ℝ E] in
lemma sk_setA (s : PState Θ E) (a : E) : sk (setA P (s, a)) = sk s := by
  unfold setA; split_ifs <;> rfl

/-- The potential `0` on a property, `⊤` off it. -/
noncomputable def topOff (I : PState Θ E → Prop) (s : PState Θ E) : ℝ≥0∞ := by
  classical
  exact if I s then 0 else ⊤

omit [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
lemma topOff_of {I : PState Θ E → Prop} {s : PState Θ E} (h : I s) : topOff I s = 0 := by
  classical
  simp [topOff, h]

omit [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
lemma topOff_of_not {I : PState Θ E → Prop} {s : PState Θ E} (h : ¬ I s) : topOff I s = ⊤ := by
  classical
  simp [topOff, h]

/-- A property kept by every update holds at the state after the `N` stages, off a null set. -/
theorem stagesM_inv (hℓ : Measurable ℓ) {I : PState Θ E → Prop}
    (hA : ∀ s a, I s → sdead s = false → sk s < P.N → I (setA P (s, a)))
    (hS : ∀ s v, I s → sdead s = false → sk s < P.N → I (stepUpd P (s, v)))
    {N : NoiseSeq} (hN : N ∈ noiseN3) (s0 : PState Θ E) (h0 : I s0) :
    ∀ B : Set (PState Θ E), MeasurableSet B → (∀ s ∈ B, ¬ I s) → (stagesM P St Sv P.N).olawN N ℓ s0 B = 0 := by
  classical
  have hb : Measurable (fun _ : X => (0 : ℝ≥0∞)) := measurable_const
  set I1 : PState Θ E → Prop := fun s => I s ∧ (sdead s = false → sk s < P.N) with hI1
  have hstep : ∀ j < P.N, ∀ N' ∈ noiseN3, ∀ s, (stageM P St Sv).ecostN N' ℓ (fun _ => 0) s +
      ∫⁻ s', (fun _ : ℕ => topOff I) (j + 1) s' ∂((stageM P St Sv).olawN N' ℓ s) ≤
        (fun _ : ℕ => topOff I) j s := by
    intro j _ N' hN' s
    show _ + ∫⁻ s', topOff I s' ∂_ ≤ topOff I s
    by_cases hs : I s
    swap
    · rw [topOff_of_not hs]; exact le_top
    by_cases hskip : sdead s = true ∨ P.N ≤ sk s
    · exact stageM_pot_skip P St Sv hℓ hb _ N' hskip
    rw [stageM_pot_live P St Sv hℓ hb _ N' hskip]
    have hal : sdead s = false := by simpa using (not_or.1 hskip).1
    have hk : sk s < P.N := not_le.1 (not_or.1 hskip).2
    have h₁ : ∀ N'' ∈ noiseN3, ∀ t, (solveQ P Sv).ecostN N'' ℓ (fun _ => 0) t +
        ∫⁻ s', topOff I s' ∂((solveQ P Sv).olawN N'' ℓ t) ≤ topOff I1 t := by
      intro N'' _ t
      by_cases ht : I1 t
      swap
      · rw [topOff_of_not ht]; exact le_top
      rw [topOff_of ht]
      by_cases htd : sdead t = true
      · refine (solveQ_pot_dead P Sv hℓ hb _ N'' htd).trans (le_of_eq ?_)
        exact topOff_of ht.1
      have hta : sdead t = false := by simpa using htd
      refine (solveQ_pot_live P Sv hℓ hb _ N'' hta).trans (le_of_eq ?_)
      rw [ecostN_zero_bill', zero_add]
      have : ∀ v, topOff I (stepUpd P (t, v)) = 0 := fun v => topOff_of (hS t v ht.1 hta (ht.2 hta))
      simp_rw [this, lintegral_zero]
    refine (liveM_pot_le P St Sv hℓ hb h₁ hN' s).trans (le_of_eq ?_)
    rw [ecostN_zero_bill', zero_add, topOff_of hs]
    have : ∀ a, topOff I1 (setA P (s, a)) = 0 := fun a =>
      topOff_of ⟨hA s a hs hal hk, fun _ => by rw [sk_setA]; exact hk⟩
    simp_rw [this, lintegral_zero]
  -- the potential at the start of the stages: `stagesM` from `s0` directly
  have hseq := Machine.seqM_pot_le shiftClosed_noiseN3 hℓ hb (fun _ => stageM P St Sv)
    (Ψ := fun _ => topOff I) 0 hN s0 P.N fun j _ hj N' hN' s => hstep j (by omega) N' hN' s
  simp only [zero_add] at hseq
  have h0' : (Machine.seqM (fun _ => stageM P St Sv) 0).ecostN N ℓ (fun _ => 0) s0 +
      ∫⁻ s, topOff I s ∂((Machine.seqM (fun _ => stageM P St Sv) 0).olawN N ℓ s0) ≤ 0 := by
    rw [Machine.seqM, Machine.ecostN_pure, Machine.olawN_pure, zero_add, ← topOff_of h0]
    exact lintegral_dirac_le'' _ _
  have hfin : ∫⁻ s, topOff I s ∂((stagesM P St Sv P.N).olawN N ℓ s0) = 0 :=
    le_antisymm (le_add_self.trans (hseq.trans h0')) zero_le
  intro B hB hBI
  refine le_antisymm ?_ zero_le
  calc (stagesM P St Sv P.N).olawN N ℓ s0 B
      = ∫⁻ s, B.indicator 1 s ∂((stagesM P St Sv P.N).olawN N ℓ s0) := (lintegral_indicator_one hB).symm
    _ ≤ ∫⁻ s, topOff I s ∂((stagesM P St Sv P.N).olawN N ℓ s0) := by
        refine lintegral_mono fun s => ?_
        by_cases hs : s ∈ B
        · rw [topOff_of_not (hBI s hs)]; exact le_top
        · rw [Set.indicator_of_notMem hs]; exact zero_le
    _ = 0 := hfin

/-- PATH (b) at the output: the final iterate, frozen after an abort, lies within `C_ξ K` of `ū` on almost every
path. -/
theorem loopPath : LoopPathSpec := by
  intro P X Θ E _ _ _ _ _ _ _ _ hv St Sv θ ℓ J gJ S ub xi0 hℓ hF N hN
  rw [olawN_loopM P St Sv hℓ N (θ, xi0)]
  have hset : MeasurableSet {o : E × Bool | ¬ (‖o.1 - ub‖ ≤ P.Cxi * P.K)} :=
    (measurableSet_le ((measurable_fst.sub_const ub).norm) measurable_const).compl
  rw [ae_iff, Measure.map_apply measurable_outS hset]
  refine stagesM_inv hℓ (I := InvB P θ ub) (fun s a hs _ _ => invB_setA hs a)
    (fun s v hs _ hk => invB_stepUpd hv hF hs hk v) hN _ (invB_initS hv hF θ) _ (measurable_outS hset) ?_
  intro s hs hI
  exact hs (invB_xi_le hv hI)

end BcoDim.PRun
