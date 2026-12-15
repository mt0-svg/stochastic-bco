/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.LoopDefs
public import BcoDim.Lib.Bandit.N3.Calculus

/-!
# Potentials through the loop's machine

The loop `loopM` (LoopDefs.lean) is the start `initS`, the stages `stageM` one after the other (`stagesM`, a `seqM`),
then the output map. A family of potentials `Ψ j` on the states such that from every state, under every noise of the
class N3, the bill of a stage plus the mean of `Ψ (j + 1)` after it is at most `Ψ j` bounds the loop's bill plus the
mean of `Ψ N` at the end (`loopM_pot_le`). Inside a stage, call by call: the stage's call (`stageQ_pot`), the solve's
call when the stage did not abort (`solveQ_pot_live`), skipped after the stage's abort (`solveQ_pot_dead`), chained by
`liveM_pot_le`; the stage skipped after an abort or after stage `N` (`stageM_pot_skip`). The potentials need not be
measurable (BcoDim/Lib/Bandit/N3/PotC.lean).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.PRun

variable {Θ E X : Type} [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [Inhabited X] (P : PSParams) (St : Machine X E E)
  (Sv : Machine X (Θ × (E × E)) E) {ℓ : X → ℝ} {b : X → ℝ≥0∞}

/-- The mean of any function under a Dirac mass is at most its value there (the function need not be measurable). -/
lemma lintegral_dirac_le'' {α : Type} [MeasurableSpace α] (f : α → ℝ≥0∞) (a : α) :
    ∫⁻ x, f x ∂(Measure.dirac a) ≤ f a := by
  obtain ⟨g, hg, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq (Measure.dirac a) f
  rw [hgeq, lintegral_dirac' a hg]
  exact hgle a

omit [FiniteDimensional ℝ E] [BorelSpace E] [Inhabited X] in
/-- A bill that is zero everywhere gives a zero expected bill. -/
lemma ecostN_zero_bill' {ι α : Type} [MeasurableSpace ι] [MeasurableSpace α] (Mc : Machine X ι α) (N : NoiseSeq)
    (i : ι) : Mc.ecostN N ℓ (fun _ => 0) i = 0 := by
  simp [Machine.ecostN, Machine.cost]

/-- After the stage's abort the solve is skipped: no bill, the state kept. -/
theorem solveQ_pot_dead (hℓ : Measurable ℓ) (hb : Measurable b) (Ψ : PState Θ E → ℝ≥0∞) (N : NoiseSeq)
    {s : PState Θ E} (hs : sdead s = true) :
    (solveQ P Sv).ecostN N ℓ b s + ∫⁻ s', Ψ s' ∂((solveQ P Sv).olawN N ℓ s) ≤ Ψ s := by
  have hs' : s ∈ {s : PState Θ E | sdead s = true} := hs
  rw [solveQ, BcoDim.Count.ecostN_condM_of_mem _ _ measurableSet_dead hℓ hb N hs',
    BcoDim.Count.olawN_condM_of_mem _ _ measurableSet_dead hℓ N hs', Machine.ecostN_pure, Machine.olawN_pure,
    zero_add]
  exact lintegral_dirac_le'' _ _

/-- A live solve: the bill of the call at the solve's input plus the mean of the potential after the step. -/
theorem solveQ_pot_live (hℓ : Measurable ℓ) (hb : Measurable b) (Ψ : PState Θ E → ℝ≥0∞) (N : NoiseSeq)
    {s : PState Θ E} (hs : sdead s = false) :
    (solveQ P Sv).ecostN N ℓ b s + ∫⁻ s', Ψ s' ∂((solveQ P Sv).olawN N ℓ s) ≤
      Sv.ecostN N ℓ b (solveIn s) + ∫⁻ w, Ψ (stepUpd P (s, w)) ∂(Sv.olawN N ℓ (solveIn s)) := by
  have hs' : s ∉ {s : PState Θ E | sdead s = true} := by simp [hs]
  rw [solveQ, BcoDim.Count.ecostN_condM_of_not_mem _ _ measurableSet_dead hℓ hb N hs',
    BcoDim.Count.olawN_condM_of_not_mem _ _ measurableSet_dead hℓ N hs']
  exact Machine.ecostN_add_lintegral_queryStep_le hℓ hb Sv measurable_solveIn (measurable_stepUpd P) N s

/-- The stage's call: its bill at the centre plus the mean of the potential after `setA`. -/
theorem stageQ_pot (hℓ : Measurable ℓ) (hb : Measurable b) (Ψ : PState Θ E → ℝ≥0∞) (N : NoiseSeq)
    (s : PState Θ E) :
    (stageQ P St).ecostN N ℓ b s + ∫⁻ s', Ψ s' ∂((stageQ P St).olawN N ℓ s) ≤
      St.ecostN N ℓ b (cen P s) + ∫⁻ a, Ψ (setA P (s, a)) ∂(St.olawN N ℓ (cen P s)) :=
  Machine.ecostN_add_lintegral_queryStep_le hℓ hb St (measurable_cen P) (measurable_setA P) N s

/-- A live stage through an intermediate potential: if `Ψ₁` bounds the solve's bill plus the mean of `Ψ'` after it,
from every state under every noise of the class, then the live stage's bill plus the mean of `Ψ'` is at most the
stage's bill at the centre plus the mean of `Ψ₁` after `setA`. -/
theorem liveM_pot_le (hℓ : Measurable ℓ) (hb : Measurable b) {Ψ₁ Ψ' : PState Θ E → ℝ≥0∞}
    (h₁ : ∀ N' ∈ noiseN3, ∀ t, (solveQ P Sv).ecostN N' ℓ b t + ∫⁻ s', Ψ' s' ∂((solveQ P Sv).olawN N' ℓ t) ≤ Ψ₁ t)
    {N : NoiseSeq} (hN : N ∈ noiseN3) (s : PState Θ E) :
    (liveM P St Sv).ecostN N ℓ b s + ∫⁻ s', Ψ' s' ∂((liveM P St Sv).olawN N ℓ s) ≤
      St.ecostN N ℓ b (cen P s) + ∫⁻ a, Ψ₁ (setA P (s, a)) ∂(St.olawN N ℓ (cen P s)) :=
  (Machine.ecostN_add_lintegral_andThen_le shiftClosed_noiseN3 hℓ hb (stageQ P St) (solveQ P Sv) s h₁ hN).trans
    (stageQ_pot P St hℓ hb Ψ₁ N s)

/-- A stage skipped (after an abort, or after stage `N`): no bill, the state kept. -/
theorem stageM_pot_skip (hℓ : Measurable ℓ) (hb : Measurable b) (Ψ : PState Θ E → ℝ≥0∞) (N : NoiseSeq)
    {s : PState Θ E} (hs : sdead s = true ∨ P.N ≤ sk s) :
    (stageM P St Sv).ecostN N ℓ b s + ∫⁻ s', Ψ s' ∂((stageM P St Sv).olawN N ℓ s) ≤ Ψ s := by
  have hs' : s ∈ {s : PState Θ E | sdead s = true ∨ P.N ≤ sk s} := hs
  rw [stageM, BcoDim.Count.ecostN_condM_of_mem _ _ (measurableSet_skip P) hℓ hb N hs',
    BcoDim.Count.olawN_condM_of_mem _ _ (measurableSet_skip P) hℓ N hs', Machine.ecostN_pure, Machine.olawN_pure,
    zero_add]
  exact lintegral_dirac_le'' _ _

/-- A stage that runs is the live stage. -/
theorem stageM_pot_live (hℓ : Measurable ℓ) (hb : Measurable b) (Ψ : PState Θ E → ℝ≥0∞) (N : NoiseSeq)
    {s : PState Θ E} (hs : ¬ (sdead s = true ∨ P.N ≤ sk s)) :
    (stageM P St Sv).ecostN N ℓ b s + ∫⁻ s', Ψ s' ∂((stageM P St Sv).olawN N ℓ s) =
      (liveM P St Sv).ecostN N ℓ b s + ∫⁻ s', Ψ s' ∂((liveM P St Sv).olawN N ℓ s) := by
  have hs' : s ∉ {s : PState Θ E | sdead s = true ∨ P.N ≤ sk s} := hs
  rw [stageM, BcoDim.Count.ecostN_condM_of_not_mem _ _ (measurableSet_skip P) hℓ hb N hs',
    BcoDim.Count.olawN_condM_of_not_mem _ _ (measurableSet_skip P) hℓ N hs']

/-- The output law of the loop is the image of the law of the state after the `N` stages. -/
lemma olawN_loopM (hℓ : Measurable ℓ) (N : NoiseSeq) (q : Θ × E) :
    (loopM P St Sv).olawN N ℓ q = ((stagesM P St Sv P.N).olawN N ℓ (initS q)).map outS := by
  ext A hA
  rw [loopM, Machine.olawN_pure_andThen hℓ measurable_initS _ q hA,
    Machine.olawN_andThen_pure hℓ _ measurable_outS _ hA, Measure.map_apply measurable_outS hA]

/-- The loop by potentials: if from every state, under every noise of the class, the bill of stage `j < N` plus the
mean of `Ψ (j + 1)` after it is at most `Ψ j`, then the loop's bill plus the mean of `Ψ N` at the state after the
`N` stages is at most `Ψ 0` at the start. -/
theorem loopM_pot_le (hℓ : Measurable ℓ) (hb : Measurable b) {Ψ : ℕ → PState Θ E → ℝ≥0∞}
    (hΨ : ∀ j < P.N, ∀ N' ∈ noiseN3, ∀ s, (stageM P St Sv).ecostN N' ℓ b s +
      ∫⁻ s', Ψ (j + 1) s' ∂((stageM P St Sv).olawN N' ℓ s) ≤ Ψ j s)
    {N : NoiseSeq} (hN : N ∈ noiseN3) (q : Θ × E) :
    (loopM P St Sv).ecostN N ℓ b q + ∫⁻ s, Ψ P.N s ∂((stagesM P St Sv P.N).olawN N ℓ (initS q)) ≤
      Ψ 0 (initS q) := by
  rw [loopM, Machine.ecostN_pure_andThen hℓ hb, Machine.ecostN_andThen_pure hℓ hb]
  have h := Machine.seqM_pot_le shiftClosed_noiseN3 hℓ hb (fun _ => stageM P St Sv) (Ψ := Ψ) 0 hN
    (initS q) P.N fun j _ hj N' hN' s => hΨ j (by omega) N' hN' s
  simp only [zero_add] at h
  have h0 : (Machine.seqM (fun _ => stageM P St Sv) 0).ecostN N ℓ b (initS q) +
      ∫⁻ s, Ψ 0 s ∂((Machine.seqM (fun _ => stageM P St Sv) 0).olawN N ℓ (initS q)) ≤ Ψ 0 (initS q) := by
    rw [Machine.seqM, Machine.ecostN_pure, Machine.olawN_pure, zero_add]
    exact lintegral_dirac_le'' _ _
  exact h.trans h0

end BcoDim.PRun
