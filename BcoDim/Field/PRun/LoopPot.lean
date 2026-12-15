/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.LoopPot
public import BcoDim.Field.Count.Cond
public import BcoDim.Lib.Bandit.Field.Calculus
public import BcoDim.Lib.Bandit.Field.PotC

/-!
# Potentials through the loop's machine, against a random oracle

The field form of BcoDim/PRun/LoopPot.lean. The loop `loopM` (LoopDefs.lean) and its stages, skips and solves are those of
the N3 file; the loop runs against one random oracle `O : ROracle X` (BcoDim/Lib/Bandit/Field/Run.lean) at every round: each
`ecostN N ℓ b` becomes `ecostF O b`, each `olawN N ℓ` becomes `olawF O`, and the measurability of the loss is dropped.
The bounds that the original asks for every noise of the class N3 are asked for `O` alone.

A family of potentials `Ψ j` on the states such that from every state the bill of a stage plus the mean of `Ψ (j + 1)`
after it is at most `Ψ j` bounds the loop's bill plus the mean of `Ψ N` at the end (`loopM_pot_leF`). Inside a stage,
call by call: the stage's call (`stageQ_potF`), the solve's call when the stage did not abort (`solveQ_pot_liveF`),
skipped after the stage's abort (`solveQ_pot_deadF`), chained by `liveM_pot_leF`; the stage skipped after an abort or
after stage `N` (`stageM_pot_skipF`). The potentials need not be measurable.

The noise-free `lintegral_dirac_le''` is used by name from BcoDim/PRun/LoopPot.lean.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.PRun

variable {Θ E X : Type} [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [Inhabited X] (P : PSParams) (St : Machine X E E)
  (Sv : Machine X (Θ × (E × E)) E) {b : X → ℝ≥0∞}

omit [FiniteDimensional ℝ E] [BorelSpace E] [Inhabited X] in
/-- A bill that is zero everywhere gives a zero expected bill, against the oracle `O`. -/
lemma ecostF_zero_bill' {ι α : Type} [MeasurableSpace ι] [MeasurableSpace α] (Mc : Machine X ι α) (O : ROracle X)
    (i : ι) : Mc.ecostF O (fun _ => 0) i = 0 := by
  simp [Machine.ecostF, Machine.costF_zero_bill]

/-- After the stage's abort the solve is skipped: no bill, the state kept. -/
theorem solveQ_pot_deadF (hb : Measurable b) (Ψ : PState Θ E → ℝ≥0∞) (O : ROracle X)
    {s : PState Θ E} (hs : sdead s = true) :
    (solveQ P Sv).ecostF O b s + ∫⁻ s', Ψ s' ∂((solveQ P Sv).olawF O s) ≤ Ψ s := by
  have hs' : s ∈ {s : PState Θ E | sdead s = true} := hs
  rw [solveQ, BcoDim.Count.ecostF_condM_of_mem _ _ measurableSet_dead hb O hs',
    BcoDim.Count.olawF_condM_of_mem _ _ measurableSet_dead O hs', Machine.ecostF_pure, Machine.olawF_pure,
    zero_add]
  exact lintegral_dirac_le'' _ _

/-- A live solve: the bill of the call at the solve's input plus the mean of the potential after the step. -/
theorem solveQ_pot_liveF (hb : Measurable b) (Ψ : PState Θ E → ℝ≥0∞) (O : ROracle X)
    {s : PState Θ E} (hs : sdead s = false) :
    (solveQ P Sv).ecostF O b s + ∫⁻ s', Ψ s' ∂((solveQ P Sv).olawF O s) ≤
      Sv.ecostF O b (solveIn s) + ∫⁻ w, Ψ (stepUpd P (s, w)) ∂(Sv.olawF O (solveIn s)) := by
  have hs' : s ∉ {s : PState Θ E | sdead s = true} := by simp [hs]
  rw [solveQ, BcoDim.Count.ecostF_condM_of_not_mem _ _ measurableSet_dead hb O hs',
    BcoDim.Count.olawF_condM_of_not_mem _ _ measurableSet_dead O hs']
  exact Machine.ecostF_add_lintegral_queryStep_le hb Sv measurable_solveIn (measurable_stepUpd P) s

/-- The stage's call: its bill at the centre plus the mean of the potential after `setA`. -/
theorem stageQ_potF (hb : Measurable b) (Ψ : PState Θ E → ℝ≥0∞) (O : ROracle X) (s : PState Θ E) :
    (stageQ P St).ecostF O b s + ∫⁻ s', Ψ s' ∂((stageQ P St).olawF O s) ≤
      St.ecostF O b (cen P s) + ∫⁻ a, Ψ (setA P (s, a)) ∂(St.olawF O (cen P s)) :=
  Machine.ecostF_add_lintegral_queryStep_le hb St (measurable_cen P) (measurable_setA P) s

/-- A live stage through an intermediate potential: if `Ψ₁` bounds the solve's bill plus the mean of `Ψ'` after it,
from every state, then the live stage's bill plus the mean of `Ψ'` is at most the stage's bill at the centre plus the
mean of `Ψ₁` after `setA`. -/
theorem liveM_pot_leF (hb : Measurable b) {O : ROracle X} {Ψ₁ Ψ' : PState Θ E → ℝ≥0∞}
    (h₁ : ∀ t, (solveQ P Sv).ecostF O b t + ∫⁻ s', Ψ' s' ∂((solveQ P Sv).olawF O t) ≤ Ψ₁ t)
    (s : PState Θ E) :
    (liveM P St Sv).ecostF O b s + ∫⁻ s', Ψ' s' ∂((liveM P St Sv).olawF O s) ≤
      St.ecostF O b (cen P s) + ∫⁻ a, Ψ₁ (setA P (s, a)) ∂(St.olawF O (cen P s)) :=
  (Machine.ecostF_add_lintegral_andThen_le hb (stageQ P St) (solveQ P Sv) s h₁).trans
    (stageQ_potF P St hb Ψ₁ O s)

/-- A stage skipped (after an abort, or after stage `N`): no bill, the state kept. -/
theorem stageM_pot_skipF (hb : Measurable b) (Ψ : PState Θ E → ℝ≥0∞) (O : ROracle X)
    {s : PState Θ E} (hs : sdead s = true ∨ P.N ≤ sk s) :
    (stageM P St Sv).ecostF O b s + ∫⁻ s', Ψ s' ∂((stageM P St Sv).olawF O s) ≤ Ψ s := by
  have hs' : s ∈ {s : PState Θ E | sdead s = true ∨ P.N ≤ sk s} := hs
  rw [stageM, BcoDim.Count.ecostF_condM_of_mem _ _ (measurableSet_skip P) hb O hs',
    BcoDim.Count.olawF_condM_of_mem _ _ (measurableSet_skip P) O hs', Machine.ecostF_pure, Machine.olawF_pure,
    zero_add]
  exact lintegral_dirac_le'' _ _

/-- A stage that runs is the live stage. -/
theorem stageM_pot_liveF (hb : Measurable b) (Ψ : PState Θ E → ℝ≥0∞) (O : ROracle X)
    {s : PState Θ E} (hs : ¬ (sdead s = true ∨ P.N ≤ sk s)) :
    (stageM P St Sv).ecostF O b s + ∫⁻ s', Ψ s' ∂((stageM P St Sv).olawF O s) =
      (liveM P St Sv).ecostF O b s + ∫⁻ s', Ψ s' ∂((liveM P St Sv).olawF O s) := by
  have hs' : s ∉ {s : PState Θ E | sdead s = true ∨ P.N ≤ sk s} := hs
  rw [stageM, BcoDim.Count.ecostF_condM_of_not_mem _ _ (measurableSet_skip P) hb O hs',
    BcoDim.Count.olawF_condM_of_not_mem _ _ (measurableSet_skip P) O hs']

/-- The output law of the loop is the image of the law of the state after the `N` stages, against the oracle `O`. -/
lemma olawF_loopM (O : ROracle X) (q : Θ × E) :
    (loopM P St Sv).olawF O q = ((stagesM P St Sv P.N).olawF O (initS q)).map outS := by
  ext A hA
  rw [loopM, Machine.olawF_pure_andThen measurable_initS _ q hA,
    Machine.olawF_andThen_pure _ measurable_outS _ hA, Measure.map_apply measurable_outS hA]

/-- The loop by potentials, against the oracle `O`: if from every state the bill of stage `j < N` plus the mean of
`Ψ (j + 1)` after it is at most `Ψ j`, then the loop's bill plus the mean of `Ψ N` at the state after the `N` stages is
at most `Ψ 0` at the start. -/
theorem loopM_pot_leF (hb : Measurable b) {O : ROracle X} {Ψ : ℕ → PState Θ E → ℝ≥0∞}
    (hΨ : ∀ j < P.N, ∀ s, (stageM P St Sv).ecostF O b s +
      ∫⁻ s', Ψ (j + 1) s' ∂((stageM P St Sv).olawF O s) ≤ Ψ j s)
    (q : Θ × E) :
    (loopM P St Sv).ecostF O b q + ∫⁻ s, Ψ P.N s ∂((stagesM P St Sv P.N).olawF O (initS q)) ≤
      Ψ 0 (initS q) := by
  rw [loopM, Machine.ecostF_pure_andThen hb, Machine.ecostF_andThen_pure hb]
  have h := Machine.seqM_pot_leF (O := O) hb (fun _ => stageM P St Sv) (Ψ := Ψ) 0 (initS q) P.N
    fun j _ hj s => hΨ j (by omega) s
  simp only [zero_add] at h
  have h0 : (Machine.seqM (fun _ => stageM P St Sv) 0).ecostF O b (initS q) +
      ∫⁻ s, Ψ 0 s ∂((Machine.seqM (fun _ => stageM P St Sv) 0).olawF O (initS q)) ≤ Ψ 0 (initS q) := by
    rw [Machine.seqM, Machine.ecostF_pure, Machine.olawF_pure, zero_add]
    exact lintegral_dirac_le'' _ _
  exact h.trans h0

end BcoDim.PRun
