/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.RunDefs

/-!
# The bill of the run through its machine: one stage at a time

The run `runM` (RunDefs.lean) is the start `init`, the stages `stageM` one after the other (`stagesM`, a `seqM`),
then the output map. Its expected bill under a noise sequence of the class N3 is bounded by potentials: a family
`Ψ j` on the states such that from every state, under every noise sequence of the class, the bill of stage `j` plus
the mean of `Ψ (j + 1)` after it is at most `Ψ j` (`runM_ecostN_le`). Inside a stage, the same holds call by call:
the tilt, the stage and the solve, each a query step with a deterministic update (`tiltQ_pot`, `stageQ_pot`,
`solveQ_pot_live`), the solve skipped after the stage's abort (`solveQ_pot_dead`), the stage skipped after an abort or
after stage `K` (`stageM_pot_skip`); `liveM_pot_le` chains the three calls through intermediate potentials. The
potentials need not be measurable (BcoDim/Lib/Bandit/N3/PotC.lean).
-/

public section

open MeasureTheory
open scoped ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count.Run

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (C : CountParams) (St : Machine E E E) (Tm : Machine E (E × Fam E) E)
  (Sv : Machine E (E × Fam E × E × E) E) {φ : E → ℝ} {b : E → ℝ≥0∞}

attribute [local instance] inhab

/-- The mean of any function under a Dirac mass is at most its value there (the function need not be measurable). -/
private lemma lintegral_dirac_le {α : Type} [MeasurableSpace α] (f : α → ℝ≥0∞) (a : α) :
    ∫⁻ x, f x ∂(Measure.dirac a) ≤ f a := by
  obtain ⟨g, hg, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq (Measure.dirac a) f
  rw [hgeq, lintegral_dirac' a hg]
  exact hgle a

/-- After the stage's abort the solve is skipped: no bill, the state kept. -/
theorem solveQ_pot_dead (hφ : Measurable φ) (hb : Measurable b) (Ψ : RS E → ℝ≥0∞) (N : NoiseSeq) {s : RS E}
    (hs : sdead s = true) :
    (solveQ C Sv).ecostN N φ b s + ∫⁻ s', Ψ s' ∂((solveQ C Sv).olawN N φ s) ≤ Ψ s := by
  have hs' : s ∈ {s : RS E | sdead s = true} := hs
  rw [solveQ, ecostN_condM_of_mem _ _ measurableSet_dead hφ hb N hs',
    olawN_condM_of_mem _ _ measurableSet_dead hφ N hs', Machine.ecostN_pure, Machine.olawN_pure, zero_add]
  exact lintegral_dirac_le _ _

/-- A live solve: the bill of the call at the solve's input plus the mean of the potential after the step. -/
theorem solveQ_pot_live (hφ : Measurable φ) (hb : Measurable b) (Ψ : RS E → ℝ≥0∞) (N : NoiseSeq) {s : RS E}
    (hs : sdead s = false) :
    (solveQ C Sv).ecostN N φ b s + ∫⁻ s', Ψ s' ∂((solveQ C Sv).olawN N φ s) ≤
      Sv.ecostN N φ b (solveIn s) + ∫⁻ w, Ψ (stepUpd C (s, w)) ∂(Sv.olawN N φ (solveIn s)) := by
  have hs' : s ∉ {s : RS E | sdead s = true} := by simp [hs]
  rw [solveQ, ecostN_condM_of_not_mem _ _ measurableSet_dead hφ hb N hs',
    olawN_condM_of_not_mem _ _ measurableSet_dead hφ N hs']
  exact Machine.ecostN_add_lintegral_queryStep_le hφ hb Sv measurable_solveIn (measurable_stepUpd C) N s

/-- The stage's call: its bill at the centre plus the mean of the potential after `setGh`. -/
theorem stageQ_pot (hφ : Measurable φ) (hb : Measurable b) (Ψ : RS E → ℝ≥0∞) (N : NoiseSeq) (s : RS E) :
    (stageQ C St).ecostN N φ b s + ∫⁻ s', Ψ s' ∂((stageQ C St).olawN N φ s) ≤
      St.ecostN N φ b (center C s) + ∫⁻ g, Ψ (setGh C (s, g)) ∂(St.olawN N φ (center C s)) :=
  Machine.ecostN_add_lintegral_queryStep_le hφ hb St (measurable_center C) (measurable_setGh C) N s

/-- The tilt's call: its bill at the tilt's input plus the mean of the potential after `setTilt`. -/
theorem tiltQ_pot (hφ : Measurable φ) (hb : Measurable b) (Ψ : RS E → ℝ≥0∞) (N : NoiseSeq) (s : RS E) :
    (tiltQ C Tm).ecostN N φ b s + ∫⁻ s', Ψ s' ∂((tiltQ C Tm).olawN N φ s) ≤
      Tm.ecostN N φ b (tiltIn s) + ∫⁻ c, Ψ (setTilt C (s, c)) ∂(Tm.olawN N φ (tiltIn s)) :=
  Machine.ecostN_add_lintegral_queryStep_le hφ hb Tm measurable_tiltIn (measurable_setTilt C) N s

/-- A live stage through intermediate potentials: if `Ψ₂` bounds the solve's bill plus the mean of `Ψ'` after it and
`Ψ₁` bounds the stage's call plus the mean of `Ψ₂` after it, from every state under every noise sequence of the
class, then the live stage's bill plus the mean of `Ψ'` is at most the tilt's bill plus the mean of `Ψ₁` after it. -/
theorem liveM_pot_le (hφ : Measurable φ) (hb : Measurable b) {Ψ₁ Ψ₂ Ψ' : RS E → ℝ≥0∞}
    (h₂ : ∀ N' ∈ noiseN3, ∀ t, (solveQ C Sv).ecostN N' φ b t + ∫⁻ s', Ψ' s' ∂((solveQ C Sv).olawN N' φ t) ≤ Ψ₂ t)
    (h₁ : ∀ N' ∈ noiseN3, ∀ t, St.ecostN N' φ b (center C t) +
      ∫⁻ g, Ψ₂ (setGh C (t, g)) ∂(St.olawN N' φ (center C t)) ≤ Ψ₁ t)
    {N : NoiseSeq} (hN : N ∈ noiseN3) (s : RS E) :
    (liveM C St Tm Sv).ecostN N φ b s + ∫⁻ s', Ψ' s' ∂((liveM C St Tm Sv).olawN N φ s) ≤
      Tm.ecostN N φ b (tiltIn s) + ∫⁻ c, Ψ₁ (setTilt C (s, c)) ∂(Tm.olawN N φ (tiltIn s)) := by
  have hin : ∀ N' ∈ noiseN3, ∀ t, (Machine.andThen (stageQ C St) (solveQ C Sv)).ecostN N' φ b t +
      ∫⁻ s', Ψ' s' ∂((Machine.andThen (stageQ C St) (solveQ C Sv)).olawN N' φ t) ≤ Ψ₁ t := fun N' hN' t =>
    (Machine.ecostN_add_lintegral_andThen_le shiftClosed_noiseN3 hφ hb (stageQ C St) (solveQ C Sv) t (h₂) hN').trans
      ((stageQ_pot C St hφ hb Ψ₂ N' t).trans (h₁ N' hN' t))
  exact (Machine.ecostN_add_lintegral_andThen_le shiftClosed_noiseN3 hφ hb (tiltQ C Tm) _ s hin hN).trans
    (tiltQ_pot C Tm hφ hb Ψ₁ N s)

/-- A stage skipped (after an abort, or after stage `K`): no bill, the state kept. -/
theorem stageM_pot_skip (hφ : Measurable φ) (hb : Measurable b) (Ψ : RS E → ℝ≥0∞) (N : NoiseSeq) {s : RS E}
    (hs : sdead s = true ∨ C.K ≤ sk s) :
    (stageM C St Tm Sv).ecostN N φ b s + ∫⁻ s', Ψ s' ∂((stageM C St Tm Sv).olawN N φ s) ≤ Ψ s := by
  have hs' : s ∈ {s : RS E | sdead s = true ∨ C.K ≤ sk s} := hs
  rw [stageM, ecostN_condM_of_mem _ _ (measurableSet_skip C) hφ hb N hs',
    olawN_condM_of_mem _ _ (measurableSet_skip C) hφ N hs', Machine.ecostN_pure, Machine.olawN_pure, zero_add]
  exact lintegral_dirac_le _ _

/-- A stage that runs is the live stage. -/
theorem stageM_pot_live (hφ : Measurable φ) (hb : Measurable b) (Ψ : RS E → ℝ≥0∞) (N : NoiseSeq) {s : RS E}
    (hs : ¬ (sdead s = true ∨ C.K ≤ sk s)) :
    (stageM C St Tm Sv).ecostN N φ b s + ∫⁻ s', Ψ s' ∂((stageM C St Tm Sv).olawN N φ s) =
      (liveM C St Tm Sv).ecostN N φ b s + ∫⁻ s', Ψ s' ∂((liveM C St Tm Sv).olawN N φ s) := by
  have hs' : s ∉ {s : RS E | sdead s = true ∨ C.K ≤ sk s} := hs
  rw [stageM, ecostN_condM_of_not_mem _ _ (measurableSet_skip C) hφ hb N hs',
    olawN_condM_of_not_mem _ _ (measurableSet_skip C) hφ N hs']

/-- The run's bill by potentials: if from every state, under every noise sequence of the class, the bill of stage
`j < K` plus the mean of `Ψ (j + 1)` after it is at most `Ψ j`, the run's expected bill from `(x₀, o)` is at most
`Ψ 0` at the start. -/
theorem runM_ecostN_le (hφ : Measurable φ) (hb : Measurable b) {Ψ : ℕ → RS E → ℝ≥0∞}
    (hΨ : ∀ j < C.K, ∀ N' ∈ noiseN3, ∀ s, (stageM C St Tm Sv).ecostN N' φ b s +
      ∫⁻ s', Ψ (j + 1) s' ∂((stageM C St Tm Sv).olawN N' φ s) ≤ Ψ j s)
    {N : NoiseSeq} (hN : N ∈ noiseN3) (x0 o : E) :
    (runM C St Tm Sv).ecostN N φ b (x0, o) ≤ Ψ 0 (init (x0, o)) := by
  rw [runM, Machine.ecostN_pure_andThen hφ hb, Machine.ecostN_andThen_pure hφ hb]
  have h := Machine.seqM_pot_le shiftClosed_noiseN3 hφ hb (fun _ => stageM C St Tm Sv) (Ψ := Ψ) 0 hN
    (init (x0, o)) C.K fun j _ hj N' hN' s => hΨ j (by omega) N' hN' s
  simp only [zero_add] at h
  have h0 : (Machine.seqM (fun _ => stageM C St Tm Sv) 0).ecostN N φ b (init (x0, o)) +
      ∫⁻ s, Ψ 0 s ∂((Machine.seqM (fun _ => stageM C St Tm Sv) 0).olawN N φ (init (x0, o))) ≤
      Ψ 0 (init (x0, o)) := by
    rw [Machine.seqM, Machine.ecostN_pure, Machine.olawN_pure, zero_add]
    exact lintegral_dirac_le _ _
  exact le_self_add.trans (h.trans h0)

end BcoDim.Count.Run
