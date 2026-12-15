/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Frame
public import BcoDim.Lib.Bandit.N3.PSimulate
public import BcoDim.Lib.Bandit.N3.Class

@[expose] public section

/-!
# A machine of the frame on the physical game

A machine that plays in the frame's coordinates `z ∈ Euc n` against the loss in the frame `φ = frameLoss f fr` is
run on the physical game by the parametric simulation with the frame as parameter: the play `z` is made at
`m + A z` (`framePt`), the read is corrected by `β(max(1, |m + A z|))` so that it reads `e(m + A z) = φ(z)`, and the
output `z` is sent to `m + A z` (`frameSim`). Its output law is the image by `framePt fr` of that of the frame machine
against `φ` under the completed laws `complSeq 1 0 N`, which stay in the class N3 (`frameSim_olawN`), and its bill is
at most the frame machine's bill in the currency `ofReal(φ - f(x°))`, since the physical excess at `m + A z` is at
most `e(m + A z) - f(x°)` (`frameSim_ecostN_le`). An inner phase, whose output stays in the frame's coordinates, is
`frameSimIn`, with the same two facts.
-/

open MeasureTheory Real

namespace BcoDim.Main

open BcoDim.Lib.Bandit BcoDim.Count

variable {n : ℕ} {ι : Type} [MeasurableSpace ι]

/-- The physical point `m + A z` of the frame point `z`. -/
def framePt (fr : LinkFrame n) (z : Euc n) : Euc n := fr.1 + fr.2.1 z

theorem measurable_clmApply' : Measurable fun p : (Euc n →L[ℝ] Euc n) × Euc n => p.1 p.2 :=
  (continuous_fst.clm_apply continuous_snd).measurable

theorem measurable_framePt : Measurable fun p : LinkFrame n × Euc n => framePt p.1 p.2 :=
  measurable_fst.fst.add (measurable_clmApply'.comp (measurable_fst.snd.fst.prodMk measurable_snd))

/-- A machine of the frame (input the frame and `i`) on the physical game. -/
noncomputable def frameSim (M : Machine (Euc n) (LinkFrame n × ι) (Euc n)) :
    Machine (Euc n) (LinkFrame n × ι) (Euc n) :=
  (PMachine.simulate (PMachine.ofInput M) (A := fun θ z => framePt θ z) measurable_framePt
    (h := fun θ z => corr (framePt θ z)) (measurable_corr.comp measurable_framePt)
    (r := fun _ => 1) (σ := fun _ => 0) measurable_const measurable_const
    (g := fun θ z => framePt θ z) measurable_framePt).toMachine

theorem frameSim_bound (M : Machine (Euc n) (LinkFrame n × ι) (Euc n)) : (frameSim M).bound = M.bound := rfl

variable {f : Euc n → ℝ}

theorem frameSim_loss_eq (fr : LinkFrame n) :
    (fun q => (1 : ℝ) * (physOracle f (framePt fr q) + corr (framePt fr q))) = frameLoss f fr := by
  funext q
  rw [one_mul, ← ext_eq_add_corr]
  rfl

/-- The output law of a frame machine on the physical game. -/
theorem frameSim_olawN (hf : f ∈ LossB n) (M : Machine (Euc n) (LinkFrame n × ι) (Euc n)) (N : NoiseSeq)
    (fr : LinkFrame n) (i : ι) :
    (frameSim M).olawN N (physOracle f) (fr, i) =
      (M.olawN (complSeq 1 0 N) (frameLoss f fr) (fr, i)).map (framePt fr) := by
  unfold frameSim
  rw [PMachine.olawN_simulate _ _ _ _ _ _ (LossB.measurable_physOracle hf) N fr i, PMachine.freeze_ofInput,
    Machine.olawN_comap, frameSim_loss_eq]

/-- The bill of a frame machine on the physical game is at most its bill in the frame's currency. -/
theorem frameSim_ecostN_le (hf : f ∈ LossB n) {xo : Euc n} (hxo : f xo = minB f)
    (M : Machine (Euc n) (LinkFrame n × ι) (Euc n)) (N : NoiseSeq) (fr : LinkFrame n) (i : ι) :
    (frameSim M).ecostN N (physOracle f) (physBill f) (fr, i) ≤
      M.ecostN (complSeq 1 0 N) (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (fr, i) := by
  unfold frameSim
  rw [PMachine.ecostN_simulate _ _ _ _ _ _ (LossB.measurable_physOracle hf) (LossB.measurable_physBill hf) N fr i,
    PMachine.freeze_ofInput, Machine.ecostN_comap, frameSim_loss_eq]
  refine Machine.ecostN_mono_bill (fun q => ?_) _
  unfold physBill octBill
  refine ENNReal.ofReal_le_ofReal ?_
  have := excess_le_ext (f := f) (framePt fr q)
  rw [hxo]
  exact this

/-- A machine of the frame on the physical game, its output kept as it is (an inner phase). -/
noncomputable def frameSimIn {α : Type} [MeasurableSpace α] (M : Machine (Euc n) (LinkFrame n × ι) α) :
    Machine (Euc n) (LinkFrame n × ι) α :=
  (PMachine.simulate (PMachine.ofInput M) (A := fun θ z => framePt θ z) measurable_framePt
    (h := fun θ z => corr (framePt θ z)) (measurable_corr.comp measurable_framePt)
    (r := fun _ => 1) (σ := fun _ => 0) measurable_const measurable_const
    (g := fun _ a => a) measurable_snd).toMachine

theorem frameSimIn_bound {α : Type} [MeasurableSpace α] (M : Machine (Euc n) (LinkFrame n × ι) α) :
    (frameSimIn M).bound = M.bound := rfl

/-- The output law of an inner phase on the physical game. -/
theorem frameSimIn_olawN {α : Type} [MeasurableSpace α] (hf : f ∈ LossB n) (M : Machine (Euc n) (LinkFrame n × ι) α)
    (N : NoiseSeq) (fr : LinkFrame n) (i : ι) :
    (frameSimIn M).olawN N (physOracle f) (fr, i) = M.olawN (complSeq 1 0 N) (frameLoss f fr) (fr, i) := by
  unfold frameSimIn
  rw [PMachine.olawN_simulate _ _ _ _ _ _ (LossB.measurable_physOracle hf) N fr i, PMachine.freeze_ofInput,
    Machine.olawN_comap, frameSim_loss_eq]
  exact Measure.map_id

/-- The bill of an inner phase on the physical game is at most its bill in the frame's currency. -/
theorem frameSimIn_ecostN_le {α : Type} [MeasurableSpace α] (hf : f ∈ LossB n) {xo : Euc n} (hxo : f xo = minB f)
    (M : Machine (Euc n) (LinkFrame n × ι) α) (N : NoiseSeq) (fr : LinkFrame n) (i : ι) :
    (frameSimIn M).ecostN N (physOracle f) (physBill f) (fr, i) ≤
      M.ecostN (complSeq 1 0 N) (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (fr, i) := by
  unfold frameSimIn
  rw [PMachine.ecostN_simulate _ _ _ _ _ _ (LossB.measurable_physOracle hf) (LossB.measurable_physBill hf) N fr i,
    PMachine.freeze_ofInput, Machine.ecostN_comap, frameSim_loss_eq]
  refine Machine.ecostN_mono_bill (fun q => ?_) _
  unfold physBill octBill
  refine ENNReal.ofReal_le_ofReal ?_
  have := excess_le_ext (f := f) (framePt fr q)
  rw [hxo]
  exact this

/-- The completed laws of a noise of the class N3 are in the class. -/
theorem complSeq_one_zero_mem {N : NoiseSeq} (hN : N ∈ noiseN3) : complSeq 1 0 N ∈ noiseN3 :=
  complSeq_mem_noiseN3 hN (by norm_num)

end BcoDim.Main
