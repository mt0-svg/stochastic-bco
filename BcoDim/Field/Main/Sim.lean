/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Sim
public import BcoDim.Lib.Bandit.Field.Simulate
public import BcoDim.Lib.Bandit.Field.Class
public import BcoDim.Lib.Bandit.Field.Play

@[expose] public section

/-!
# A frame machine on the physical game, against a random loss

The field form of BcoDim/Main/Sim.lean. A machine of the frame `fr = (m, A)` plays frame points `z`; on the physical
game it plays `m + A z` and adds the known correction `corr (m + A z)` to the read (`frameSim`, `frameSimIn`).
Against the oracle of a random loss `R` the frame machine therefore faces `frameOracle R fr`, whose observation of
round parameter `θ` at `z` is `ext (R.L θ) (m + A z)`, the radial extension of the round's loss read in the frame
(`frameOracle_ev`).

* `frameSim_olawF`, `frameSimIn_olawF`: the output laws are those of the frame machine against `frameOracle R fr`.
* `frameSim_ecostF_le`, `frameSimIn_ecostF_le`: the bills are at most those of the frame machine in the frame's
  currency, `octBill (frameLoss R.mean fr) (R.mean xo)` at a minimiser `xo` of the mean.
* `frameOracle_centred`: the frame oracle is centred at `frameLoss R.mean fr` with proxy `1/4`.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- The oracle of a simulation without scaling is centred at the shifted mean, with the same proxy. -/
lemma ROracle.Centred.simOracle_one {O : ROracle X} {φ : X → ℝ} {c : NNReal} (h : O.Centred φ c) {A : Y → X}
    (hA : Measurable A) {β : Y → ℝ} (hβ : Measurable β) :
    (O.simOracle hA hβ 1).Centred (fun q => φ (A q) + β q) c := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · show Integrable (fun θ => 1 * (O.ev θ (A q) + β q)) O.P
    exact ((h.integrable (A q)).add (integrable_const _)).const_mul 1
  · show ∫ θ, 1 * (O.ev θ (A q) + β q) ∂O.P = φ (A q) + β q
    simp only [one_mul]
    rw [integral_add (h.integrable (A q)) (integrable_const _), h.mean (A q)]
    simp
  · have : (fun θ => (O.simOracle hA hβ 1).ev θ q - (φ (A q) + β q)) = fun θ => O.ev θ (A q) - φ (A q) := by
      funext θ; show 1 * (O.ev θ (A q) + β q) - (φ (A q) + β q) = O.ev θ (A q) - φ (A q); ring
    rw [this]
    exact h.subG (A q)

end BcoDim.Lib.Bandit

namespace BcoDim.Main

open BcoDim.Lib.Bandit BcoDim.Count

variable {n : ℕ} {ι : Type} [MeasurableSpace ι]

/-- The oracle of a frame machine against the random loss `R` in the frame `fr`: the read at `m + A z` plus the
known correction. -/
noncomputable def frameOracle (R : RandLoss n) (fr : LinkFrame n) : ROracle (Euc n) :=
  R.oracle.simOracle (A := framePt fr)
    (PMachine.measurable_slice (F := fun (θ : LinkFrame n) (z : Euc n) => framePt θ z) measurable_framePt fr)
    (h := fun z => corr (framePt fr z))
    (PMachine.measurable_slice (F := fun (θ : LinkFrame n) (z : Euc n) => corr (framePt θ z))
      (measurable_corr.comp measurable_framePt) fr) 1

lemma frameOracle_ev (R : RandLoss n) (fr : LinkFrame n) (θ : (frameOracle R fr).Θ) (z : Euc n) :
    (frameOracle R fr).ev θ z = ext (R.L θ) (framePt fr z) := by
  show 1 * (R.L θ (retr (framePt fr z)) + corr (framePt fr z)) = _
  rw [one_mul, ext_eq_add_corr]
  rfl

/-- The frame oracle is centred at the frame loss of the mean, with proxy `1/4`. -/
lemma frameOracle_centred (R : RandLoss n) (fr : LinkFrame n) :
    (frameOracle R fr).Centred (frameLoss R.mean fr) (1 / 4) := by
  have h := R.oracle_centred.simOracle_one
    (PMachine.measurable_slice (F := fun (θ : LinkFrame n) (z : Euc n) => framePt θ z) measurable_framePt fr)
    (PMachine.measurable_slice (F := fun (θ : LinkFrame n) (z : Euc n) => corr (framePt θ z))
      (measurable_corr.comp measurable_framePt) fr)
  have he : (fun q => physOracle R.mean (framePt fr q) + corr (framePt fr q)) = frameLoss R.mean fr := by
    funext q
    rw [← ext_eq_add_corr]
    rfl
  rw [he] at h
  exact h

/-- The output law of a frame machine on the physical game against a random loss. -/
theorem frameSim_olawF (R : RandLoss n) (M : Machine (Euc n) (LinkFrame n × ι) (Euc n)) (fr : LinkFrame n)
    (i : ι) :
    (frameSim M).olawF R.oracle (fr, i) = (M.olawF (frameOracle R fr) (fr, i)).map (framePt fr) := by
  unfold frameSim
  rw [PMachine.olawF_simulate, PMachine.freeze_ofInput, Machine.olawF_comap]
  rfl

/-- The output law of an inner phase on the physical game against a random loss. -/
theorem frameSimIn_olawF {α : Type} [MeasurableSpace α] (R : RandLoss n) (M : Machine (Euc n) (LinkFrame n × ι) α)
    (fr : LinkFrame n) (i : ι) :
    (frameSimIn M).olawF R.oracle (fr, i) = M.olawF (frameOracle R fr) (fr, i) := by
  unfold frameSimIn
  rw [PMachine.olawF_simulate, PMachine.freeze_ofInput, Machine.olawF_comap]
  exact Measure.map_id

lemma physBill_framePt_le (R : RandLoss n) {xo : Euc n} (hxo : R.mean xo = minB R.mean) (fr : LinkFrame n)
    (q : Euc n) : physBill R.mean (framePt fr q) ≤ octBill (frameLoss R.mean fr) (R.mean xo) q := by
  unfold physBill octBill
  refine ENNReal.ofReal_le_ofReal ?_
  have := excess_le_ext (f := R.mean) (framePt fr q)
  rw [hxo]
  exact this

/-- The bill of a frame machine on the physical game against a random loss is at most its bill in the frame's
currency. -/
theorem frameSim_ecostF_le (R : RandLoss n) {xo : Euc n} (hxo : R.mean xo = minB R.mean)
    (M : Machine (Euc n) (LinkFrame n × ι) (Euc n)) (fr : LinkFrame n) (i : ι) :
    (frameSim M).ecostF R.oracle (physBill R.mean) (fr, i) ≤
      M.ecostF (frameOracle R fr) (octBill (frameLoss R.mean fr) (R.mean xo)) (fr, i) := by
  unfold frameSim
  rw [PMachine.ecostF_simulate _ _ _ _ _ (LossB.measurable_physBill R.mean_mem), PMachine.freeze_ofInput,
    Machine.ecostF_comap]
  exact Machine.ecostF_mono_bill (fun q => physBill_framePt_le R hxo fr q) _

/-- The bill of an inner phase on the physical game against a random loss is at most its bill in the frame's
currency. -/
theorem frameSimIn_ecostF_le {α : Type} [MeasurableSpace α] (R : RandLoss n) {xo : Euc n}
    (hxo : R.mean xo = minB R.mean) (M : Machine (Euc n) (LinkFrame n × ι) α) (fr : LinkFrame n) (i : ι) :
    (frameSimIn M).ecostF R.oracle (physBill R.mean) (fr, i) ≤
      M.ecostF (frameOracle R fr) (octBill (frameLoss R.mean fr) (R.mean xo)) (fr, i) := by
  unfold frameSimIn
  rw [PMachine.ecostF_simulate _ _ _ _ _ (LossB.measurable_physBill R.mean_mem), PMachine.freeze_ofInput,
    Machine.ecostF_comap]
  exact Machine.ecostF_mono_bill (fun q => physBill_framePt_le R hxo fr q) _

end BcoDim.Main
