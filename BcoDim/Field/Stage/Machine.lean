/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.N3.Machine

@[expose] public section

/-!
# The field stage as a machine (Algorithm "The sampler for random losses")

The calibrated stage `stageN` (BcoDim/Stage/N3/Machine.lean) with one change (Algorithm "The sampler for random losses" of the paper): the seed of a
step gains `B₀` fresh directions `W'_i` (`SeedF`, `seedLawF`), and the calibration pair of block `i` plays the cloud
point `c + x + s W'_i` twice instead of `c + x`. In block `i`, the coin `c i = true` plays
`c + x + s W_i, c + x - s W_i, c + x + s W'_i, c + x + s W'_i`, the coin `false` plays
`c + x + s W'_i, c + x + s W'_i, c + x + s W_i, c + x - s W_i` (`stepPtF`, with the calibration sign `calSgn`). Against a
random oracle the read difference of the calibration pair is the difference of two observations at one point, of
mean `0` and in `[-1, 1]` for the field class.

The step's update reads the history as `stageN` does (`stepNextF` is `stepNextN` on the seed of `stageN`), so the
number of steps, the output and the plays are those of `stageN` (`stageF_bound`, `stageF_bound_le`).
-/

open MeasureTheory ProbabilityTheory

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine BcoDim.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The seed of a step of the field stage: the seed of `stageN` (a coin per block, `B₀` directions and the padding
direction) and `B₀` calibration directions `W'_i`. -/
abbrev SeedF (E : Type) (B : ℕ) := SeedN E B × (Fin B → E)

variable (E) in
/-- The law of the seed of a step of the field stage: the seed of `stageN` and independent standard Gaussian
calibration directions. -/
def seedLawF (B : ℕ) : Measure (SeedF E B) := (seedLaw E B).prod (Measure.pi fun _ : Fin B => stdGaussian E)

instance (B : ℕ) : IsProbabilityMeasure (seedLawF E B) := by unfold seedLawF; infer_instance

/-- The sign of the calibration direction in play `r` of a block whose coin is `b`: `1` on the calibration pair, `0` on
the stage pair. -/
def calSgn : Bool → ℕ → ℝ
  | true, 2 => 1
  | true, 3 => 1
  | false, 0 => 1
  | false, 1 => 1
  | _, _ => 0

/-- Play `t` of a step of the field stage: `c + x + σ s W_{t/4} + σ' s W'_{t/4}` with `σ` the sign of the stage pair
(`playSgn`) and `σ'` that of the calibration pair (`calSgn`) of play `t mod 4` of block `t/4`. -/
def stepPtF (P : OctParams) (t : ℕ) (q : StState E × SeedF E P.B0) : E :=
  q.1.1 + q.1.2.1 + (playSgn (coinOf q.2.1.1 (t / 4)) (t % 4) * P.s) • dirOf q.2.1.2 (t / 4) +
    (calSgn (coinOf q.2.1.1 (t / 4)) (t % 4) * P.s) • dirOf q.2.2 (t / 4)

theorem measurable_stepPtF (P : OctParams) (t : ℕ) : Measurable (stepPtF (E := E) P t) := by
  have hc : Measurable fun q : StState E × SeedF E P.B0 => playSgn (coinOf q.2.1.1 (t / 4)) (t % 4) * P.s :=
    (measurable_of_countable (fun c : Fin P.B0 → Bool => playSgn (coinOf c (t / 4)) (t % 4) * P.s)).comp
      (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have hc' : Measurable fun q : StState E × SeedF E P.B0 => calSgn (coinOf q.2.1.1 (t / 4)) (t % 4) * P.s :=
    (measurable_of_countable (fun c : Fin P.B0 → Bool => calSgn (coinOf c (t / 4)) (t % 4) * P.s)).comp
      (measurable_fst.comp (measurable_fst.comp measurable_snd))
  exact (((measurable_fst.comp measurable_fst).add
    (measurable_fst.comp (measurable_snd.comp measurable_fst))).add
    (hc.smul ((measurable_dirOf _).comp (measurable_snd.comp (measurable_fst.comp measurable_snd))))).add
    (hc'.smul ((measurable_dirOf _).comp (measurable_snd.comp measurable_snd)))

/-- One step of the field stage reads the history as `stageN` does: `stepNextN` on the seed of `stageN`. -/
def stepNextF (P : OctParams) (q : StState E × SeedF E P.B0) (H : ℕ → ℝ) : StState E :=
  stepNextN P (q.1, q.2.1) H

theorem measurable_stepNextF (P : OctParams) :
    Measurable fun p : (StState E × SeedF E P.B0) × (ℕ → ℝ) => stepNextF P p.1 p.2 :=
  (measurable_stepNextN P).comp (((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)

/-- One step of the field stage: `4 B₀` reads, then `stepNextF`. -/
def stageStepF (P : OctParams) : Machine E (StState E) (StState E) :=
  fixedRead (seedLawF E P.B0) (4 * P.B0) (measurable_stepPtF P) (measurable_stepNextF P)

/-- The field stage: `nstepsN P` steps from `(y, 0, 0, 0)`, then the second-half mean. -/
def stageF (P : OctParams) : Machine E E E :=
  andThen (pure stageInit measurable_stageInit)
    (andThen (iter (stageStepF P) (nstepsN P)) (pure (stageOutN P) (measurable_stageOutN P)))

theorem stageF_bound (P : OctParams) : (stageF (E := E) P).bound = nstepsN P * (4 * P.B0) := by
  show 0 + ((iter (stageStepF (E := E) P) (nstepsN P)).bound + 0) = _
  rw [Nat.zero_add, Nat.add_zero, bound_iter]
  rfl

/-- The plays of the field stage are those of `stageN`: at most `stagePlaysN P`. -/
theorem stageF_bound_le (P : OctParams) : (stageF (E := E) P).bound ≤ stagePlaysN P := by
  rw [stageF_bound, ← stageN_bound (E := E)]
  exact stageN_bound_le P

end

end BcoDim.Stage.N3
