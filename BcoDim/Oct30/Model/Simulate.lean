/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Run

@[expose] public section

/-!
# Simulation of a loss by another, with internal Gaussian noise

Lemma 7.2 of the paper (b) and Lemma 7.6 of the paper (b): a query of the
loss of a sub-leader is one physical play, to which known terms are added, rescaled, with Gaussian noise added so
that the variance is one again. Here: `M` plays points `q` of `Y` against a loss `ℓ'`; the machine
`simulate M hA hh r σ hg` plays `A q` against `ℓ`, and feeds `M` the observation `y` as `r (y + h q) + σ ξ`, with `ξ` a
fresh standard Gaussian drawn from its seed. With unit noise on `y` and `r² + σ² = 1` the fed value is a read of
`ℓ' q = r (ℓ (A q) + h q)` with unit noise, independent of the past, so the run of the simulation is a run of `M`
against `ℓ'`:

* its expected bill against `ℓ` is that of `M` against `ℓ'` with the bill `b ∘ A`;
* its output law is the image by `g` of that of `M` against `ℓ'`;
* for a machine that plays its output (`g = A`), the bill of its first `T` plays is that of `M`.

The proof is an induction along the one-step recursion of the semantics (Run.lean, Play.lean), with the mixing
identity: `r W + σ W'` is standard Gaussian for independent standard Gaussians `W`, `W'`.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Oct30

variable {X Y ι α β : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace ι] [MeasurableSpace α]
  [MeasurableSpace β]

namespace Machine

section Simulate

variable (M : Machine Y ι α) {A : Y → X} (hA : Measurable A) {h : Y → ℝ} (hh : Measurable h) (r σ : ℝ)
  {g : α → β} (hg : Measurable g)

/-- The step of the simulation: the read `y` of `A q` is fed to `M` as `r (y + h q) + σ ξ 0`, and the fresh
Gaussians move by one. -/
noncomputable def simStep (h : Y → ℝ) (s : M.S × (ℕ → ℝ)) (y : ℝ) : M.S × (ℕ → ℝ) :=
  (M.step s.1 (r * (y + h (M.act s.1)) + σ * s.2 0), tailSeq s.2)

include hh in
lemma measurable_simStep : Measurable fun p : (M.S × (ℕ → ℝ)) × ℝ => simStep M r σ h p.1 p.2 := by
  unfold simStep
  have harg : Measurable fun p : (M.S × (ℕ → ℝ)) × ℝ =>
      r * (p.2 + h (M.act p.1.1)) + σ * p.1.2 0 :=
    (measurable_const.mul (measurable_snd.add (hh.comp (M.measurable_act.comp (measurable_fst.comp
      measurable_fst))))).add (measurable_const.mul ((measurable_pi_apply 0).comp (measurable_snd.comp
        measurable_fst)))
  exact (M.measurable_step.comp ((measurable_fst.comp measurable_fst).prodMk harg)).prodMk
    (measurable_tailSeq.comp (measurable_snd.comp measurable_fst))

lemma feed_simStep_halts : ∀ k (s : M.S) (ξ : ℕ → ℝ), M.HaltsWithin s k → ∀ y : ℕ → ℝ,
    feed (simStep M r σ h) {p | p.1 ∈ M.halt} (s, ξ) y k ∈ {p : M.S × (ℕ → ℝ) | p.1 ∈ M.halt}
  | 0, _, _, hs, _ => (M.haltsWithin_zero).1 hs
  | k + 1, s, ξ, hs, y => by
    by_cases hm : s ∈ M.halt
    · rw [feed_of_mem (show (s, ξ) ∈ {p : M.S × (ℕ → ℝ) | p.1 ∈ M.halt} from hm)]
      exact hm
    · rw [feed_succ_shift (show (s, ξ) ∉ {p : M.S × (ℕ → ℝ) | p.1 ∈ M.halt} from hm)]
      exact feed_simStep_halts k _ _ (hs.step hm _) (tailSeq y)

/-- The simulation of `M` against `ℓ' q = r (ℓ (A q) + h q)` by plays of `A q` against `ℓ`; its output is `g` of
that of `M`. -/
@[reducible] noncomputable def simulate : Machine X ι β where
  S := M.S × (ℕ → ℝ)
  Ω := M.Ω × (ℕ → ℝ)
  μ := M.μ.prod noise
  init i ω := (M.init i ω.1, ω.2)
  act s := A (M.act s.1)
  step := simStep M r σ h
  halt := {s | s.1 ∈ M.halt}
  out s := g (M.out s.1)
  bound := M.bound
  measurable_init := (M.measurable_init.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_snd.comp measurable_snd)
  measurable_act := hA.comp (M.measurable_act.comp measurable_fst)
  measurable_step := measurable_simStep M hh r σ
  measurableSet_halt := measurable_fst M.measurableSet_halt
  measurable_out := hg.comp (M.measurable_out.comp measurable_fst)
  halts := fun i ω y => feed_simStep_halts M r σ M.bound _ _ (M.haltsWithin_init i ω.1) y

variable {ℓ : X → ℝ} {b : X → ENNReal}

end Simulate

end Machine

end BcoDim.Oct30
