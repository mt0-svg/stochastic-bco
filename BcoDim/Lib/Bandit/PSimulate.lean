/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Param
public import BcoDim.Lib.Bandit.Simulate

@[expose] public section

/-!
# The parametric simulation

`Machine.simulate` (Simulate.lean) with maps that read a parameter `θ`: a parametric machine `M` plays points `q` of
`Y`; `simulate M hA hh hr hσ hg` plays `A θ q`, feeds `M` the read `y` as `r θ (y + h θ q) + σ θ ξ` with `ξ` a fresh
standard Gaussian of its seed, and outputs `g θ` of the output of `M`. Frozen at `θ` it is `Machine.simulate` of the
frozen machine with the frozen maps (`freeze_simulate`, by `rfl`), so the three theorems of the simulation transfer
to `toMachine` at `(θ, i)`, under `r θ² + σ θ² = 1` at that `θ`:

* the expected bill against `ℓ` is that of `M` at `θ` against `q ↦ r θ (ℓ (A θ q) + h θ q)` with the bill
  `b ∘ A θ`;
* the output law is the image by `g θ` of that of `M` at `θ`;
* for a machine that plays its output (`g = A`), the bill of its first `T` plays.

A machine with the parameter in its input, `M : Machine Y (Θ × ι) α`, enters as `PMachine.ofInput M`
(`freeze_ofInput`); a machine that ignores it as `PMachine.const M`.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

namespace PMachine

variable {Θ X Y ι α β : Type} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace ι]
  [MeasurableSpace α] [MeasurableSpace β]

/-- A map measurable jointly in the parameter is measurable at each parameter. -/
lemma measurable_slice {Z W : Type} [MeasurableSpace Z] [MeasurableSpace W] {F : Θ → Z → W}
    (hF : Measurable fun p : Θ × Z => F p.1 p.2) (θ : Θ) : Measurable (F θ) :=
  hF.comp measurable_prodMk_left

section Simulate

variable (M : PMachine Θ Y ι α) {A : Θ → Y → X} (hA : Measurable fun p : Θ × Y => A p.1 p.2)
  {h : Θ → Y → ℝ} (hh : Measurable fun p : Θ × Y => h p.1 p.2) {r σ : Θ → ℝ} (hr : Measurable r)
  (hσ : Measurable σ) {g : Θ → α → β} (hg : Measurable fun p : Θ × α => g p.1 p.2)

include hh hr hσ in
lemma measurable_pSimStep : Measurable fun p : Θ × ((M.S × (ℕ → ℝ)) × ℝ) =>
    ((M.step p.1 p.2.1.1 (r p.1 * (p.2.2 + h p.1 (M.act p.1 p.2.1.1)) + σ p.1 * p.2.1.2 0), tailSeq p.2.1.2) :
      M.S × (ℕ → ℝ)) := by
  have hact : Measurable fun p : Θ × ((M.S × (ℕ → ℝ)) × ℝ) => M.act p.1 p.2.1.1 :=
    M.measurable_act.comp (measurable_fst.prodMk measurable_snd.fst.fst)
  have harg : Measurable fun p : Θ × ((M.S × (ℕ → ℝ)) × ℝ) =>
      r p.1 * (p.2.2 + h p.1 (M.act p.1 p.2.1.1)) + σ p.1 * p.2.1.2 0 :=
    ((hr.comp measurable_fst).mul (measurable_snd.snd.add (hh.comp (measurable_fst.prodMk hact)))).add
      ((hσ.comp measurable_fst).mul ((measurable_pi_apply 0).comp measurable_snd.fst.snd))
  exact (M.measurable_step.comp (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk harg))).prodMk
    (measurable_tailSeq.comp measurable_snd.fst.snd)

/-- The parametric simulation: at `θ`, the point `A θ q` is played for the play `q` of `M`, whose read `y` is fed to
`M` as `r θ (y + h θ q) + σ θ ξ 0`; the output is `g θ` of that of `M`. -/
@[reducible] noncomputable def simulate : PMachine Θ X ι β where
  S := M.S × (ℕ → ℝ)
  Ω := M.Ω × (ℕ → ℝ)
  μ := M.μ.prod noise
  init θ i ω := (M.init θ i ω.1, ω.2)
  act θ s := A θ (M.act θ s.1)
  step θ := Machine.simStep (M.freeze θ) (r θ) (σ θ) (h θ)
  halt θ := {s | s.1 ∈ M.halt θ}
  out θ s := g θ (M.out θ s.1)
  bound := M.bound
  measurable_init := (M.measurable_init.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
    measurable_snd.snd.fst))).prodMk measurable_snd.snd.snd
  measurable_act := hA.comp (measurable_fst.prodMk (M.measurable_act.comp (measurable_fst.prodMk
    measurable_snd.fst)))
  measurable_step := measurable_pSimStep M hh hr hσ
  measurableSet_halt := (measurable_fst.prodMk measurable_snd.fst) M.measurableSet_halt
  measurable_out := hg.comp (measurable_fst.prodMk (M.measurable_out.comp (measurable_fst.prodMk
    measurable_snd.fst)))
  halts θ := (Machine.simulate (M.freeze θ) (A := A θ) (h := h θ) (g := g θ) (measurable_slice hA θ)
    (measurable_slice hh θ) (r θ) (σ θ) (measurable_slice hg θ)).halts

/-- Frozen at `θ`, the parametric simulation is the simulation of the frozen machine with the frozen maps. -/
lemma freeze_simulate (θ : Θ) :
    (simulate M hA hh hr hσ hg).freeze θ =
      Machine.simulate (M.freeze θ) (A := A θ) (h := h θ) (g := g θ) (measurable_slice hA θ)
        (measurable_slice hh θ) (r θ) (σ θ) (measurable_slice hg θ) := rfl

variable {ℓ : X → ℝ} {b : X → ENNReal}

end Simulate

end PMachine

end BcoDim.Lib.Bandit
