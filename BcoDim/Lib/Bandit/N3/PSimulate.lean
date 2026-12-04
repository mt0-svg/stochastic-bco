/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Simulate
public import BcoDim.Lib.Bandit.PSimulate

@[expose] public section

/-!
# Parametric machines under a noise sequence

Param.lean and PSimulate.lean under the noise laws `N`. A parametric machine run from `(θ, i)` is the machine frozen
at `θ` run from `i` (`ecostN_toMachine`, `olawN_toMachine`: the trajectories agree, whatever the
noise law). The parametric simulation from `(θ, i)` under `N` is `M` at `θ` against
`q ↦ r θ (ℓ (A θ q) + h θ q)` under the completed laws `complSeq (r θ) (σ θ) N` (`ecostN_simulate`,
`olawN_simulate`), which stay in N3 when `N` does and `r θ² + σ θ² ≤ 1`.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

namespace PMachine

variable {Θ X Y ι α β : Type} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace ι]
  [MeasurableSpace α] [MeasurableSpace β]

section Transfer

variable (M : PMachine Θ X ι α) {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal}

/-- The bill of `toMachine` from `(θ, i)` under `N` is that of the machine at `θ` from `i`. -/
theorem ecostN_toMachine (θ : Θ) (i : ι) : M.toMachine.ecostN N ℓ b (θ, i) = (M.freeze θ).ecostN N ℓ b i := by
  unfold Machine.ecostN
  refine lintegral_congr fun p => ?_
  exact cost_toMachine M θ _ p.2

/-- The output law of `toMachine` from `(θ, i)` under `N` is that of the machine at `θ` from `i`. -/
theorem olawN_toMachine (θ : Θ) (i : ι) : M.toMachine.olawN N ℓ (θ, i) = (M.freeze θ).olawN N ℓ i := by
  unfold Machine.olawN Machine.final
  congr 1
  funext p
  show M.out _ (M.toMachine.traj ℓ (θ, M.init θ i p.1) p.2 M.bound).2 = _
  rw [traj_toMachine]

end Transfer

section Simulate

variable (M : PMachine Θ Y ι α) {A : Θ → Y → X} (hA : Measurable fun p : Θ × Y => A p.1 p.2)
  {h : Θ → Y → ℝ} (hh : Measurable fun p : Θ × Y => h p.1 p.2) {r σ : Θ → ℝ} (hr : Measurable r)
  (hσ : Measurable σ) {g : Θ → α → β} (hg : Measurable fun p : Θ × α => g p.1 p.2) {ℓ : X → ℝ} {b : X → ENNReal}

/-- The bill of the parametric simulation from `(θ, i)` under `N` is that of `M` at `θ` against
`q ↦ r θ (ℓ (A θ q) + h θ q)` with the bill `b ∘ A θ` under the completed laws. -/
theorem ecostN_simulate (hℓ : Measurable ℓ) (hb : Measurable b) (N : NoiseSeq) (θ : Θ) (i : ι) :
    (simulate M hA hh hr hσ hg).toMachine.ecostN N ℓ b (θ, i) =
      (M.freeze θ).ecostN (complSeq (r θ) (σ θ) N) (fun q => r θ * (ℓ (A θ q) + h θ q)) (fun q => b (A θ q)) i := by
  rw [ecostN_toMachine, freeze_simulate]
  exact Machine.simulate_ecostN (M.freeze θ) (measurable_slice hA θ) (measurable_slice hh θ) (r θ) (σ θ)
    (measurable_slice hg θ) hℓ hb N i

/-- The output law of the parametric simulation from `(θ, i)` under `N` is the image by `g θ` of that of `M` at `θ`
under the completed laws. -/
theorem olawN_simulate (hℓ : Measurable ℓ) (N : NoiseSeq) (θ : Θ) (i : ι) :
    (simulate M hA hh hr hσ hg).toMachine.olawN N ℓ (θ, i) =
      ((M.freeze θ).olawN (complSeq (r θ) (σ θ) N) (fun q => r θ * (ℓ (A θ q) + h θ q)) i).map (g θ) := by
  rw [olawN_toMachine, freeze_simulate]
  exact Machine.simulate_olawN (M.freeze θ) (measurable_slice hA θ) (measurable_slice hh θ) (r θ) (σ θ)
    (measurable_slice hg θ) hℓ N i

end Simulate

end PMachine

end BcoDim.Lib.Bandit
