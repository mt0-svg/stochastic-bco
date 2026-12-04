/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Params
public import BcoDim.Solve.SolveHyp

@[expose] public section

/-!
# The solve's hypothesis of the run at the parameters of the run

At a point whose parameters are valid (`Point.Valid`), the solve's lemma with the antithetic oracle
(`Solve.solveHyp_of_solve`) gives a machine, fixed before the loss, that meets the run's `SolveHyp` at the count's
parameters for every loss of the frame `E` (of dimension `n`) that is measurable, convex and `Λ`-Lipschitz with
`Λ = (5/2)(2/n)^{1/2}`, with the kernel `M = F_{1/2}` at least `f⋆` and the origin's level `M(o) - f⋆ ≤ lo C₁ h`
(`solveHyp_at`, for the machine `pointSv`, which the solve's bills read too): the solve's constants, the agreement of the parameters, the tail, the radius and the oracle's second
moment on the spans of the run's families are the fields of `Point.SolveBridge`.
-/

open MeasureTheory

namespace BcoDim.Main

open BcoDim.Lib.Bandit BcoDim.Count

/-- The solve's machine at a valid point: the solve lemma's machine with the antithetic oracle, chosen from the
parameters. -/
noncomputable def pointSv (P : Point) (hV : P.Valid) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Machine E (E × Run.Fam E × E × E) E :=
  Solve.hypSv P.count 5 E P.solve hV.solve hV.bridge.svA_sq hV.bridge.svB_ge

/-- **The solve's hypothesis of the run** at a valid point, in a frame of dimension `n`, for the machine
`pointSv`. -/
theorem solveHyp_at (P : Point) (hV : P.Valid) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hE : Module.finrank ℝ E = P.n)
    {φ M : E → ℝ} {o : E} {fs : ℝ} (hφ : Measurable φ) (hL : ∀ x y, |φ x - φ y| ≤ P.Λ * ‖x - y‖)
    (hc : ConvexOn ℝ Set.univ φ) (hM : ∀ x, M x = smoothed φ (1 / 2) x) (hfs : ∀ x, fs ≤ M x)
    (ho : M o - fs ≤ P.count.lo * (P.count.C1 * P.count.h)) : SolveHyp P.count φ M o (pointSv P hV E) := by
  have hB := hV.bridge
  refine Solve.solveHyp_hypSv P.count P.solve hV.solve hB.svA_sq hB.svB_ge hB.ε_pos hB.lam_pos hB.κf_pos hB.D_eq
    hB.G_eq hB.bsv_eq hB.tς_le hB.amax_le hB.pv_ge hB.devR hB.radius hφ ?_ hL hc hM hfs ho ?_
  · unfold Point.Λ; positivity
  · intro r hr
    rw [hE]
    exact hB.oracle r hr

end BcoDim.Main
