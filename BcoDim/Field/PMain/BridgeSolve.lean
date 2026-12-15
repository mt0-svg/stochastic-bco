/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.BridgeSolve
public import BcoDim.Field.PRun.Spec.Run
public import BcoDim.Field.Persp.Spec.Solve
public import BcoDim.Lib.Bandit.Field.Play

@[expose] public section

/-!
# Bridge b against a random oracle: the count's solve from the field solve

The field form of `solveHypPS_of_spec` and `solveBillPS_of_spec` (BcoDim/PMain/BridgeSolve.lean; the exact operation
`vOpPS`, the cut and the bridge c `vOpHyp_of_persp` are reused): `SolveHypPSF` and `SolveBillPSF` at the frame
parameter `θ` against an oracle `O`, from the guarantees of Theorem "The solve" (`PSSolveSpecF`) at every admissible
input where (S1) to (S7) hold and `O` is in the solve's class `PSOracleF`.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.PMain

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Persp BcoDim.PRun

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- **Bridge b, the solve's moments, against a random oracle**: `SolveHypPSF` at `θ` from the guarantees of
Theorem "The solve". -/
theorem solveHypPSF_of_spec (P : Persp.PSParams) (C : PRun.PSParams) (Sv : Machine E (PSIn E E) E)
    {O : ROracle E} {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ}
    (hSv : ∀ i : PSIn E E, PSHyp P φ b fs i → PSOracleF O φ i →
      MemLp id 2 (Sv.olawF O i) ∧ ‖(∫ x, x ∂(Sv.olawF O i)) - psV P φ i‖ ≤ P.c / P.K ∧
        ∫ x, ‖x - psV P φ i‖ ^ 2 ∂(Sv.olawF O i) ≤ P.c / P.K ∧
        Sv.ecostF O b i ≤ ENNReal.ofReal (P.rate * P.playsBound))
    (θ : E × (E →L[ℝ] E) × ℝ) (hhyp : ∀ a s : E, ‖a‖ ≤ C.aAb → PSHyp P φ b fs (θ.1, θ.2.1, θ.2.2, a, s))
    (hO : ∀ a s : E, PSOracleF O φ (θ.1, θ.2.1, θ.2.2, a, s))
    (hK : (P.K : ℝ) = C.K) (hKpos : 0 < C.K) (hc : P.c ≤ C.cs) :
    SolveHypPSF C O (vOpPS P φ θ) (solvePS Sv) θ := by
  intro a s ha _
  obtain ⟨h1, h2, h3, -⟩ := hSv _ (hhyp a s ha) (hO a s)
  have hcK : P.c / P.K ≤ C.cs / C.K := by
    rw [hK]
    exact div_le_div_of_nonneg_right hc hKpos.le
  refine ⟨?_, ?_, ?_⟩
  · rw [solvePS, Machine.olawF_comap]
    exact h1
  · rw [solvePS, Machine.olawF_comap]
    exact h2.trans hcK
  · rw [solvePS, Machine.olawF_comap]
    exact h3.trans hcK

/-- **Bridge b, the solve's bill, against a random oracle**: `SolveBillPSF` at `θ` from the guarantees of
Theorem "The solve". -/
theorem solveBillPSF_of_spec (P : Persp.PSParams) (C : PRun.PSParams) (Sv : Machine E (PSIn E E) E)
    {O : ROracle E} {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ}
    (hSv : ∀ i : PSIn E E, PSHyp P φ b fs i → PSOracleF O φ i →
      MemLp id 2 (Sv.olawF O i) ∧ ‖(∫ x, x ∂(Sv.olawF O i)) - psV P φ i‖ ≤ P.c / P.K ∧
        ∫ x, ‖x - psV P φ i‖ ^ 2 ∂(Sv.olawF O i) ≤ P.c / P.K ∧
        Sv.ecostF O b i ≤ ENNReal.ofReal (P.rate * P.playsBound))
    (θ : E × (E →L[ℝ] E) × ℝ) (hhyp : ∀ a s : E, ‖a‖ ≤ C.aAb → PSHyp P φ b fs (θ.1, θ.2.1, θ.2.2, a, s))
    (hO : ∀ a s : E, PSOracleF O φ (θ.1, θ.2.1, θ.2.2, a, s))
    (hB : P.rate * P.playsBound ≤ C.Bsv) :
    SolveBillPSF C O b (solvePS Sv) θ := by
  intro a s ha _
  obtain ⟨-, -, -, h4⟩ := hSv _ (hhyp a s ha) (hO a s)
  rw [solvePS, Machine.ecostF_comap]
  exact h4.trans (ENNReal.ofReal_le_ofReal hB)

end

end BcoDim.PMain
