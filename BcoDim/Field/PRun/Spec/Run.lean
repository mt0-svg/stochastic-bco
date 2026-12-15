/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.Spec.Run
public import BcoDim.Lib.Bandit.Field.Run

@[expose] public section

/-!
# Interface: the count of the perspective run against a random oracle (Theorem "The count" on the loop, field form)

The field form of BcoDim/PRun/Spec/Run.lean. The loop `loopM P St Sv`, its frame (`PSFrame`), the stage's good event
(`StageGood`), the exact operation (`VOpHyp`) and the constants (`PSParams`) are those of the N3 statement. What
changes is the noise: the loop runs against one random oracle `O : ROracle X`, and each hypothesis on the stage and
on the solve is a property of that machine against that oracle at one input. In the field semantics the parameters
of the later rounds have the law of the first ones whatever happened before (`Machine.valF_succ`, no shift of the
law), so a bound against `O` at every input serves at every step of the loop; the N3 statement needed the bound under
every noise of a shift-closed class for the same reason.

* `StageHypPSF P O J gJ S St`, `StageBillPSF P O b J St`: `StageHypPS`, `StageBillPS` against `O`.
* `SolveHypPSF P O vOp Sv θ`, `SolveBillPSF P O b Sv θ`: `SolveHypPS`, `SolveBillPS` against `O`.
* `LoopFailSpecF`, `LoopLevelSpecF`, `LoopBillSpecF`, `LoopPathSpecF`: the four conclusions of `RunSpecPS` against
  every oracle under whose law the stage and the solve meet their hypotheses; `RunSpecPSF` is the four together.

No measurability of a loss is asked: the oracle is jointly measurable by definition (`ROracle.measurable_ev`).
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.PRun

section Hyps

variable {X Θ E : Type} [MeasurableSpace X] [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

/-- The stage's hypothesis against the oracle `O`: at every centre with `J(y) ≤ C_J K²` and every held vector
`‖s‖ ≤ K`, the good event fails with probability at most `p_st`. -/
def StageHypPSF (P : PSParams) (O : ROracle X) (J : E → ℝ) (gJ : E → E) (S : Set E) (St : Machine X E E) : Prop :=
  ∀ y s : E, J y ≤ P.CJ * P.K ^ 2 → ‖s‖ ≤ P.K →
    St.olawF O y {a | ¬ StageGood P gJ S y s a} ≤ ENNReal.ofReal P.pst

/-- The stage's bill against the oracle `O`: at every centre with `J(y) ≤ C_J K²`, at most `B₀ + B₁ J(y)` in
mean. -/
def StageBillPSF (P : PSParams) (O : ROracle X) (b : X → ℝ≥0∞) (J : E → ℝ) (St : Machine X E E) : Prop :=
  ∀ y : E, J y ≤ P.CJ * P.K ^ 2 → St.ecostF O b y ≤ ENNReal.ofReal (P.B0 + P.B1 * J y)

/-- The solve's hypothesis at the parameter `θ` against the oracle `O`: at every admissible input, the output's law
is square integrable, its mean is within `c_s/K` of `vOp a s` and its second moment about `vOp a s` is at most
`c_s/K`. -/
def SolveHypPSF (P : PSParams) (O : ROracle X) (vOp : E → E → E) (Sv : Machine X (Θ × (E × E)) E) (θ : Θ) :
    Prop :=
  ∀ a s : E, ‖a‖ ≤ P.aAb → ‖s‖ ≤ P.K →
    MemLp id 2 (Sv.olawF O (θ, (a, s))) ∧
      ‖∫ v, v ∂(Sv.olawF O (θ, (a, s))) - vOp a s‖ ≤ P.cs / P.K ∧
      ∫ v, ‖v - vOp a s‖ ^ 2 ∂(Sv.olawF O (θ, (a, s))) ≤ P.cs / P.K

/-- The solve's bill at the parameter `θ` against the oracle `O`: at every admissible input, at most `B_sv` in
mean. -/
def SolveBillPSF (P : PSParams) (O : ROracle X) (b : X → ℝ≥0∞) (Sv : Machine X (Θ × (E × E)) E) (θ : Θ) :
    Prop :=
  ∀ a s : E, ‖a‖ ≤ P.aAb → ‖s‖ ≤ P.K → Sv.ecostF O b (θ, (a, s)) ≤ ENNReal.ofReal P.Bsv

end Hyps

/-- Theorem "The count" (d), (e) on the loop against a random oracle: it aborts or ends above `c_out` with probability at most
`ε_run`. -/
def LoopFailSpecF : Prop :=
  ∀ (P : PSParams) (X Θ E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace Θ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    P.Valid →
    ∀ (St : Machine X E E) (Sv : Machine X (Θ × (E × E)) E) (θ : Θ) (O : ROracle X) (J : E → ℝ) (gJ : E → E)
      (S : Set E) (ub xi0 : E) (vOp : E → E → E),
      PSFrame P J gJ S ub xi0 → VOpHyp P S ub vOp → StageHypPSF P O J gJ S St → SolveHypPSF P O vOp Sv θ →
      (loopM P St Sv).olawF O (θ, xi0) {o | o.2 = true ∨ P.cout < J o.1} ≤ ENNReal.ofReal P.epsRun

/-- Theorem "The count" (a), (b) on the loop against a random oracle: the expected level of the final iterate (frozen after an
abort) is at most `P̄/(c_A K²)`. -/
def LoopLevelSpecF : Prop :=
  ∀ (P : PSParams) (X Θ E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace Θ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    P.Valid →
    ∀ (St : Machine X E E) (Sv : Machine X (Θ × (E × E)) E) (θ : Θ) (O : ROracle X) (J : E → ℝ) (gJ : E → E)
      (S : Set E) (ub xi0 : E) (vOp : E → E → E),
      PSFrame P J gJ S ub xi0 → VOpHyp P S ub vOp → StageHypPSF P O J gJ S St → SolveHypPSF P O vOp Sv θ →
      ∫⁻ o, ENNReal.ofReal (J o.1) ∂((loopM P St Sv).olawF O (θ, xi0)) ≤ ENNReal.ofReal P.levelB

/-- Theorem "The count" (c) on the loop against a random oracle: its expected bill is at most `N (B₀ + B₁ C_y + B_sv)`. -/
def LoopBillSpecF : Prop :=
  ∀ (P : PSParams) (X Θ E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace Θ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    P.Valid →
    ∀ (St : Machine X E E) (Sv : Machine X (Θ × (E × E)) E) (θ : Θ) (O : ROracle X) (b : X → ℝ≥0∞) (J : E → ℝ)
      (gJ : E → E) (S : Set E) (ub xi0 : E) (vOp : E → E → E),
      Measurable b → PSFrame P J gJ S ub xi0 → VOpHyp P S ub vOp → StageHypPSF P O J gJ S St →
      StageBillPSF P O b J St → SolveHypPSF P O vOp Sv θ → SolveBillPSF P O b Sv θ →
      (loopM P St Sv).ecostF O b (θ, xi0) ≤ ENNReal.ofReal P.billB

/-- PATH (b) at the end of the loop against a random oracle: the final iterate, frozen after an abort, lies within
`C_ξ K` of `ū` on almost every path. -/
def LoopPathSpecF : Prop :=
  ∀ (P : PSParams) (X Θ E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace Θ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    P.Valid →
    ∀ (St : Machine X E E) (Sv : Machine X (Θ × (E × E)) E) (θ : Θ) (O : ROracle X) (J : E → ℝ) (gJ : E → E)
      (S : Set E) (ub xi0 : E),
      PSFrame P J gJ S ub xi0 →
      ∀ᵐ o ∂((loopM P St Sv).olawF O (θ, xi0)), ‖o.1 - ub‖ ≤ P.Cxi * P.K

/-- The count of the perspective run against a random oracle: Theorem "The count" (a) to (e) on the loop, and PATH (b) at its
end. -/
def RunSpecPSF : Prop := LoopFailSpecF ∧ LoopLevelSpecF ∧ LoopBillSpecF ∧ LoopPathSpecF

end BcoDim.PRun
