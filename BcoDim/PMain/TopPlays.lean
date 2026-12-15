/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Top

@[expose] public section

/-!
# The plays of the phases of the run by route PS

The bounds on the plays of every path, which weigh the plays of the later phases off a good event in the bill
(`topPS_ecostN_le`): the reference reads play `2 J N` times (`refPS_bound`), the loop `N` times a stage and a solve
(`loopM_bound`, with `stagePS_bound`, `solvePS_bound`), the final phase `2 T` times (`finalM_bound_eq`).
-/

open MeasureTheory

namespace BcoDim.PMain

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.PRun

attribute [local instance] Count.inhabE

theorem topPlays_iterM_bound {X β : Type} [MeasurableSpace X] [MeasurableSpace β] [Inhabited X]
    (R : Machine X β β) : ∀ m, (iterM R m).bound = m * R.bound
  | 0 => (zero_mul _).symm
  | m + 1 => by
    show R.bound + (iterM R m).bound = (m + 1) * R.bound
    rw [topPlays_iterM_bound R m]
    ring

/-- The plays of the final phase, `2 T`. -/
theorem finalM_bound_eq (n : ℕ) (F : FinPar) (Q : OctParams) : (finalM (E := Euc n) F Q).bound = F.T * 2 := by
  show (iterM (pairM F Q) F.T).bound + 0 = _
  rw [topPlays_iterM_bound]
  rfl

/-- The plays of the reference reads, `2 J N`. -/
theorem refPS_bound {n : ℕ} (J N : ℕ) : (refPS (n := n) J N).bound = 2 * (J * N) := by
  unfold refPS refTest
  exact pairRead_bound _ _ _

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The stage read in scaled coordinates plays as the stage. -/
theorem stagePS_bound [Inhabited E] (R : ℝ) (St : Machine E E E) : (stagePS R St).bound = St.bound := by
  show St.bound + 0 = St.bound
  rfl

omit [BorelSpace E] in
/-- The solve read at the count's input plays as the solve. -/
theorem solvePS_bound (Sv : Machine E (Persp.PSIn E E) E) : (solvePS Sv).bound = Sv.bound := rfl

/-- The plays of the loop, `N` times a stage and a solve. -/
theorem loopM_bound [FiniteDimensional ℝ E] {Θ X : Type} [MeasurableSpace Θ] [MeasurableSpace X] [Inhabited X]
    (P : PRun.PSParams) (St : Machine X E E) (Sv : Machine X (Θ × (E × E)) E) :
    (loopM P St Sv).bound = P.N * (St.bound + Sv.bound) := by
  show 0 + ((stagesM P St Sv P.N).bound + 0) = _
  rw [stagesM, Machine.seqM_bound]
  simp [PRun.stageM, PRun.liveM, PRun.stageQ, PRun.solveQ, Machine.queryStep_bound, Count.condM, Machine.pure]

end BcoDim.PMain
