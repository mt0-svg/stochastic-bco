/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Persp.Spec.Tele
public import BcoDim.Persp.RunMeas

/-!
# A run of the solve against a random oracle is measurable in its inputs

The field form of BcoDim/Persp/RunMeas.lean: the read `psEstF` is `psReadObs` composed with the observations
`O.ev θ± (R w ± W/2)`, measurable since `O.ev` is jointly measurable (no continuity of the mean is needed). The
projection, the penalty and the iteration are those of the N3 run.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

/-- The read of a run against a random oracle is jointly measurable in the state and the step's input. -/
theorem psRunMeasF_aux_est (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams)
    (O : ROracle E) (i : PSIn E F) :
    Measurable fun p : (E × ℝ × ℝ) × (E × O.Θ × O.Θ) => psEstF P O i p.1 p.2 := by
  have hF : Measurable fun q : (ℝ × E × E) × (E × ℝ × ℝ) =>
      psReadObs P q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2 := psReadObs_measurable E P
  have h1 : Measurable fun p : (E × ℝ × ℝ) × (E × O.Θ × O.Θ) => p.1.2.1 := by fun_prop
  have hinv : Measurable fun p : (E × ℝ × ℝ) × (E × O.Θ × O.Θ) => p.1.2.1⁻¹ := measurable_inv.comp h1
  have hw : Measurable fun p : (E × ℝ × ℝ) × (E × O.Θ × O.Θ) => p.1.2.1⁻¹ • p.1.1 :=
    hinv.smul (by fun_prop)
  have hW : Measurable fun p : (E × ℝ × ℝ) × (E × O.Θ × O.Θ) => p.2.1 := by fun_prop
  have hθp : Measurable fun p : (E × ℝ × ℝ) × (E × O.Θ × O.Θ) => p.2.2.1 := by fun_prop
  have hθm : Measurable fun p : (E × ℝ × ℝ) × (E × O.Θ × O.Θ) => p.2.2.2 := by fun_prop
  have hA : Measurable fun p : (E × ℝ × ℝ) × (E × O.Θ × O.Θ) =>
      P.R • (p.1.2.1⁻¹ • p.1.1) + (1 / 2 : ℝ) • p.2.1 :=
    (hw.const_smul P.R).add (hW.const_smul (1 / 2 : ℝ))
  have hB : Measurable fun p : (E × ℝ × ℝ) × (E × O.Θ × O.Θ) =>
      P.R • (p.1.2.1⁻¹ • p.1.1) - (1 / 2 : ℝ) • p.2.1 :=
    (hw.const_smul P.R).sub (hW.const_smul (1 / 2 : ℝ))
  have hYp : Measurable fun p : (E × ℝ × ℝ) × (E × O.Θ × O.Θ) =>
      O.ev p.2.2.1 (P.R • (p.1.2.1⁻¹ • p.1.1) + (1 / 2 : ℝ) • p.2.1) := O.measurable_ev.comp (hθp.prodMk hA)
  have hYm : Measurable fun p : (E × ℝ × ℝ) × (E × O.Θ × O.Θ) =>
      O.ev p.2.2.2 (P.R • (p.1.2.1⁻¹ • p.1.1) - (1 / 2 : ℝ) • p.2.1) := O.measurable_ev.comp (hθm.prodMk hB)
  have hc1 : Measurable fun _ : (E × ℝ × ℝ) × (E × O.Θ × O.Θ) => i.2.2.1 := measurable_const
  have hc2 : Measurable fun _ : (E × ℝ × ℝ) × (E × O.Θ × O.Θ) => i.2.2.2.2 := measurable_const
  exact hF.comp ((hc1.prodMk (hc2.prodMk hw)).prodMk (hW.prodMk (hYp.prodMk hYm)))

/-- The transition of a run against a random oracle is measurable in the state and the step's input. -/
theorem psRunMeasF_aux_next (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams)
    (O : ROracle E) (i : PSIn E F) (j : ℕ) (hproj : Measurable (psProj P i)) :
    Measurable fun p : (E × ℝ × ℝ) × (E × O.Θ × O.Θ) => psNextF P O i j p.1 p.2 :=
  BcoDim.Lib.measurable_sadNext (Submodule.span ℝ {i.2.2.2.2}) (est := psEstF P O i) hproj
    (psRunMeasF_aux_est E F P O i) (psRunMeas_aux_pen P) (psRunMeas_aux_dP P) P.B P.b P.ρ P.ω P.lam P.σ (P.η j)
    P.Δ0 i.2.2.2.1

/-- The state of a run against a random oracle after `n` steps is measurable in the inputs. -/
theorem psRunMeasF_aux_state (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams)
    (O : ROracle E) (i : PSIn E F) (j : ℕ) (hproj : Measurable (psProj P i)) (n : ℕ) :
    Measurable fun ξ : ℕ → E × O.Θ × O.Θ => psStateF P O i j ξ n :=
  (BcoDim.Lib.iChain_measurable (E × ℝ × ℝ) (E × O.Θ × O.Θ) (psNextF P O i j)
    (psRunMeasF_aux_next E F P O i j hproj) n).comp (measurable_const.prodMk measurable_id)

/-- A run of the solve against a random oracle is measurable in its inputs: its output, its states and its
liveness. -/
theorem psRunF_measurable : PSRunMeasSpecF := by
  intro E F _ _ _ _ _ _ _ _ _ _ P O i j hV hi
  obtain ⟨hK0, hρ, hlam⟩ := psRunMeas_aux_pos P hV
  have hproj : Measurable (psProj P i) := psRunMeas_aux_proj E F P i hK0 hρ hlam hi
  refine ⟨?_, fun n => ⟨psRunMeasF_aux_state E F P O i j hproj n, ?_⟩⟩
  · exact (BcoDim.Lib.measurable_sadOut (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.lam P.σ P.Δ0 i.2.2.2.1).comp
      (psRunMeasF_aux_state E F P O i j hproj (P.Nst j))
  · exact (BcoDim.Lib.measurable_sadLive (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.lam P.σ P.Δ0).comp
      (psRunMeasF_aux_state E F P O i j hproj n)

end BcoDim.Persp
