/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Read

/-!
# The read from the observations is measurable

`psReadObs_measurable : PSReadMeasSpec`. The screen is an intersection of five sets cut out by measurable
inequalities, and the read is an `if` between a continuous branch and a constant branch, so it is measurable.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace BcoDim.Persp

/-- A set cut out by `|f a| ≤ c` is measurable when `f` is. -/
theorem psReadMeas_aux_abs_le {α : Type} [MeasurableSpace α] (f : α → ℝ) (c : ℝ) (hf : Measurable f) :
    MeasurableSet {a : α | |f a| ≤ c} :=
  measurableSet_le (continuous_abs.measurable.comp hf) measurable_const

/-- A set cut out by `|⟪f a, v a⟫| ≤ c` is measurable when `f` and `v` are. -/
theorem psReadMeas_aux_inner_abs_le {α : Type} [MeasurableSpace α] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (f v : α → E)
    (c : ℝ) (hf : Measurable f) (hv : Measurable v) : MeasurableSet {a : α | |⟪f a, v a⟫| ≤ c} :=
  psReadMeas_aux_abs_le (fun a => ⟪f a, v a⟫) c (hf.inner hv)

/-- The read from the observations is measurable. -/
theorem psReadObs_measurable : PSReadMeasSpec := by
  intro E i1 i2 i3 i4 i5 P
  have hfref : Measurable fun p : (ℝ × E × E) × (E × ℝ × ℝ) => p.1.1 := by fun_prop
  have hs : Measurable fun p : (ℝ × E × E) × (E × ℝ × ℝ) => p.1.2.1 := by fun_prop
  have hw : Measurable fun p : (ℝ × E × E) × (E × ℝ × ℝ) => p.1.2.2 := by fun_prop
  have hW : Measurable fun p : (ℝ × E × E) × (E × ℝ × ℝ) => p.2.1 := by fun_prop
  have hYp : Measurable fun p : (ℝ × E × E) × (E × ℝ × ℝ) => p.2.2.1 := by fun_prop
  have hYm : Measurable fun p : (ℝ × E × E) × (E × ℝ × ℝ) => p.2.2.2 := by fun_prop
  have hus : Measurable fun p : (ℝ × E × E) × (E × ℝ × ℝ) => ‖p.1.2.1‖⁻¹ • p.1.2.1 := by fun_prop
  have huw : Measurable fun p : (ℝ × E × E) × (E × ℝ × ℝ) => ‖p.1.2.2‖⁻¹ • p.1.2.2 := by fun_prop
  have hC1 : MeasurableSet {p : (ℝ × E × E) × (E × ℝ × ℝ) | ‖p.2.1‖ ^ 2 ≤
      (P.d : ℝ) + 2 * √((P.d : ℝ) * P.t) + 2 * P.t} :=
    measurableSet_le (hW.norm.pow_const 2) measurable_const
  have hC2 : MeasurableSet {p : (ℝ × E × E) × (E × ℝ × ℝ) | |⟪p.2.1, ‖p.1.2.1‖⁻¹ • p.1.2.1⟫| ≤
      √(2 * P.t)} :=
    psReadMeas_aux_inner_abs_le _ _ _ hW hus
  have hC3 : MeasurableSet {p : (ℝ × E × E) × (E × ℝ × ℝ) | |⟪p.2.1, ‖p.1.2.2‖⁻¹ • p.1.2.2⟫| ≤
      √(2 * P.t)} :=
    psReadMeas_aux_inner_abs_le _ _ _ hW huw
  have hC4 : MeasurableSet {p : (ℝ × E × E) × (E × ℝ × ℝ) | |p.2.2.1 - p.2.2.2| ≤ P.B1} :=
    psReadMeas_aux_abs_le _ _ (hYp.sub hYm)
  have hC5 : MeasurableSet {p : (ℝ × E × E) × (E × ℝ × ℝ) | |(p.2.2.1 + p.2.2.2) / 2 - p.1.1| ≤ P.B2} :=
    psReadMeas_aux_abs_le _ _ (((hYp.add hYm).div_const 2).sub hfref)
  have hscreen : MeasurableSet {p : (ℝ × E × E) × (E × ℝ × ℝ) |
      psScreenObs P p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2} := by
    unfold psScreenObs
    simp only [Set.ofPred_and]
    exact hC1.inter (hC2.inter (hC3.inter (hC4.inter hC5)))
  have hbr : Measurable fun p : (ℝ × E × E) × (E × ℝ × ℝ) =>
      ((((p.2.2.1 + p.2.2.2) / 2 - p.1.1) / P.h), (P.R / P.h * (p.2.2.1 - p.2.2.2)) • p.2.1) := by
    have hc : Continuous fun p : (ℝ × E × E) × (E × ℝ × ℝ) =>
        ((((p.2.2.1 + p.2.2.2) / 2 - p.1.1) / P.h), (P.R / P.h * (p.2.2.1 - p.2.2.2)) • p.2.1) := by
      fun_prop
    exact hc.measurable
  unfold psReadObs
  exact Measurable.ite hscreen hbr measurable_const

end BcoDim.Persp
