/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.Spec

/-!
# The outputs of the solve as the count reads them

The decomposition `x = xs + ς̄ + ς^c` with `∫ ς^c dν = 0`; `SolveOut` passes to the image by a linear map of norm at
most one (the integral commutes with the map, which does not increase distances); the radius of (P1c) in the count's
unit `σ̂ G/R₀`, term by term: `6 t₀^{1/2} ≤ 6 K^{-1/2} σ̂ G/R₀` as `t₀ ≤ t_ς`, `c_cl ≤ t_ς D/(2 b_sv G)` as
`C_L² t₀ ≤ t_ς`, and `κ₁ D ≤ K R₀ ≤ κ₂ D` for the last two terms.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace BcoDim.Solve

section Out

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The decomposition of an output: `x = xs + ς̄ + ς^c`. -/
theorem eq_add_sbar_add_scent (ν : Measure E) (xs x : E) : x = xs + sbar ν xs + scent ν x := by
  simp only [sbar, scent]
  abel

/-- The centred part has mean zero. -/
theorem integral_scent [CompleteSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (h : Integrable id ν) :
    ∫ x, scent ν x ∂ν = 0 := by
  simp only [scent]
  rw [integral_sub (f := fun x => x) h (integrable_const _), integral_const, probReal_univ, one_smul]
  exact sub_self _

end Out

/-- `SolveOut` passes to the image by a linear map of norm at most one. -/
theorem solveOut_map : SolveOutMapSpec := by
  intro E _ _ _ _ _ V xs ν _ P hD hP h
  have hPm : Measurable P := P.continuous.measurable
  have hint : Integrable id ν := h.memLp.integrable one_le_two
  have hmean : ∫ y, y ∂(ν.map P) = P (∫ x, x ∂ν) := by
    rw [integral_map (f := fun y => y) hPm.aemeasurable aestronglyMeasurable_id]
    exact P.integral_comp_comm hint
  have hle : ∀ u : E, ‖P u‖ ≤ ‖u‖ := fun u =>
    (P.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) hP)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [memLp_map_measure_iff aestronglyMeasurable_id hPm.aemeasurable]
    exact P.comp_memLp' h.memLp
  · simp only [sbar]
    rw [hmean, ← map_sub]
    exact (mul_le_mul_of_nonneg_left (hle _) hD).trans h.bias
  · simp only [scent]
    rw [hmean, integral_map (f := fun y => ‖y - P (∫ x, x ∂ν)‖ ^ 2) hPm.aemeasurable
      ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) ?_ ?_).trans h.var
    · have h2 : MemLp (fun x => x - ∫ y, y ∂ν) 2 ν := h.memLp.sub (memLp_const _)
      exact h2.integrable_norm_pow two_ne_zero
    · refine ae_of_all _ fun x => ?_
      simp only [scent, ← map_sub]
      exact pow_le_pow_left₀ (norm_nonneg _) (hle _) 2
  · simp only [scent]
    have hS : MeasurableSet {y : E | devR V < ‖y - P (∫ x, x ∂ν)‖} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [hmean, Measure.map_apply hPm hS]
    refine (measure_mono fun x hx => ?_).trans h.tail
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← map_sub] at hx ⊢
    exact hx.trans_le (hle _)
  · have hS : MeasurableSet {y : E | ‖y - P xs‖ ≤ 2 * V.ρv + V.ccl} :=
      measurableSet_le (by fun_prop) measurable_const
    rw [ae_map_iff hPm.aemeasurable hS]
    filter_upwards [h.always] with x hx
    rw [← map_sub]
    exact (hle _).trans hx

/-- The radius of (P1c) in the count's unit `σ̂ G/R₀`. -/
theorem devR_le : DevRLeSpec := by
  intro V κ₁ κ₂ hV hA hκ₁ h1 h2
  have hG := hV.pos_G
  have hD := hV.D_pos
  have hR := hV.R0_pos
  have hσ := hV.σh_pos
  have hb := hV.bsv_pos
  have hK : (0 : ℝ) < V.K := by exact_mod_cast (show 0 < V.K by have := hV.K_pos; omega)
  have hsK : 0 < √(V.K : ℝ) := Real.sqrt_pos.2 hK
  have hCL : 0 ≤ V.CLv := by
    unfold SolveParams.CLv
    have := hV.svB_pos
    positivity
  have hAC : 1 ≤ V.svA + V.CLv := by
    unfold SolveParams.CLv
    have : 0 ≤ (1 + √2) * (V.Lsv : ℝ) := by positivity
    linarith
  have htς0 : 0 ≤ V.tς := by unfold SolveParams.tς; positivity
  have hpos : 0 < (V.svA + V.CLv) ^ 2 := by positivity
  have ht0 : V.t0 ≤ V.tς := by
    unfold SolveParams.t0
    exact div_le_self htς0 (by nlinarith)
  have hCt : V.CLv ^ 2 * V.t0 ≤ V.tς := by
    unfold SolveParams.t0
    rw [mul_div_assoc', div_le_iff₀ hpos]
    have : V.CLv ^ 2 ≤ (V.svA + V.CLv) ^ 2 := by nlinarith [hV.svA_pos]
    nlinarith
  have hsq : √V.tς = V.σh * V.G / (V.R0 * √(V.K : ℝ)) := by
    rw [show V.tς = (V.σh * V.G / (V.R0 * √(V.K : ℝ))) ^ 2 by
      unfold SolveParams.tς
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hK.le]]
    exact Real.sqrt_sq (by positivity)
  have e1 : 6 * √V.t0 ≤ 6 / √(V.K : ℝ) * (V.σh * V.G / V.R0) := by
    calc 6 * √V.t0 ≤ 6 * √V.tς := by gcongr
      _ = 6 / √(V.K : ℝ) * (V.σh * V.G / V.R0) := by rw [hsq]; field_simp
  have e2 : V.ccl ≤ V.σh / (2 * κ₁ * V.bsv) * (V.σh * V.G / V.R0) := by
    calc V.ccl = V.CLv ^ 2 * V.t0 * V.D / (2 * V.bsv * V.G) := rfl
      _ ≤ V.tς * V.D / (2 * V.bsv * V.G) := by gcongr
      _ = V.σh ^ 2 * V.G / (2 * V.bsv * V.R0) * (V.D / (V.R0 * V.K)) := by
          unfold SolveParams.tς
          field_simp
      _ ≤ V.σh ^ 2 * V.G / (2 * V.bsv * V.R0) * (1 / κ₁) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) hκ₁]
          linarith
      _ = V.σh / (2 * κ₁ * V.bsv) * (V.σh * V.G / V.R0) := by field_simp
  have e3 : V.bsv * V.G / V.D ≤ κ₂ * V.bsv / (V.σh * V.K) * (V.σh * V.G / V.R0) := by
    have hKR : 0 < V.K * V.R0 := mul_pos hK hR
    calc V.bsv * V.G / V.D = V.bsv * V.G * (1 / V.D) := by ring
      _ ≤ V.bsv * V.G * (κ₂ / (V.K * V.R0)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ hD hKR]
          linarith
      _ = κ₂ * V.bsv / (V.σh * V.K) * (V.σh * V.G / V.R0) := by field_simp
  unfold devR
  rw [add_mul, add_mul]
  linarith

end BcoDim.Solve
