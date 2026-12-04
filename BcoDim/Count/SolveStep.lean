/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.RunParts
public import BcoDim.Count.SolveMoments
public import BcoDim.Count.TruncMean
public import BcoDim.Count.Bennett

/-!
# One stage of the ledgers from the solve's facts

`solveStep_bounds` proves `SolveStepSpec`. From `SolveOutC` the solve's error `x - xs` has bias `β = b_sv G/D` and
second moment `m = β² + t_ς` (`integral_norm_sub_sq_le`). The event `‖x - xs‖ > r` lies in the vote's tail
`‖ς^c‖ > ℓ_B σ̂ G/R₀` since `r ≥ ℓ_B σ̂ G/R₀ + β`, so it has measure at most `p_v`. The truncated increments
`truncInner` and `truncSq` are bounded and square integrable with the moments of `truncIncr_moments`, and their
mean under `truncInner` is at most `γ ‖w‖ (β + (m p_v)^{1/2})` (`integral_truncInner_le`). Bennett's one-step bound
(`lintegral_exp_mul_le_of_le`) then gives the two exponential moments.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Count

/-- One stage of the ledgers: the solve's event, and the exponential moments of the truncated increments at the
ledgers' constants `β = b_sv G/D` and `m = β² + t_ς`. -/
theorem solveStep_bounds : SolveStepSpec := by
  intro C E _ _ _ _ _ ν xs w γ r W t h hD hpv hr
  have hprob : IsProbabilityMeasure ν := h.prob
  have hsbar : ‖Solve.sbar ν xs‖ ≤ C.bsv * C.G / C.D := by
    rw [le_div_iff₀ hD]
    linarith [h.bias]
  have hβ0 : 0 ≤ C.bsv * C.G / C.D := le_trans (norm_nonneg _) hsbar
  have htau0 : 0 ≤ C.tς := le_trans (integral_nonneg fun x => by positivity) h.var
  have hm0 : 0 ≤ (C.bsv * C.G / C.D) ^ 2 + C.tς := add_nonneg (sq_nonneg _) htau0
  have hsq := integral_norm_sub_sq_le E ν xs (C.bsv * C.G / C.D) C.tς h.memLp hsbar h.var
  have htail : ν {x | r < ‖x - xs‖} ≤ ENNReal.ofReal C.pv := by
    refine le_trans (measure_mono ?_) h.tail
    intro x hx
    have hx' : r < ‖x - xs‖ := hx
    have hsplit : x - xs = Solve.scent ν x + Solve.sbar ν xs := by
      unfold Solve.scent Solve.sbar
      abel
    have h1 : ‖x - xs‖ ≤ ‖Solve.scent ν x‖ + ‖Solve.sbar ν xs‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    show C.ℓB * C.σh * C.G / C.R0 < ‖Solve.scent ν x‖
    linarith
  refine ⟨htail, ?_, ?_⟩
  · intro hγ ht hWw hpos
    have hW0 : 0 ≤ W := le_trans (norm_nonneg w) hWw
    have hr0 : 0 ≤ r := by
      by_contra hneg
      have hneg' : r < 0 := not_le.mp hneg
      nlinarith [mul_nonneg hγ hW0, hneg']
    have M := truncIncr_moments E ν xs w γ r ((C.bsv * C.G / C.D) ^ 2 + C.tς) hγ hr0 h.memLp hsq.2
    obtain ⟨M1, M2, M3, M4, -, -, -, -, -⟩ := M
    have hT := integral_truncInner_le E ν xs w γ r (C.ℓB * C.σh * C.G / C.R0) (C.bsv * C.G / C.D)
      ((C.bsv * C.G / C.D) ^ 2 + C.tς) C.pv hγ hpv h.memLp hsbar hsq.2 h.tail hr
    have hS : 0 ≤ C.bsv * C.G / C.D + √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv) :=
      add_nonneg hβ0 (Real.sqrt_nonneg _)
    have hc : ∫ x, truncInner γ r w xs x ∂ν ≤
        γ * W * (C.bsv * C.G / C.D + √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv)) :=
      hT.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWw hγ) hS)
    have hv : ∫ x, truncInner γ r w xs x ^ 2 ∂ν ≤
        γ ^ 2 * W ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς) :=
      M4.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hWw 2) (sq_nonneg γ)) hm0)
    have hae : ∀ᵐ x ∂ν, truncInner γ r w xs x ≤ γ * W * r :=
      ae_of_all _ fun x =>
        (M1 x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWw hγ) hr0)
    exact lintegral_exp_mul_le_of_le E ν (truncInner γ r w xs) (γ * W * r)
      (γ * W * (C.bsv * C.G / C.D + √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv)))
      (γ ^ 2 * W ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς)) t hpos ht M2 M3 hae hc hv
  · intro hγ ht hr0 hpos
    have M := truncIncr_moments E ν xs w γ r ((C.bsv * C.G / C.D) ^ 2 + C.tς) hγ hr0 h.memLp hsq.2
    obtain ⟨-, -, -, -, M5, M6, M7, M8, M9⟩ := M
    exact lintegral_exp_mul_le_of_le E ν (truncSq γ r xs) (γ * r ^ 2)
      (γ * ((C.bsv * C.G / C.D) ^ 2 + C.tς)) (γ ^ 2 * r ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς))
      t hpos ht M6 M7 (ae_of_all _ fun x => M5 x) M8 M9

end BcoDim.Count
