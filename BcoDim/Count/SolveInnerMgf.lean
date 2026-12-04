/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.LedgerParts
public import BcoDim.Count.SolveMoments
public import BcoDim.Count.TruncMean
public import BcoDim.Count.Bennett

/-!
# The exponential moment of the truncated increment under the solve's law

`solveInner_mgf` proves `SolveInnerMgfSpec`, the variant of `solveStep_bounds` in which Bennett's bound takes a range
`b ≥ γ W r` and a variance `v ≥ γ² W² m` given by the hypotheses. The mean (`integral_truncInner_le`) and the second
moment (`truncIncr_moments`, `integral_norm_sub_sq_le`) are those of `solveStep_bounds`, each chained with the
hypothesis on `b` or `v`, and the one-step bound (`lintegral_exp_mul_le_of_le`) gives the exponential moment.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Count

/-- The exponential moment of the truncated increment `truncInner γ r w xs` under the solve's law, at the ledgers'
constants `β = b_sv G/D` and `m = β² + t_ς`, with range `b` and variance `v` (Bennett's bound). -/
theorem solveInner_mgf : SolveInnerMgfSpec := by
  intro C E _ _ _ _ _ ν xs w γ r W b v t h hD hpv hr hγ ht hr0 hWw hgb hpos hvs
  have hprob : IsProbabilityMeasure ν := h.prob
  have hsbar : ‖Solve.sbar ν xs‖ ≤ C.bsv * C.G / C.D := by
    rw [le_div_iff₀ hD]
    linarith [h.bias]
  have hβ0 : 0 ≤ C.bsv * C.G / C.D := le_trans (norm_nonneg _) hsbar
  have htau0 : 0 ≤ C.tς := le_trans (integral_nonneg fun x => by positivity) h.var
  have hm0 : 0 ≤ (C.bsv * C.G / C.D) ^ 2 + C.tς := add_nonneg (sq_nonneg _) htau0
  have hsq := integral_norm_sub_sq_le E ν xs (C.bsv * C.G / C.D) C.tς h.memLp hsbar h.var
  have M := truncIncr_moments E ν xs w γ r ((C.bsv * C.G / C.D) ^ 2 + C.tς) hγ hr0 h.memLp hsq.2
  obtain ⟨M1, M2, M3, M4, -, -, -, -, -⟩ := M
  have hT := integral_truncInner_le E ν xs w γ r (C.ℓB * C.σh * C.G / C.R0) (C.bsv * C.G / C.D)
    ((C.bsv * C.G / C.D) ^ 2 + C.tς) C.pv hγ hpv h.memLp hsbar hsq.2 h.tail hr
  have hS : 0 ≤ C.bsv * C.G / C.D + √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv) :=
    add_nonneg hβ0 (Real.sqrt_nonneg _)
  have hc : ∫ x, truncInner γ r w xs x ∂ν ≤
      γ * W * (C.bsv * C.G / C.D + √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv)) :=
    hT.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWw hγ) hS)
  have hv : ∫ x, truncInner γ r w xs x ^ 2 ∂ν ≤ v :=
    (M4.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hWw 2) (sq_nonneg γ)) hm0)).trans hvs
  have hae0 : ∀ᵐ x ∂ν, truncInner γ r w xs x ≤ γ * W * r :=
    ae_of_all _ fun x =>
      (M1 x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWw hγ) hr0)
  have hae : ∀ᵐ x ∂ν, truncInner γ r w xs x ≤ b :=
    hae0.mono fun x hx => hx.trans hgb
  exact lintegral_exp_mul_le_of_le E ν (truncInner γ r w xs) b
    (γ * W * (C.bsv * C.G / C.D + √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv))) v t hpos ht M2 M3 hae hc hv

end BcoDim.Count
