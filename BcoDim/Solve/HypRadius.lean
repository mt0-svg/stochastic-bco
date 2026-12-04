/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.HypProx

/-!
# The radius of the solve's prox point (the radius lemma of the solve on the origin's event)

At a minimiser `y` of `solveObj` with `a ∈ S^⊥`, `ĉ ∈ S`, `M ≥ f⋆` and `κ_f/λ'² ≥ 0`, comparing with the point
`v' = -ε^{-1/2} ĉ`, where the query is `o` (`prox_radius_le`): `‖a - y‖² ≤ ‖a‖² + ‖ĉ‖²/ε + 2 (κ_f/λ'²)(M(o) - f⋆)`, hence
`‖y‖ ≤ a_max + (a_max² + c_max²/ε + 2 (κ_f/λ'²) L)^{1/2}` when `‖a‖ ≤ a_max`, `‖ĉ‖ ≤ c_max` and `M(o) - f⋆ ≤ L`.
-/

public section

open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Count

namespace BcoDim.Solve

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At `v' = -(ε^{-1/2} ĉ)` the query of the solve's objective is `o`: `v' ∈ S`, so `v' - Π_S v' = 0`,
and `ĉ/ε + ε^{-1/2} v' = 0`. -/
private lemma radius_query_neg (S : Submodule ℝ E) (M : E → ℝ) (o : E) (lam ε : ℝ) (hε : 0 < ε)
    {c : E} (hc : c ∈ S) :
    M (o + lam • (ε⁻¹ • c + (-((√ε)⁻¹ • c) - S.starProjection (-((√ε)⁻¹ • c))) +
      (√ε)⁻¹ • S.starProjection (-((√ε)⁻¹ • c)))) = M o := by
  have hv : -((√ε)⁻¹ • c) ∈ S := S.neg_mem (S.smul_mem _ hc)
  have hinv : (√ε)⁻¹ * (√ε)⁻¹ = ε⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hε.le]
  rw [Submodule.starProjection_eq_self_iff.2 hv, sub_self, add_zero]
  have h0 : ε⁻¹ • c + (√ε)⁻¹ • -((√ε)⁻¹ • c) = 0 := by
    rw [smul_neg, smul_smul, hinv, add_neg_cancel]
  rw [h0, smul_zero, add_zero]

omit [FiniteDimensional ℝ E] in
/-- The squared norm of `-(ε^{-1/2} ĉ)` is `‖ĉ‖²/ε`. -/
private lemma radius_norm_sq_neg (ε : ℝ) (hε : 0 < ε) (c : E) :
    ‖-((√ε)⁻¹ • c)‖ ^ 2 = ‖c‖ ^ 2 / ε := by
  rw [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hε.le]
  ring

omit [FiniteDimensional ℝ E] in
/-- For `v ∈ S` and `a ∈ S^⊥`, `‖v - a‖² = ‖v‖² + ‖a‖²`. -/
private lemma radius_norm_sub_sq {S : Submodule ℝ E} {a v : E} (ha : a ∈ Sᗮ) (hv : v ∈ S) :
    ‖v - a‖ ^ 2 = ‖v‖ ^ 2 + ‖a‖ ^ 2 := by
  rw [norm_sub_sq_real, Submodule.inner_right_of_mem_orthogonal hv ha]
  ring

/-- The radius of the solve's prox point. -/
theorem norm_le_of_isMin_solveObj (S : Submodule ℝ E) {M : E → ℝ} (o : E) {lam κf ε fs amax cmax L : ℝ}
    (hε : 0 < ε) (hk : 0 ≤ κf / lam ^ 2) {a c : E} (ha : a ∈ Sᗮ) (hc : c ∈ S) (hfs : ∀ x, fs ≤ M x)
    (haM : ‖a‖ ≤ amax) (hcM : ‖c‖ ≤ cmax) (hL : M o - fs ≤ L) {y : E}
    (hy : ∀ z, solveObj S M o lam κf ε a c y ≤ solveObj S M o lam κf ε a c z) :
    ‖y‖ ≤ amax + √(amax ^ 2 + cmax ^ 2 / ε + 2 * (κf / lam ^ 2) * L) := by
  obtain ⟨h1, h2, -⟩ := prox_radius_le E
    (fun z => κf / lam ^ 2 *
      M (o + lam • (ε⁻¹ • c + (z - S.starProjection z) + (√ε)⁻¹ • S.starProjection z)))
    a y (-((√ε)⁻¹ • c)) (κf / lam ^ 2 * fs)
    (fun z => mul_le_mul_of_nonneg_left (hfs _) hk)
    (fun z => by
      have h := hy z
      unfold solveObj at h
      exact h)
  have hv : -((√ε)⁻¹ • c) ∈ S := S.neg_mem (S.smul_mem _ hc)
  have hq : κf / lam ^ 2 *
      M (o + lam • (ε⁻¹ • c + (-((√ε)⁻¹ • c) - S.starProjection (-((√ε)⁻¹ • c))) +
        (√ε)⁻¹ • S.starProjection (-((√ε)⁻¹ • c)))) = κf / lam ^ 2 * M o := by
    rw [radius_query_neg S M o lam ε hε hc]
  have hnorm : ‖-((√ε)⁻¹ • c) - a‖ ^ 2 = ‖-((√ε)⁻¹ • c)‖ ^ 2 + ‖a‖ ^ 2 :=
    radius_norm_sub_sq ha hv
  rw [radius_norm_sq_neg ε hε c] at hnorm
  have hbound : κf / lam ^ 2 * M o - κf / lam ^ 2 * fs ≤ κf / lam ^ 2 * L := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left hL hk
  have hc2 : ‖c‖ ^ 2 / ε ≤ cmax ^ 2 / ε :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg c) hcM 2) hε.le
  have ha2 : ‖a‖ ^ 2 ≤ amax ^ 2 := pow_le_pow_left₀ (norm_nonneg a) haM 2
  have hsq : ‖a - y‖ ^ 2 ≤ amax ^ 2 + cmax ^ 2 / ε + 2 * (κf / lam ^ 2) * L := by
    linarith
  have hdist : ‖a - y‖ ≤ √(amax ^ 2 + cmax ^ 2 / ε + 2 * (κf / lam ^ 2) * L) := by
    calc ‖a - y‖ = √(‖a - y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hsq
  linarith
/-- The discarded part of the solve's prox point: `‖a - y‖ ≤ (a_max² + c_max²/ε + 2 (κ_f/λ'²) L)^{1/2}`. -/
theorem norm_sub_le_of_isMin_solveObj (S : Submodule ℝ E) {M : E → ℝ} (o : E) {lam κf ε fs amax cmax L : ℝ}
    (hε : 0 < ε) (hk : 0 ≤ κf / lam ^ 2) {a c : E} (ha : a ∈ Sᗮ) (hc : c ∈ S) (hfs : ∀ x, fs ≤ M x)
    (haM : ‖a‖ ≤ amax) (hcM : ‖c‖ ≤ cmax) (hL : M o - fs ≤ L) {y : E}
    (hy : ∀ z, solveObj S M o lam κf ε a c y ≤ solveObj S M o lam κf ε a c z) :
    ‖a - y‖ ≤ √(amax ^ 2 + cmax ^ 2 / ε + 2 * (κf / lam ^ 2) * L) := by
  obtain ⟨h1, -, -⟩ := prox_radius_le E
    (fun z => κf / lam ^ 2 *
      M (o + lam • (ε⁻¹ • c + (z - S.starProjection z) + (√ε)⁻¹ • S.starProjection z)))
    a y (-((√ε)⁻¹ • c)) (κf / lam ^ 2 * fs)
    (fun z => mul_le_mul_of_nonneg_left (hfs _) hk) (fun z => hy z)
  have hv : -((√ε)⁻¹ • c) ∈ S := S.neg_mem (S.smul_mem _ hc)
  have hnorm : ‖-((√ε)⁻¹ • c) - a‖ ^ 2 = ‖-((√ε)⁻¹ • c)‖ ^ 2 + ‖a‖ ^ 2 := radius_norm_sub_sq ha hv
  rw [radius_norm_sq_neg ε hε c] at hnorm
  rw [radius_query_neg S M o lam ε hε hc] at h1
  have hbound : κf / lam ^ 2 * M o - κf / lam ^ 2 * fs ≤ κf / lam ^ 2 * L := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left hL hk
  have hc2 : ‖c‖ ^ 2 / ε ≤ cmax ^ 2 / ε :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg c) hcM 2) hε.le
  have ha2 : ‖a‖ ^ 2 ≤ amax ^ 2 := pow_le_pow_left₀ (norm_nonneg a) haM 2
  have hsq : ‖a - y‖ ^ 2 ≤ amax ^ 2 + cmax ^ 2 / ε + 2 * (κf / lam ^ 2) * L := by
    linarith
  calc ‖a - y‖ = √(‖a - y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt hsq

/-- The level of the solve's prox point's query (the radius lemma of the solve, item (c)):
`(κ_f/λ'²)(M(y*) - M(o)) ≤ a_max²/2 + c_max²/(2ε)`. -/
theorem level_le_of_isMin_solveObj (S : Submodule ℝ E) {M : E → ℝ} (o : E) {lam κf ε amax cmax : ℝ}
    (hε : 0 < ε) {a c : E} (ha : a ∈ Sᗮ) (hc : c ∈ S) (haM : ‖a‖ ≤ amax) (hcM : ‖c‖ ≤ cmax) {y : E}
    (hy : ∀ z, solveObj S M o lam κf ε a c y ≤ solveObj S M o lam κf ε a c z) :
    κf / lam ^ 2 * (M (o + lam • (ε⁻¹ • c + (y - S.starProjection y) + (√ε)⁻¹ • S.starProjection y)) - M o) ≤
      amax ^ 2 / 2 + cmax ^ 2 / (2 * ε) := by
  have h := hy (-((√ε)⁻¹ • c))
  unfold solveObj at h
  rw [radius_query_neg S M o lam ε hε hc] at h
  have hv : -((√ε)⁻¹ • c) ∈ S := S.neg_mem (S.smul_mem _ hc)
  have hnorm : ‖-((√ε)⁻¹ • c) - a‖ ^ 2 = ‖-((√ε)⁻¹ • c)‖ ^ 2 + ‖a‖ ^ 2 := radius_norm_sub_sq ha hv
  rw [radius_norm_sq_neg ε hε c] at hnorm
  rw [hnorm] at h
  have hc2 : ‖c‖ ^ 2 / ε ≤ cmax ^ 2 / ε :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg c) hcM 2) hε.le
  have ha2 : ‖a‖ ^ 2 ≤ amax ^ 2 := pow_le_pow_left₀ (norm_nonneg a) haM 2
  have hy0 : 0 ≤ ‖y - a‖ ^ 2 := sq_nonneg _
  have e : cmax ^ 2 / (2 * ε) = cmax ^ 2 / ε / 2 := by ring
  rw [e]
  nlinarith

end BcoDim.Solve
