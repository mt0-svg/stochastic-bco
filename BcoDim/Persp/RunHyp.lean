/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.RunPen
public import BcoDim.Persp.RunRows
public import BcoDim.Persp.RunMeas
public import BcoDim.Persp.Kernel
public import BcoDim.Lib.StochApprox.Saddle.Sad
public import BcoDim.Lib.StochApprox.Saddle.SadAux
public import BcoDim.Lib.StochApprox.Saddle.Level
public import BcoDim.Lib.Convex.Persp.Min
public import BcoDim.Stage.BatchUla.Bill
public import BcoDim.Stage.BatchUla.Contract

/-!
# Lemma "Moments of the estimate", SAD, CAP and PROJ at the solve's parameters

`psRunHyp_of : PSReadSpec → PSRowsBoundSpec → PSRowsSqSpec → PSRunHypSpec`. At a level satisfying (C_j), the run of
the solve meets `BcoDim.Lib.SadRunHyp`:

* the saddle point: the minimiser `u⋆ = perspMin ...` of problem (1) (`perspMin_spec`, with the problem's data
  `psPerspData`) and the `q⋆` of Lemma "The point x⋆" (`BcoDim.Lib.sad`); the start is within `Δ₀` of it (`BcoDim.Lib.sad_dist`);
* the projection: `psProj` is the exact projection on the cone since `|m| ≤ C_m < C_E` (`BcoDim.Lib.sadProj_spec`);
* Lemma "Moments of the estimate": at an alive state `x = (p, z, q)` with `w = p/z` in the cut, the rows of a step are bounded by
  `PSRowsBoundSpec` and `PSRowsSqSpec` with the read's bounds of Lemma "One read" (`PSReadSpec`), which gives `Γ` and `V`;
  the bias is `PSRowsBiasSpec` with the read's biases, which gives `β`; the value read's bias is `β_M`;
* Lemma CAP: a read's value is at most `B + (B₂ + 1)/h ≤ B + H₁ ≤ B + P'(2)` (screen and `B ≥ M(0) ≥ -1/h`),
  `P'(2) - P'(q) ≤ (1 + ℓ²H₁)(2 - q)`, and `η_j (λ + 3Δ₀)(1 + ℓ²H₁) ≤ σ` is (C_j).

The constants of the rows match those of `PSParams` through `ρ^{-1/2} = K c_ρ^{-1/2}` and `σ^{-1} = K³/c_σ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

/-! ### The data of problem (1) and the line `U` -/

/-- The hypotheses `PerspData` of problem (1) for the cut and the kernel of the solve. -/
theorem psPerspData {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams)
    (hP : P.Valid) {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F} (hH : PSHyp P φ b fs i) :
    PerspData (psCut P i.1 i.2.1) (psM P φ i.2.2.1) P.pen P.B P.b P.ρ P.ω P.lam (3 / 2) := by
  have hK : (0 : ℝ) < P.K := by have := hP.K_ge; exact_mod_cast (show 0 < P.K by omega)
  have hh := hP.h_pos
  have hsc := Count.smoothed_convexOn (by positivity : (0 : ℝ) ≤ 5 / 2 * ‖i.2.1‖) (psKernel_lip hH) hH.convex (1 / 2)
  have hell : 2 ≤ P.ell := le_max_left _ _
  have hm : ‖i.1‖ < P.CE := lt_of_le_of_lt hH.m_le hP.Cm_lt
  have hK0 : 0 ≤ P.CK * (P.K : ℝ) := by have := hP.CK_ge; positivity
  refine
    { cut_convex := psRunMeas_aux_cut_convex E F P i.1 i.2.1, cut_compact := ?_,
      zero_mem := psRunMeas_aux_zero_mem E F P i.1 i.2.1 hK0 hm,
      M_convex := ?_, M_cont := (psM_continuous hH).continuousOn, M_zero := hH.level_le, P_zero := ?_,
      P_nonneg := fun q hq => psRunParams_aux_pen_nonneg P q hq.1, P_one := ?_,
      b_nonneg := hP.b_pos.le, ρ_pos := ?_, ω_pos := hP.ω_pos, lam_pos := ?_ }
  · refine Metric.isCompact_of_isClosed_isBounded (psRunMeas_aux_cut_closed E F P i.1 i.2.1) ?_
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := P.CK * P.K)).subset fun w hw => ?_
    rw [mem_closedBall_zero_iff]
    exact hw.1
  · refine ⟨psRunMeas_aux_cut_convex E F P i.1 i.2.1, fun x _ y _ a b ha hb hab => ?_⟩
    unfold psM
    have e : P.R • (a • x + b • y) = a • (P.R • x) + b • (P.R • y) := by
      rw [smul_add, smul_comm P.R a x, smul_comm P.R b y]
    rw [e]
    have hc := hsc.2 (Set.mem_univ (P.R • x)) (Set.mem_univ (P.R • y)) ha hb hab
    simp only [smul_eq_mul] at hc ⊢
    rw [div_le_iff₀ hh]
    have e2 : (a * ((Count.smoothed φ (1 / 2) (P.R • x) - i.2.2.1) / P.h) +
        b * ((Count.smoothed φ (1 / 2) (P.R • y) - i.2.2.1) / P.h)) * P.h =
        a * Count.smoothed φ (1 / 2) (P.R • x) + b * Count.smoothed φ (1 / 2) (P.R • y) - (a + b) * i.2.2.1 := by
      field_simp
      ring
    rw [e2, hab]
    linarith
  · show (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ P.ell = 0
    rw [zero_pow (show P.ell ≠ 0 by omega)]
    norm_num
  · show (1 : ℝ) ^ 2 / 2 + (1 : ℝ) ^ P.ell ≤ 3 / 2
    norm_num
  · show 0 < P.cρ / (P.K : ℝ) ^ 2
    exact div_pos hP.cρ_pos (by positivity)
  · show 0 < 1 / (P.K : ℝ)
    positivity

/-- The projection on the line of `s`: `‖Π_U v‖ = |⟪v, s/‖s‖⟫|`. -/
theorem psRunHyp_aux_projU {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (s v : E) : ‖(Submodule.span ℝ {s}).starProjection v‖ = |⟪v, ‖s‖⁻¹ • s⟫| := by
  rw [Submodule.starProjection_singleton]
  by_cases hs : s = 0
  · simp [hs]
  · have hn : 0 < ‖s‖ := norm_pos_iff.2 hs
    rw [norm_smul, real_inner_smul_right, Real.norm_eq_abs]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [real_inner_comm s v, abs_div, abs_mul, abs_of_pos (inv_pos.2 hn),
      abs_of_pos (by positivity : (0 : ℝ) < ‖s‖ ^ 2)]
    field_simp

/-- The unit vector of `s` has norm at most `1`. -/
theorem psRunHyp_aux_unit_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : E) :
    ‖‖s‖⁻¹ • s‖ ≤ 1 := by
  by_cases hs : s = 0
  · simp [hs]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hs)]

/-- An alive state: `‖Π_V p‖ ≤ 3Δ₀`, `ρ ‖Π_U p‖² ≤ (3Δ₀)²` and `z ≤ λ + 3Δ₀`. -/
theorem psRunHyp_aux_state {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) {ρ σ lam Δ0 : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hΔ : 0 ≤ Δ0) (x : E × ℝ × ℝ)
    (hN : sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) :
    ‖Uᗮ.starProjection x.1‖ ≤ 3 * Δ0 ∧ ρ * ‖U.starProjection x.1‖ ^ 2 ≤ (3 * Δ0) ^ 2 ∧ x.2.1 ≤ lam + 3 * Δ0 := by
  have e : sadNormSq U ρ σ (x - sadStart lam) =
      ‖Uᗮ.starProjection x.1‖ ^ 2 + ρ * ‖U.starProjection x.1‖ ^ 2 + (x.2.1 - lam) ^ 2 + σ * x.2.2 ^ 2 := by
    unfold sadNormSq sadStart
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
  rw [e] at hN
  have t1 : 0 ≤ ‖Uᗮ.starProjection x.1‖ ^ 2 := by positivity
  have t2 : 0 ≤ ρ * ‖U.starProjection x.1‖ ^ 2 := by positivity
  have t3 : 0 ≤ (x.2.1 - lam) ^ 2 := sq_nonneg _
  have t4 : 0 ≤ σ * x.2.2 ^ 2 := by positivity
  have h3 : 0 ≤ 3 * Δ0 := by linarith
  refine ⟨?_, by linarith, ?_⟩
  · exact (abs_le_of_sq_le_sq' (show ‖Uᗮ.starProjection x.1‖ ^ 2 ≤ (3 * Δ0) ^ 2 by linarith) h3).2
  · have := (abs_le_of_sq_le_sq' (show (x.2.1 - lam) ^ 2 ≤ (3 * Δ0) ^ 2 by linarith) h3).2
    linarith

/-! ### The constants -/

/-- `K > 0`. -/
theorem psRunHyp_aux_K_pos (P : PSParams) (hP : P.Valid) : (0 : ℝ) < P.K := by
  have := hP.K_ge
  exact_mod_cast (show 0 < P.K by omega)

/-- `ρ^{1/2} = c_ρ^{1/2}/K`. -/
theorem psRunHyp_aux_sqrt_ρ (P : PSParams) (hP : P.Valid) : √P.ρ = √P.cρ / P.K := by
  have hK := psRunHyp_aux_K_pos P hP
  unfold PSParams.ρ
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hK.le]

/-- `σ = c_σ/K³`. -/
theorem psRunHyp_aux_σ (P : PSParams) (hP : P.Valid) : P.σ = P.cσ / (P.K : ℝ) ^ 3 := by
  have hK := psRunHyp_aux_K_pos P hP
  unfold PSParams.σ PSParams.lam
  field_simp

/-- `σ^{1/2} = c_σ^{1/2}/K^{3/2}`. -/
theorem psRunHyp_aux_sqrt_σ (P : PSParams) (hP : P.Valid) : √P.σ = √P.cσ / (P.K : ℝ) ^ (3 / 2 : ℝ) := by
  have hK := psRunHyp_aux_K_pos P hP
  rw [psRunHyp_aux_σ P hP, Real.sqrt_div' _ (by positivity)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hK.le]
  norm_num

/-- The almost sure bound of Lemma "Moments of the estimate" is `Γ²`. -/
theorem psRunHyp_aux_Γ (P : PSParams) (hP : P.Valid) :
    (3 * P.Δ0 + P.Ca + 2 * (P.R / P.h * P.B1 * (√(P.d : ℝ) + √(2 * P.t)))) ^ 2 +
        (3 * P.Δ0 + 2 * (P.R / P.h * P.B1 * √(2 * P.t)) / √P.ρ) ^ 2 +
        (P.Z + 1 + (2 + 4 * P.H1) + 2 * P.H1 + 2 * (P.R / P.h * P.B1 * √(2 * P.t) * (P.CK * P.K))) ^ 2 +
        P.Z ^ 2 / P.σ * (P.H1 + (2 + 2 * (P.ell : ℝ) * P.H1)) ^ 2 = P.Γ ^ 2 := by
  have hK := psRunHyp_aux_K_pos P hP
  have hcσ := hP.cσ_pos
  have e2 : 2 * (P.R / P.h * P.B1 * √(2 * P.t)) / √P.ρ = 2 * P.R * P.K / (P.h * √P.cρ) * P.B1 * √(2 * P.t) := by
    rw [psRunHyp_aux_sqrt_ρ P hP, div_div_eq_mul_div]
    ring
  have e4 : P.Z ^ 2 / P.σ = P.Z ^ 2 * (P.K : ℝ) ^ 3 / P.cσ := by
    rw [psRunHyp_aux_σ P hP, div_div_eq_mul_div]
  unfold PSParams.Γ
  rw [Real.sq_sqrt (by positivity), e2, e4]
  ring

/-- The second moment of Lemma "Moments of the estimate" is at most `V`. -/
theorem psRunHyp_aux_V (P : PSParams) (hP : P.Valid) (a1 a2 a3 a4 : ℝ)
    (h1 : a1 ≤ 15 * P.d * P.R ^ 2 / P.h ^ 2) (h2 : a2 ≤ 15 * P.R ^ 2 / P.h ^ 2) (h3 : a3 ≤ (P.HM + 1 / P.h) ^ 2)
    (h4 : a4 ≤ 15 * P.R ^ 2 * (P.CK * P.K) ^ 2 / P.h ^ 2) :
    2 * (3 * P.Δ0 + P.Ca) ^ 2 + 2 * (3 * P.Δ0) ^ 2 + 4 * ((P.Z + 1) ^ 2 + (2 + 4 * P.H1) ^ 2) +
        2 * P.Z ^ 2 / P.σ * (2 + 2 * (P.ell : ℝ) * P.H1) ^ 2 +
        8 * a1 + 8 / P.ρ * a2 + (16 + 2 * P.Z ^ 2 / P.σ) * a3 + 16 * a4 ≤ P.V := by
  have hK := psRunHyp_aux_K_pos P hP
  have hcσ := hP.cσ_pos
  have hcρ := hP.cρ_pos
  have hρ : 0 < P.ρ := by unfold PSParams.ρ; positivity
  have hσ : 0 < P.σ := by rw [psRunHyp_aux_σ P hP]; positivity
  have c2 : 0 ≤ 8 / P.ρ := by positivity
  have c3 : 0 ≤ 16 + 2 * P.Z ^ 2 / P.σ := by positivity
  have k2 := mul_le_mul_of_nonneg_left h2 c2
  have k3 := mul_le_mul_of_nonneg_left h3 c3
  have e2 : 8 / P.ρ = 8 * (P.K : ℝ) ^ 2 / P.cρ := by
    unfold PSParams.ρ
    rw [div_div_eq_mul_div]
  have e3 : 2 * P.Z ^ 2 / P.σ = 2 * P.Z ^ 2 * (P.K : ℝ) ^ 3 / P.cσ := by
    rw [psRunHyp_aux_σ P hP, div_div_eq_mul_div]
  have hV : 2 * (3 * P.Δ0 + P.Ca) ^ 2 + 2 * (3 * P.Δ0) ^ 2 + 4 * ((P.Z + 1) ^ 2 + (2 + 4 * P.H1) ^ 2) +
      2 * P.Z ^ 2 / P.σ * (2 + 2 * (P.ell : ℝ) * P.H1) ^ 2 + 8 * (15 * P.d * P.R ^ 2 / P.h ^ 2) +
      8 / P.ρ * (15 * P.R ^ 2 / P.h ^ 2) + (16 + 2 * P.Z ^ 2 / P.σ) * (P.HM + 1 / P.h) ^ 2 +
      16 * (15 * P.R ^ 2 * (P.CK * P.K) ^ 2 / P.h ^ 2) = P.V := by
    rw [e2, e3]
    unfold PSParams.V
    ring
  linarith

/-- The bias of Lemma "Moments of the estimate" is `β`. -/
theorem psRunHyp_aux_β (P : PSParams) (hP : P.Valid) :
    2 * (√15 * P.R * √P.δtr / P.h) * (1 + 1 / √P.ρ) + 2 * P.βM + 2 * (√15 * P.R * √P.δtr / P.h) * (P.CK * P.K) +
      P.Z * P.βM / √P.σ = P.β := by
  have e1 : 1 / √P.ρ = (P.K : ℝ) / √P.cρ := by rw [psRunHyp_aux_sqrt_ρ P hP, one_div_div]
  have e2 : P.Z * P.βM / √P.σ = P.Z * P.βM * (P.K : ℝ) ^ (3 / 2 : ℝ) / √P.cσ := by
    rw [psRunHyp_aux_sqrt_σ P hP, div_div_eq_mul_div]
  rw [e1, e2]
  unfold PSParams.β PSParams.Qβ PSParams.βM
  ring

/-! ### The read: Lemma CAP and the integrals -/

/-- A read's value is at most `B + (B₂ + 1)/h`, and within `B₂/h + |B|` of `B`. -/
theorem psRunHyp_aux_read {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : PSParams}
    (hP : P.Valid) {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F} (hH : PSHyp P φ b fs i)
    (x ξ : E × ℝ × ℝ) :
    (psEst P φ i x ξ).1 - P.B ≤ (P.B2 + 1) / P.h ∧ |(psEst P φ i x ξ).1 - P.B| ≤ P.B2 / P.h + |P.B| := by
  have hh := hP.h_pos
  have hB2 : 0 ≤ P.B2 := by
    unfold PSParams.B2
    have := Real.sqrt_nonneg P.t
    linarith [hP.CE_ge]
  have hF : fs ≤ Count.smoothed φ (1 / 2) (P.R • (0 : E)) :=
    Stage.le_smoothed (by positivity : (0 : ℝ) ≤ 5 / 2 * ‖i.2.1‖) (psKernel_lip hH) hH.ge _ _
  have hfr := (abs_le.1 hH.fref).2
  have hM0 : -1 / P.h ≤ psM P φ i.2.2.1 0 := by
    unfold psM
    rw [div_le_div_iff_of_pos_right hh]
    linarith
  have hB : -1 / P.h ≤ P.B := hM0.trans hH.level_le
  unfold psEst psRead psReadObs
  split_ifs with hs
  · have h5 := abs_le.1 hs.2.2.2.2
    set Y := (φ (P.R • (x.2.1⁻¹ • x.1) + (1 / 2 : ℝ) • ξ.1) + ξ.2.1 +
      (φ (P.R • (x.2.1⁻¹ • x.1) - (1 / 2 : ℝ) • ξ.1) + ξ.2.2)) / 2 - i.2.2.1 with hY
    have hY1 : Y / P.h ≤ P.B2 / P.h := div_le_div_of_nonneg_right h5.2 hh.le
    have hY2 : -(P.B2 / P.h) ≤ Y / P.h := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right h5.1 hh.le
    have e : (P.B2 + 1) / P.h = P.B2 / P.h + 1 / P.h := add_div _ _ _
    have e' : -1 / P.h = -(1 / P.h) := neg_div _ _
    refine ⟨by linarith, ?_⟩
    have := neg_abs_le P.B
    have := le_abs_self P.B
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp only [sub_self, abs_zero]
    exact ⟨by positivity, by positivity⟩

/-- `∫ (c₀ + Σ cₖ fₖ) = c₀ + Σ cₖ ∫ fₖ` for three integrable functions under a probability measure. -/
theorem psRunHyp_aux_int3 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f1 f2 f3 : α → ℝ} (h1 : Integrable f1 μ) (h2 : Integrable f2 μ) (h3 : Integrable f3 μ) (c0 c1 c2 c3 : ℝ) :
    ∫ x, (c0 + c1 * f1 x + c2 * f2 x + c3 * f3 x) ∂μ =
      c0 + c1 * ∫ x, f1 x ∂μ + c2 * ∫ x, f2 x ∂μ + c3 * ∫ x, f3 x ∂μ := by
  have i1 : Integrable (fun x => c0 + c1 * f1 x) μ := (integrable_const c0).add (h1.const_mul c1)
  have i2 : Integrable (fun x => c0 + c1 * f1 x + c2 * f2 x) μ := i1.add (h2.const_mul c2)
  rw [integral_add (f := fun x => c0 + c1 * f1 x + c2 * f2 x) (g := fun x => c3 * f3 x) i2 (h3.const_mul c3),
    integral_add (f := fun x => c0 + c1 * f1 x) (g := fun x => c2 * f2 x) i1 (h2.const_mul c2),
    integral_add (f := fun _ => c0) (g := fun x => c1 * f1 x) (integrable_const c0) (h1.const_mul c1),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, integral_const_mul]

/-- `∫ (c₀ + Σ cₖ fₖ) = c₀ + Σ cₖ ∫ fₖ` for four integrable functions under a probability measure. -/
theorem psRunHyp_aux_int4 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f1 f2 f3 f4 : α → ℝ} (h1 : Integrable f1 μ) (h2 : Integrable f2 μ) (h3 : Integrable f3 μ)
    (h4 : Integrable f4 μ) (c0 c1 c2 c3 c4 : ℝ) :
    ∫ x, (c0 + c1 * f1 x + c2 * f2 x + c3 * f3 x + c4 * f4 x) ∂μ =
      c0 + c1 * ∫ x, f1 x ∂μ + c2 * ∫ x, f2 x ∂μ + c3 * ∫ x, f3 x ∂μ + c4 * ∫ x, f4 x ∂μ := by
  have i3 : Integrable (fun x => c0 + c1 * f1 x + c2 * f2 x + c3 * f3 x) μ :=
    (((integrable_const c0).add (h1.const_mul c1)).add (h2.const_mul c2)).add (h3.const_mul c3)
  rw [integral_add (f := fun x => c0 + c1 * f1 x + c2 * f2 x + c3 * f3 x) (g := fun x => c4 * f4 x) i3
    (h4.const_mul c4), psRunHyp_aux_int3 μ h1 h2 h3, integral_const_mul]

/-- A measurable function bounded by `C` has an integrable square under a finite measure. -/
theorem psRunHyp_aux_int_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) : Integrable (fun x => f x ^ 2) μ :=
  sadLevel_integrable (hf.pow_const 2) (C ^ 2) fun x => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2

/-- The frame oracle is continuous (it is Lipschitz by (S2)). -/
theorem psRunHyp_aux_cont {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : PSParams}
    {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F} (hH : PSHyp P φ b fs i) : Continuous φ :=
  (LipschitzWith.of_dist_le_mul (K := ⟨5 / 2 * ‖i.2.1‖, by positivity⟩) fun x y => by
    rw [Real.dist_eq, dist_eq_norm]
    exact psKernel_lip hH x y).continuous

/-- The pairing of a step with `y` is affine in the read `(M̃, m̃)`, with the same `Π_V`, `Π_U` parts as the mean
field `F`. -/
theorem psRunHyp_aux_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) (M : E → ℝ) (gM : E → E) (pen dP : ℝ → ℝ) (B b ρ ω : ℝ) (a : E) (x : E × ℝ × ℝ)
    (r : ℝ × E) (y : E × ℝ × ℝ) :
    sadPair (sadG U pen dP B b ρ ω a x r) y =
      (sadPair (sadF U M gM pen dP B b ρ ω a x) y - x.2.2 * ⟪gM (x.2.1⁻¹ • x.1), y.1⟫ -
          (x.2.2 * y.2.1 - x.2.1 * y.2.2) * M (x.2.1⁻¹ • x.1) +
          x.2.2 * y.2.1 * ⟪gM (x.2.1⁻¹ • x.1), x.2.1⁻¹ • x.1⟫) +
        x.2.2 * ⟪r.2, y.1⟫ + (x.2.2 * y.2.1 - x.2.1 * y.2.2) * r.1 +
        -(x.2.2 * y.2.1) * ⟪r.2, x.2.1⁻¹ • x.1⟫ := by
  unfold sadPair sadG sadF
  simp only [inner_add_left, real_inner_smul_left]
  ring

/-- An alive state of the run: `0 ≤ z ≤ Z`, the bounds of `p` in the metric, and `w = p/z` in the cut. -/
theorem psRunHyp_aux_alive {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : PSParams} (hP : P.Valid) (i : PSIn E F)
    (x : E × ℝ × ℝ) (hx : (x.1, x.2.1) ∈ perspCone (psCut P i.1 i.2.1) P.lam)
    (hN : sadNormSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ (x - sadStart P.lam) ≤ (3 * P.Δ0) ^ 2) :
    0 ≤ x.2.1 ∧ x.2.1 ≤ P.Z ∧ ‖(Submodule.span ℝ {i.2.2.2.2})ᗮ.starProjection x.1‖ ≤ 3 * P.Δ0 ∧
      P.ρ * ‖(Submodule.span ℝ {i.2.2.2.2}).starProjection x.1‖ ^ 2 ≤ (3 * P.Δ0) ^ 2 ∧
      x.2.1⁻¹ • x.1 ∈ psCut P i.1 i.2.1 ∧ ‖x.2.1⁻¹ • x.1‖ ≤ P.CK * P.K := by
  obtain ⟨hlam, hρ, hσ, hΔ, -⟩ := psParam_pos P hP
  obtain ⟨h1, h2, h3⟩ := psRunHyp_aux_state (Submodule.span ℝ {i.2.2.2.2}) hρ.le hσ.le hΔ.le x hN
  exact ⟨hlam.le.trans hx.1, by unfold PSParams.Z; exact h3, h1, h2, hx.2, hx.2.1⟩

/-- Lemma "Moments of the estimate", the second moment: at an alive state the step's mean square in the dual metric is at most `V`. -/
theorem psRunHyp_second (hRead : PSReadSpec) {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {P : PSParams} (hP : P.Valid)
    (hd : Module.finrank ℝ E = P.d) {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F} (hH : PSHyp P φ b fs i)
    {ν ν' : ProbabilityMeasure ℝ} (hν : ν ∈ subG1Laws) (hν' : ν' ∈ subG1Laws) (x : E × ℝ × ℝ)
    (hx : (x.1, x.2.1) ∈ perspCone (psCut P i.1 i.2.1) P.lam) (hq : x.2.2 ∈ Set.Icc (0 : ℝ) 2)
    (hN : sadNormSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ (x - sadStart P.lam) ≤ (3 * P.Δ0) ^ 2) :
    ∫ ξ, sadDualSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ
      (sadG (Submodule.span ℝ {i.2.2.2.2}) P.pen (psDP P) P.B P.b P.ρ P.ω i.2.2.2.1 x (psEst P φ i x ξ))
        ∂psStepLaw ν ν' ≤ P.V := by
  have : IsProbabilityMeasure (psStepLaw ν ν' : Measure (E × ℝ × ℝ)) := by unfold psStepLaw; infer_instance
  obtain ⟨hz0, hzZ, hV, hUp, hwc, hwn⟩ := psRunHyp_aux_alive hP i x hx hN
  obtain ⟨-, hVs, -, hGs, hGu, hab, hgn, hgs, hgw⟩ :=
    hRead E F P φ b fs i (x.2.1⁻¹ • x.1) ν ν' hP hd hH hwc hν hν'
  obtain ⟨hlam, hρ, hσ, hΔ, -⟩ := psParam_pos P hP
  obtain ⟨-, -, hpen, hdp, -, -⟩ := psPen_facts P hP
  have hφc : Continuous φ := psRunHyp_aux_cont hH
  have h0 := (psRunMeas_aux_est E F P φ i hφc).comp (measurable_prodMk_left (x := x))
  have hr : Measurable fun ξ => psEst P φ i x ξ := h0
  have m1 : Measurable fun ξ => ‖(psEst P φ i x ξ).2‖ := hr.snd.norm
  have m2 : Measurable fun ξ => ⟪(psEst P φ i x ξ).2, ‖i.2.2.2.2‖⁻¹ • i.2.2.2.2⟫ := hr.snd.inner measurable_const
  have m3 : Measurable fun ξ => (psEst P φ i x ξ).1 - P.B := hr.fst.sub_const _
  have m4 : Measurable fun ξ => ⟪(psEst P φ i x ξ).2, x.2.1⁻¹ • x.1⟫ := hr.snd.inner measurable_const
  have i1 := psRunHyp_aux_int_sq (μ := psStepLaw ν ν') m1 _ (fun ξ => by rw [abs_norm]; exact hgn ξ)
  have i2 := psRunHyp_aux_int_sq (μ := psStepLaw ν ν') m2 _ (fun ξ => hgs ξ)
  have i3 := psRunHyp_aux_int_sq (μ := psStepLaw ν ν') m3 _ (fun ξ => hab ξ)
  have i4 := psRunHyp_aux_int_sq (μ := psStepLaw ν ν') m4 _ (fun ξ => hgw ξ)
  have hgi := psRunHyp_aux_int4 (psStepLaw ν ν') i1 i2 i3 i4
    (2 * (3 * P.Δ0 + P.Ca) ^ 2 + 2 * (3 * P.Δ0) ^ 2 + 4 * ((P.Z + 1) ^ 2 + (2 + 4 * P.H1) ^ 2) +
      2 * P.Z ^ 2 / P.σ * (2 + 2 * (P.ell : ℝ) * P.H1) ^ 2) 8 (8 / P.ρ) (16 + 2 * P.Z ^ 2 / P.σ) 16
  have hint : Integrable (fun ξ => (2 * (3 * P.Δ0 + P.Ca) ^ 2 + 2 * (3 * P.Δ0) ^ 2 +
      4 * ((P.Z + 1) ^ 2 + (2 + 4 * P.H1) ^ 2) + 2 * P.Z ^ 2 / P.σ * (2 + 2 * (P.ell : ℝ) * P.H1) ^ 2) +
      8 * ‖(psEst P φ i x ξ).2‖ ^ 2 + 8 / P.ρ * ⟪(psEst P φ i x ξ).2, ‖i.2.2.2.2‖⁻¹ • i.2.2.2.2⟫ ^ 2 +
      (16 + 2 * P.Z ^ 2 / P.σ) * ((psEst P φ i x ξ).1 - P.B) ^ 2 +
      16 * ⟪(psEst P φ i x ξ).2, x.2.1⁻¹ • x.1⟫ ^ 2) (psStepLaw ν ν') :=
    ((((integrable_const _).add (i1.const_mul _)).add (i2.const_mul _)).add (i3.const_mul _)).add (i4.const_mul _)
  have hpt : ∀ ξ, sadDualSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ
      (sadG (Submodule.span ℝ {i.2.2.2.2}) P.pen (psDP P) P.B P.b P.ρ P.ω i.2.2.2.1 x (psEst P φ i x ξ)) ≤
      (2 * (3 * P.Δ0 + P.Ca) ^ 2 + 2 * (3 * P.Δ0) ^ 2 +
      4 * ((P.Z + 1) ^ 2 + (2 + 4 * P.H1) ^ 2) + 2 * P.Z ^ 2 / P.σ * (2 + 2 * (P.ell : ℝ) * P.H1) ^ 2) +
      8 * ‖(psEst P φ i x ξ).2‖ ^ 2 + 8 / P.ρ * ⟪(psEst P φ i x ξ).2, ‖i.2.2.2.2‖⁻¹ • i.2.2.2.2⟫ ^ 2 +
      (16 + 2 * P.Z ^ 2 / P.σ) * ((psEst P φ i x ξ).1 - P.B) ^ 2 +
      16 * ⟪(psEst P φ i x ξ).2, x.2.1⁻¹ • x.1⟫ ^ 2 := fun ξ => by
    have hrow := psRows_sq E (Submodule.span ℝ {i.2.2.2.2}) P.pen (psDP P) P.B P.b P.ρ P.ω P.σ P.Δ0 P.Ca P.Z
      (2 + 4 * P.H1) (2 + 2 * (P.ell : ℝ) * P.H1) i.2.2.2.1 x (psEst P φ i x ξ) hρ hσ hP.ω_pos.le hP.ω_le
      hP.b_pos.le hP.b_le hz0 hzZ hq.1 hq.2 hV hUp hH.a_le (hpen x.2.2 hq).1 (hpen x.2.2 hq).2
      (by rw [abs_of_nonneg (hdp x.2.2 hq).1]; exact (hdp x.2.2 hq).2)
    rw [psRunHyp_aux_projU, sq_abs] at hrow
    exact hrow.trans (le_of_eq (by ring))
  have hu : ‖‖i.2.2.2.2‖⁻¹ • i.2.2.2.2‖ ^ 2 ≤ 1 := by
    have := psRunHyp_aux_unit_le i.2.2.2.2
    have := norm_nonneg (‖i.2.2.2.2‖⁻¹ • i.2.2.2.2)
    nlinarith
  have hh2 : 0 < P.h ^ 2 := by have := hP.h_pos; positivity
  have a2 : ∫ ξ, ⟪(psEst P φ i x ξ).2, ‖i.2.2.2.2‖⁻¹ • i.2.2.2.2⟫ ^ 2 ∂psStepLaw ν ν' ≤ 15 * P.R ^ 2 / P.h ^ 2 := by
    refine (hGu _).trans ?_
    rw [div_le_div_iff_of_pos_right hh2]
    nlinarith [sq_nonneg P.R]
  have a4 : ∫ ξ, ⟪(psEst P φ i x ξ).2, x.2.1⁻¹ • x.1⟫ ^ 2 ∂psStepLaw ν ν' ≤
      15 * P.R ^ 2 * (P.CK * P.K) ^ 2 / P.h ^ 2 := by
    refine (hGu _).trans ?_
    rw [div_le_div_iff_of_pos_right hh2]
    have := pow_le_pow_left₀ (norm_nonneg _) hwn 2
    nlinarith [sq_nonneg P.R]
  have hfin := psRunHyp_aux_V P hP _ _ _ _ hGs a2 hVs a4
  calc ∫ ξ, sadDualSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ
        (sadG (Submodule.span ℝ {i.2.2.2.2}) P.pen (psDP P) P.B P.b P.ρ P.ω i.2.2.2.1 x (psEst P φ i x ξ))
          ∂psStepLaw ν ν'
      ≤ ∫ ξ, ((2 * (3 * P.Δ0 + P.Ca) ^ 2 + 2 * (3 * P.Δ0) ^ 2 +
          4 * ((P.Z + 1) ^ 2 + (2 + 4 * P.H1) ^ 2) + 2 * P.Z ^ 2 / P.σ * (2 + 2 * (P.ell : ℝ) * P.H1) ^ 2) +
          8 * ‖(psEst P φ i x ξ).2‖ ^ 2 + 8 / P.ρ * ⟪(psEst P φ i x ξ).2, ‖i.2.2.2.2‖⁻¹ • i.2.2.2.2⟫ ^ 2 +
          (16 + 2 * P.Z ^ 2 / P.σ) * ((psEst P φ i x ξ).1 - P.B) ^ 2 +
          16 * ⟪(psEst P φ i x ξ).2, x.2.1⁻¹ • x.1⟫ ^ 2) ∂psStepLaw ν ν' :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => sadDualSq_nonneg _ hρ.le hσ.le _) hint
          (Filter.Eventually.of_forall hpt)
    _ = _ := hgi
    _ ≤ P.V := hfin

/-- Lemma "Moments of the estimate", the almost sure bound: at an alive state a step is at most `Γ` in the dual metric. -/
theorem psRunHyp_bound (hRead : PSReadSpec) {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {P : PSParams} (hP : P.Valid)
    (hd : Module.finrank ℝ E = P.d) {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F} (hH : PSHyp P φ b fs i)
    {ν ν' : ProbabilityMeasure ℝ} (hν : ν ∈ subG1Laws) (hν' : ν' ∈ subG1Laws) (x : E × ℝ × ℝ)
    (hx : (x.1, x.2.1) ∈ perspCone (psCut P i.1 i.2.1) P.lam) (hq : x.2.2 ∈ Set.Icc (0 : ℝ) 2)
    (hN : sadNormSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ (x - sadStart P.lam) ≤ (3 * P.Δ0) ^ 2)
    (ξ : E × ℝ × ℝ) :
    sadDualSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ
      (sadG (Submodule.span ℝ {i.2.2.2.2}) P.pen (psDP P) P.B P.b P.ρ P.ω i.2.2.2.1 x (psEst P φ i x ξ)) ≤
      P.Γ ^ 2 := by
  obtain ⟨hz0, hzZ, hV, hUp, hwc, hwn⟩ := psRunHyp_aux_alive hP i x hx hN
  obtain ⟨-, -, -, -, -, hab, hgn, hgs, hgw⟩ :=
    hRead E F P φ b fs i (x.2.1⁻¹ • x.1) ν ν' hP hd hH hwc hν hν'
  obtain ⟨hlam, hρ, hσ, hΔ, -⟩ := psParam_pos P hP
  obtain ⟨-, -, hpen, hdp, -, -⟩ := psPen_facts P hP
  have hB1 : 0 ≤ P.B1 := by unfold PSParams.B1; positivity
  have hc : 0 ≤ P.R / P.h * P.B1 * √(2 * P.t) :=
    mul_nonneg (mul_nonneg (div_nonneg (zero_le_one.trans hP.R_ge) hP.h_pos.le) hB1) (Real.sqrt_nonneg _)
  have hU : ‖(Submodule.span ℝ {i.2.2.2.2}).starProjection (psEst P φ i x ξ).2‖ ≤
      P.R / P.h * P.B1 * √(2 * P.t) := by
    rw [psRunHyp_aux_projU]
    exact hgs ξ
  have hW : |⟪(psEst P φ i x ξ).2, x.2.1⁻¹ • x.1⟫| ≤ P.R / P.h * P.B1 * √(2 * P.t) * (P.CK * P.K) :=
    (hgw ξ).trans (mul_le_mul_of_nonneg_left hwn hc)
  have hrow := psRows_bound E (Submodule.span ℝ {i.2.2.2.2}) P.pen (psDP P) P.B P.b P.ρ P.ω P.σ P.Δ0 P.Ca P.Z
    (2 + 4 * P.H1) (2 + 2 * (P.ell : ℝ) * P.H1) P.H1 (P.R / P.h * P.B1 * (√(P.d : ℝ) + √(2 * P.t)))
    (P.R / P.h * P.B1 * √(2 * P.t)) (P.R / P.h * P.B1 * √(2 * P.t) * (P.CK * P.K)) i.2.2.2.1 x
    (psEst P φ i x ξ) hρ hσ hP.ω_pos.le hP.ω_le hP.b_pos.le hP.b_le hz0 hzZ hq.1 hq.2 hV hUp hH.a_le
    (hpen x.2.2 hq).1 (hpen x.2.2 hq).2 (by rw [abs_of_nonneg (hdp x.2.2 hq).1]; exact (hdp x.2.2 hq).2)
    (hab ξ) (hgn ξ) hU hW
  exact hrow.trans (le_of_eq (psRunHyp_aux_Γ P hP))

/-- Lemma "Moments of the estimate", the bias: at an alive state the step's mean, paired with `y`, is within `β ‖y‖` of the field. -/
theorem psRunHyp_bias (hRead : PSReadSpec) {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {P : PSParams} (hP : P.Valid)
    (hd : Module.finrank ℝ E = P.d) {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F} (hH : PSHyp P φ b fs i)
    {ν ν' : ProbabilityMeasure ℝ} (hν : ν ∈ subG1Laws) (hν' : ν' ∈ subG1Laws) (x : E × ℝ × ℝ)
    (hx : (x.1, x.2.1) ∈ perspCone (psCut P i.1 i.2.1) P.lam) (hq : x.2.2 ∈ Set.Icc (0 : ℝ) 2)
    (hN : sadNormSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ (x - sadStart P.lam) ≤ (3 * P.Δ0) ^ 2)
    (y : E × ℝ × ℝ) :
    |∫ ξ, sadPair (sadG (Submodule.span ℝ {i.2.2.2.2}) P.pen (psDP P) P.B P.b P.ρ P.ω i.2.2.2.1 x
        (psEst P φ i x ξ)) y ∂psStepLaw ν ν' -
      sadPair (sadF (Submodule.span ℝ {i.2.2.2.2}) (psM P φ i.2.2.1) (psGM P φ) P.pen (psDP P) P.B P.b P.ρ P.ω
        i.2.2.2.1 x) y| ≤ P.β * √(sadNormSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ y) := by
  have : IsProbabilityMeasure (psStepLaw ν ν' : Measure (E × ℝ × ℝ)) := by unfold psStepLaw; infer_instance
  obtain ⟨hz0, hzZ, -, -, hwc, hwn⟩ := psRunHyp_aux_alive hP i x hx hN
  obtain ⟨hVb, -, hGb, -, -, hab, hgn, -, hgw⟩ :=
    hRead E F P φ b fs i (x.2.1⁻¹ • x.1) ν ν' hP hd hH hwc hν hν'
  obtain ⟨hlam, hρ, hσ, hΔ, -⟩ := psParam_pos P hP
  have h0 := (psRunMeas_aux_est E F P φ i (psRunHyp_aux_cont hH)).comp (measurable_prodMk_left (x := x))
  have hr : Measurable fun ξ => psEst P φ i x ξ := h0
  have m1 : Measurable fun ξ => ⟪(psEst P φ i x ξ).2, y.1⟫ := hr.snd.inner measurable_const
  have m2 : Measurable fun ξ => (psEst P φ i x ξ).1 := hr.fst
  have m3 : Measurable fun ξ => ⟪(psEst P φ i x ξ).2, x.2.1⁻¹ • x.1⟫ := hr.snd.inner measurable_const
  have i1 : Integrable (fun ξ => ⟪(psEst P φ i x ξ).2, y.1⟫) (psStepLaw ν ν') :=
    sadLevel_integrable m1 _ fun ξ =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hgn ξ) (norm_nonneg _))
  have i2 : Integrable (fun ξ => (psEst P φ i x ξ).1) (psStepLaw ν ν') :=
    sadLevel_integrable m2 (P.H1 + |P.B|) fun ξ => by
      have h1 := hab ξ
      have h2 := abs_sub_abs_le_abs_sub (psEst P φ i x ξ).1 P.B
      have h3 : |(psEst P φ i x ξ).1 - P.B| ≤ P.H1 := h1
      linarith
  have i3 : Integrable (fun ξ => ⟪(psEst P φ i x ξ).2, x.2.1⁻¹ • x.1⟫) (psStepLaw ν ν') :=
    sadLevel_integrable m3 _ fun ξ => hgw ξ
  have e : ∫ ξ, sadPair (sadG (Submodule.span ℝ {i.2.2.2.2}) P.pen (psDP P) P.B P.b P.ρ P.ω i.2.2.2.1 x
        (psEst P φ i x ξ)) y ∂psStepLaw ν ν' =
      ∫ ξ, ((sadPair (sadF (Submodule.span ℝ {i.2.2.2.2}) (psM P φ i.2.2.1) (psGM P φ) P.pen (psDP P) P.B P.b
          P.ρ P.ω i.2.2.2.1 x) y - x.2.2 * ⟪psGM P φ (x.2.1⁻¹ • x.1), y.1⟫ -
          (x.2.2 * y.2.1 - x.2.1 * y.2.2) * psM P φ i.2.2.1 (x.2.1⁻¹ • x.1) +
          x.2.2 * y.2.1 * ⟪psGM P φ (x.2.1⁻¹ • x.1), x.2.1⁻¹ • x.1⟫) +
        x.2.2 * ⟪(psEst P φ i x ξ).2, y.1⟫ + (x.2.2 * y.2.1 - x.2.1 * y.2.2) * (psEst P φ i x ξ).1 +
        -(x.2.2 * y.2.1) * ⟪(psEst P φ i x ξ).2, x.2.1⁻¹ • x.1⟫) ∂psStepLaw ν ν' :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
      psRunHyp_aux_pair (Submodule.span ℝ {i.2.2.2.2}) (psM P φ i.2.2.1) (psGM P φ) P.pen (psDP P) P.B P.b P.ρ
        P.ω i.2.2.2.1 x (psEst P φ i x ξ) y)
  have e2 := e.trans (psRunHyp_aux_int3 (psStepLaw ν ν') i1 i2 i3 _ _ _ _)
  have hc1 : 0 ≤ √15 * P.R * √P.δtr / P.h :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hP.R_ge)) (Real.sqrt_nonneg _))
      hP.h_pos.le
  have hG : 0 ≤ P.CK * (P.K : ℝ) := mul_nonneg (zero_le_one.trans hP.CK_ge) (Nat.cast_nonneg _)
  have hA1 : |∫ ξ, ⟪(psEst P φ i x ξ).2, y.1⟫ ∂psStepLaw ν ν' - ⟪psGM P φ (x.2.1⁻¹ • x.1), y.1⟫| ≤
      √15 * P.R * √P.δtr / P.h * ‖y.1‖ := (hGb y.1).trans (le_of_eq (by ring))
  have hA3 : |∫ ξ, ⟪(psEst P φ i x ξ).2, x.2.1⁻¹ • x.1⟫ ∂psStepLaw ν ν' -
      ⟪psGM P φ (x.2.1⁻¹ • x.1), x.2.1⁻¹ • x.1⟫| ≤ √15 * P.R * √P.δtr / P.h * (P.CK * P.K) := by
    refine (hGb _).trans ?_
    rw [show √15 * P.R * ‖x.2.1⁻¹ • x.1‖ * √P.δtr / P.h = √15 * P.R * √P.δtr / P.h * ‖x.2.1⁻¹ • x.1‖ by ring]
    exact mul_le_mul_of_nonneg_left hwn hc1
  have hA2 : |∫ ξ, (psEst P φ i x ξ).1 ∂psStepLaw ν ν' - psM P φ i.2.2.1 (x.2.1⁻¹ • x.1)| ≤ P.βM := hVb
  have hb := psRows_bias E (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.σ x.2.1 x.2.2 P.Z (√15 * P.R * √P.δtr / P.h) P.βM
    (P.CK * P.K) _ _ _ y hρ hσ hz0 hzZ hq.1 hq.2 hc1 hG hA1 hA2 hA3
  rw [psRunHyp_aux_β P hP] at hb
  rw [e2]
  refine le_of_eq_of_le ?_ hb
  congr 1
  ring

/-! ### The assembly -/

/-- The kernel's gradient `psGM` is continuous. -/
theorem psRunHyp_aux_gM_cont {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : PSParams}
    {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F} (hH : PSHyp P φ b fs i) : Continuous (psGM P φ) := by
  have hL : (0 : ℝ) ≤ 5 / 2 * ‖i.2.1‖ := by positivity
  have hsg : Continuous (Stage.steinGrad φ (1 / 2)) := by
    have hK : 0 ≤ √(2 / Real.pi) * (5 / 2 * ‖i.2.1‖) / (1 / 2) := by positivity
    refine (LipschitzWith.of_dist_le_mul (K := ⟨_, hK⟩) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    exact Stage.steinGrad_lip hL (psKernel_lip hH) (by norm_num) x y
  unfold psGM
  exact (hsg.comp (continuous_const_smul P.R)).const_smul (P.R / P.h)

/-- `ω σ ≤ λ ≤ 1` and `σ ≤ 1`. -/
theorem psRunHyp_aux_small (P : PSParams) (hP : P.Valid) : P.lam ≤ 1 ∧ P.σ ≤ 1 ∧ P.ω * P.σ ≤ P.lam := by
  have hK : (8 : ℝ) ≤ P.K := psLevels_aux_K_ge P hP
  have hlam0 : 0 < P.lam := psLevels_aux_lam_pos P hP
  have hlam1 : P.lam ≤ 1 := by
    unfold PSParams.lam
    rw [div_le_one (by linarith)]
    linarith
  have h3 : P.lam ^ 3 ≤ P.lam := pow_le_of_le_one hlam0.le hlam1 (by norm_num)
  have hσ0 : 0 ≤ P.σ := by unfold PSParams.σ; have := hP.cσ_pos; positivity
  have hσl : P.σ ≤ P.lam := by
    unfold PSParams.σ
    have := hP.cσ_le
    have : 0 ≤ P.lam ^ 3 := by positivity
    nlinarith
  refine ⟨hlam1, hσl.trans hlam1, ?_⟩
  have := hP.ω_le
  nlinarith [hP.ω_pos]

/-- **Lemma "Moments of the estimate", SAD, CAP and PROJ at the solve's parameters**: at a level satisfying (C_j), the run of the
solve meets `SadRunHyp` at the saddle point whose `(p, z)` part is the minimiser of problem (1). -/
theorem psRunHyp_of (hRead : PSReadSpec) : PSRunHypSpec := by
  intro E F _ _ _ _ _ _ _ _ _ _ P φ b fs i j νA νB hP hd hH hνA hνB hC
  obtain ⟨hlam, hρ, hσ, hΔ, -, -, -, hβ0, -, -, -, hj⟩ := psParam_pos P hP
  obtain ⟨-, -, hη0, hηω, -⟩ := hj j
  obtain ⟨hderiv, hstrong, -, -, hH1dp, hcap⟩ := psPen_facts P hP
  obtain ⟨hlam1, hσ1, hωσ⟩ := psRunHyp_aux_small P hP
  have hD := psPerspData P hP hH
  have hm : ‖i.1‖ < P.CE := lt_of_le_of_lt hH.m_le hP.Cm_lt
  have hK0 : 0 ≤ P.CK * (P.K : ℝ) := mul_nonneg (zero_le_one.trans hP.CK_ge) (Nat.cast_nonneg _)
  have hcl := psRunMeas_aux_cut_closed E F P i.1 i.2.1
  have hcv := psRunMeas_aux_cut_convex E F P i.1 i.2.1
  have h0 := psRunMeas_aux_zero_mem E F P i.1 i.2.1 hK0 hm
  -- the minimiser of problem (1)
  have hex := (perspMin_spec E (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psM P φ i.2.2.1) P.pen P.B P.b
    P.ρ P.ω P.lam (3 / 2) i.2.2.2.1 hD).exists
  have hu : perspMin (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psM P φ i.2.2.1) P.pen P.B P.b P.ρ P.ω
      P.lam i.2.2.2.1 ∈ perspCone (psCut P i.1 i.2.1) P.lam ∧
      ∀ y ∈ perspCone (psCut P i.1 i.2.1) P.lam,
        perspObj (Submodule.span ℝ {i.2.2.2.2}) (psM P φ i.2.2.1) P.pen P.B P.b P.ρ P.ω i.2.2.2.1
            (perspMin (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psM P φ i.2.2.1) P.pen P.B P.b P.ρ P.ω
              P.lam i.2.2.2.1) ≤
          perspObj (Submodule.span ℝ {i.2.2.2.2}) (psM P φ i.2.2.1) P.pen P.B P.b P.ρ P.ω i.2.2.2.1 y :=
    Classical.epsilon_spec hex
  set u := perspMin (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psM P φ i.2.2.1) P.pen P.B P.b P.ρ P.ω
    P.lam i.2.2.2.1 with hu_def
  -- Lemma "The point x⋆"
  obtain ⟨q, hq, -, hmono⟩ := sad E (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psM P φ i.2.2.1)
    (psGM P φ) P.pen (psDP P) P.B P.b P.ρ P.ω P.lam P.σ i.2.2.2.1 u hcv (psM_grad hP hH) (psM_continuous hH)
    (psRunHyp_aux_gM_cont hH) (fun q _ => hderiv q) hstrong hρ hP.ω_pos hP.ω_le hlam hσ hωσ hu.1 hu.2
  obtain ⟨hdist, -⟩ := sad_dist E (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psM P φ i.2.2.1) P.pen P.B
    P.b P.ρ P.ω P.lam (3 / 2) P.σ P.Ca i.2.2.2.1 u q hD hP.ω_le hP.b_le hlam1 hσ1 hσ.le hH.a_le hu.1 hu.2 hq
  have hΔ2 : P.Δ0 ^ 2 = (6 * P.Ca ^ 2 + 16) / P.ω := by
    unfold PSParams.Δ0
    rw [Real.sq_sqrt (by have := hP.ω_pos; positivity)]
  -- the projection
  have hpe : psProj P i = sadProj (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) P.ρ P.lam := by
    funext y
    unfold psProj
    simp only [hm, ↓reduceIte]
  have hproj := sadProj_spec E (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) P.ρ P.lam hcl hcv h0 hρ hlam
  -- Lemma CAP
  have hB2H1 : (P.B2 + 1) / P.h ≤ P.H1 := by
    unfold PSParams.H1
    have hh := hP.h_pos
    have : (P.B2 + 1) / P.h ≤ (P.B2 + 1 + P.γmax * P.h) / P.h :=
      div_le_div_of_nonneg_right (by have := mul_nonneg hP.γmax_nonneg hh.le; linarith) hh.le
    linarith [hP.βB_nonneg]
  have hH1 : 0 ≤ P.H1 := psLevels_aux_H1_nonneg P hP
  refine ⟨(u.1, u.2, q), rfl, ?_⟩
  exact
    { ρ_pos := hρ, σ_pos := hσ, ω_pos := hP.ω_pos, ω_le := hP.ω_le, lam_pos := hlam, η_pos := hη0,
      ηω_le := hηω, Δ0_pos := hΔ, β_nonneg := hβ0, b_nonneg := hP.b_pos.le,
      proj_mem := fun y => by rw [hpe]; exact (hproj y).1,
      proj_fejer := fun y => by rw [hpe]; exact (hproj y).2.1,
      proj_z := fun y => by rw [hpe]; exact (hproj y).2.2,
      proj_meas := psRunMeas_aux_proj E F P i hK0 hρ hlam hm,
      est_meas := psRunMeas_aux_est E F P φ i (psRunHyp_aux_cont hH),
      P_meas := psRunMeas_aux_pen P, dP_meas := psRunMeas_aux_dP P,
      xs_mem := hu.1, xs_q := hq, xs_mono := hmono,
      xs_start := by
        rw [hΔ2]
        exact hdist,
      bias := fun n x hx hq hN y => psRunHyp_bias hRead hP hd hH (hνA n) (hνB n) x hx hq hN y,
      second := fun n x hx hq hN => psRunHyp_second hRead hP hd hH (hνA n) (hνB n) x hx hq hN,
      bound := fun x hx hq hN ξ => psRunHyp_bound hRead hP hd hH (hνA 0) (hνB 0) x hx hq hN ξ,
      value_bias := fun n x _ _ hN =>
        (hRead E F P φ b fs i _ (νA n) (νB n) hP hd hH (psRunHyp_aux_alive hP i x ‹_› hN).2.2.2.2.1 (hνA n)
          (hνB n)).1,
      read_cap := fun x ξ => ((psRunHyp_aux_read hP hH x ξ).1.trans hB2H1).trans hH1dp,
      read_bdd := ⟨P.B2 / P.h + |P.B|, fun x ξ => (psRunHyp_aux_read hP hH x ξ).2⟩,
      LP_nonneg := by positivity,
      cap_P := hcap,
      cap_step := by
        have e : P.lam + 3 * P.Δ0 = P.Z := rfl
        rw [e]
        exact hC }

end BcoDim.Persp
