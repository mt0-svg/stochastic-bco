/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Interfaces.Stage.BatchUla
public import BcoDim.Oct30.Stage.BatchUla.Tilde
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Item 4 of Lemma 5.6 of the paper: the mean over the directions against the ULA mean

The hypotheses `StepHyp` of the chains from the regime and a stage frame (`stepHyp_of_regime`). From a second
moment to the means (`norm_integral_sub_le_of_lintegral`, through the variance of `‖f - g‖`). The law of the inputs
of a stage at the noise `zz` as the image of `N(0, I)` on `DirSp`. Item 4: on the noise event,
`‖E_W x̄̃ - E x̄̂‖ ≤ √(2R²/(C₀B₀))`, from the second-moment bound of the chains and
`2hνn · 7 burn/B₀ ≤ 2R² b burn/(C₀B₀)` with `b = 1 - (1 - a)² ≥ (7/4) a` and `h = aγ`, `γνn = R²/(4C₀)`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Stage

open BcoDim.Oct30 BcoDim.Oct30.Count BcoDim.Oct30.Machine

section Jensen

variable {Ω F : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A second moment of `f - g` bounds the distance of the means: `g` is integrable and `‖∫ f - ∫ g‖ ≤ √V`. -/
theorem norm_integral_sub_le_of_lintegral {f g : Ω → F} (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    {V : ℝ} (hV : 0 ≤ V) (h : ∫⁻ ω, ENNReal.ofReal (‖f ω - g ω‖ ^ 2) ∂μ ≤ ENNReal.ofReal V) :
    Integrable g μ ∧ ‖∫ ω, f ω ∂μ - ∫ ω, g ω ∂μ‖ ≤ √V := by
  have hd : AEStronglyMeasurable (fun ω => f ω - g ω) μ := hf.1.sub hg
  have hsq : Integrable (fun ω => ‖f ω - g ω‖ ^ 2) μ := by
    refine ⟨hd.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  have hL2 : MemLp (fun ω => f ω - g ω) 2 μ := (memLp_two_iff_integrable_sq_norm hd).2 hsq
  have hdi : Integrable (fun ω => f ω - g ω) μ := hL2.integrable one_le_two
  have hgi : Integrable g μ := (hf.sub hdi).congr (ae_of_all _ fun ω => by simp)
  refine ⟨hgi, ?_⟩
  have hI : ∫ ω, ‖f ω - g ω‖ ^ 2 ∂μ ≤ V := by
    rw [← ENNReal.ofReal_le_ofReal_iff hV,
      ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ => sq_nonneg _)]
    exact h
  have hvar := variance_nonneg (fun ω => ‖f ω - g ω‖) μ
  rw [variance_eq_sub hL2.norm] at hvar
  have h2 : (∫ ω, ‖f ω - g ω‖ ∂μ) ^ 2 ≤ V := by
    have e : μ[(fun ω => ‖f ω - g ω‖) ^ 2] = ∫ ω, ‖f ω - g ω‖ ^ 2 ∂μ := rfl
    linarith
  rw [← integral_sub hf hgi]
  exact (norm_integral_le_integral_norm _).trans ((le_abs_self _).trans (Real.abs_le_sqrt h2))

end Jensen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

variable (P : OctParams)

omit [BorelSpace E] in
/-- The hypotheses of the chains of a stage, from the regime and a stage frame, at `L = (5/2) C_L n^{-1/2}`. -/
theorem stepHyp_of_regime {φ : E → ℝ} {ψs : ℝ} {Kout : Set E} (hR : Regime P) (hF : StageFrame P φ ψs Kout) :
    StepHyp P φ (5 / 2 * P.CL / √P.n) := by
  have hCL := hR.CL_pos
  have hn : (0 : ℝ) < P.n := Nat.cast_pos.2 (by have := hR.pos_n; omega)
  have hsn : 0 < √(P.n : ℝ) := Real.sqrt_pos.2 hn
  have hTB := hR.TB_ge
  have hG := hR.pos_G
  have hs := hR.pos_s
  have hC0 := hR.C0_ge.2
  have hB0 : (0 : ℝ) < P.B0 := Nat.cast_pos.2 (stage_B0_pos hR)
  refine ⟨div_pos (by positivity) hsn, hF.lip, hF.convex, hs, by rw [hF.dim]; exact hR.pos_n, stage_B0_pos hR,
    inv_pos.2 (by linarith), inv_le_one_of_one_le₀ (by linarith), stage_h_pos hR, ?_, ?_⟩
  · -- `h √(2/π) L/s ≤ (1/25)(1/8) ≤ 2(1 - a)`
    have hhs : P.h / P.s = P.B0 * P.G * P.s / (P.C0 * P.n) := by
      unfold OctParams.h OctParams.η OctParams.κ
      have := hs.ne'; have : P.C0 ≠ 0 := by linarith
      have := hn.ne'
      field_simp
    have e : P.h * (√(2 / Real.pi) * (5 / 2 * P.CL / √P.n) / P.s) =
        P.h / P.s * √(2 / Real.pi) * (5 / 2 * P.CL / √P.n) := by ring
    have h1 : (P.B0 : ℝ) * P.G * P.s ≤ P.n :=
      calc (P.B0 : ℝ) * P.G * P.s ≤ P.B0 * 1 * 1 := by have := hR.G_le; have := hR.s_le; gcongr
        _ = P.B0 := by ring
        _ ≤ P.n := stage_B0_le hR
    have hk : P.h / P.s ≤ 1 / 25 := by
      have : 0 < P.C0 := by linarith
      rw [hhs, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hC0) hn.le]
    have hc : √(2 / Real.pi) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one Real.pi_pos]
      linarith [Real.pi_gt_three]
    have h20 : 20 * P.CL ≤ √(P.n : ℝ) :=
      calc 20 * P.CL = √((20 * P.CL) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √(P.n : ℝ) := Real.sqrt_le_sqrt (by nlinarith [hR.CL_n])
    have hL8 : 5 / 2 * P.CL / √P.n ≤ 1 / 8 := by
      rw [div_le_iff₀ hsn]
      linarith
    have hk0 : 0 ≤ P.h / P.s := div_nonneg (stage_h_pos hR).le hs.le
    have hkc := mul_le_mul hk hc (Real.sqrt_nonneg _) (by norm_num)
    have hkcL := mul_le_mul hkc hL8 (by positivity) (by norm_num)
    have ha : P.TB⁻¹ ≤ 1 / 10 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hTB
    rw [e]
    linarith
  · show 0 < P.M * ⌈P.T / P.B0⌉₊
    refine Nat.mul_pos (by have := stage_M_ge hR; omega) (Nat.ceil_pos.2 (div_pos ?_ hB0))
    unfold OctParams.T
    exact div_pos (stage_γ_pos hR) (stage_η_pos hR)

end BcoDim.Oct30.Stage
