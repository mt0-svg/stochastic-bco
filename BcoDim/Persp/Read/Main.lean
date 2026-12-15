/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Read.Spec
public import BcoDim.Persp.Read.Param
public import BcoDim.Stage.Gauss.Transfer
public import BcoDim.Lib.Probability.Median.DirectionalMoments
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma "One read" from its pieces

`psRead_of_specs`: `PSReadSpec` from the screen (`ScreenSpec`), the level (`LevelSpec`), the almost sure bounds
(`PointSpec`) and the raw moments (`RawValueSpec`, `RawGradSpec`); Lemma F.6 of the paper (e).

With `M̂`, `m̂` the raw reads and `𝒢` the screen: `M̃ = M̂ + 1_{𝒢ᶜ}(B - M̂)`, `(M̃ - B)² = 1_𝒢 (M̂ - B)²`,
`⟪m̃, u⟫ = ⟪m̂, u⟫ - 1_{𝒢ᶜ}⟪m̂, u⟫` and `⟪m̃, u⟫² = 1_𝒢 ⟪m̂, u⟫²`. The means of the raw reads are `M(w)` and `∇M(w)`
along `u`; the corrections are bounded by Cauchy and Schwarz with `P(𝒢ᶜ) ≤ δ_tr`, with
`E(M̂ - B)² = E(M̂ - M)² + (M - B)² ≤ 1/h² + H_M²` and `E⟪m̂, u⟫² ≤ (R/h)² (3 e L² + 2) |u|² ≤ 15 R² |u|²/h²` at
`L = (5/2)|L₁| ≤ (5/2)(2/d)^{1/2}`, `d ≥ 64`. The trace bound `E|m̃|² ≤ d · 15 R²/h²` is the sum over an orthonormal
basis (`BcoDim.Lib.integral_norm_sq_le_finrank_mul`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp.ReadAux

section Gen

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Cauchy and Schwarz against an indicator: `|∫ 1_A f| ≤ (∫ f²)^{1/2} P(A)^{1/2}`. -/
theorem main_abs_integral_indicator_le {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun ω => f ω ^ 2) μ) :
    |∫ ω, A.indicator f ω ∂μ| ≤ √(∫ ω, f ω ^ 2 ∂μ) * √(μ.real A) := by
  have hfm : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf).2 hf2
  have hI : MemLp (A.indicator fun _ => (1 : ℝ)) 2 μ := (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun ω => |f ω|) (g := A.indicator fun _ => (1 : ℝ)) (ae_of_all _ fun ω => abs_nonneg _)
    (ae_of_all _ fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    (by rw [ENNReal.ofReal_ofNat]; exact hfm.abs) (by rw [ENNReal.ofReal_ofNat]; exact hI)
  simp only [Real.rpow_two] at h
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have e1 : ∀ ω, |A.indicator f ω| = |f ω| * A.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    by_cases hω : ω ∈ A <;> simp [Set.indicator, hω]
  have e2 : ∀ ω, |f ω| ^ 2 = f ω ^ 2 := fun ω => sq_abs _
  have e3 : ∀ ω, A.indicator (fun _ => (1 : ℝ)) ω ^ 2 = A.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    by_cases hω : ω ∈ A <;> simp [Set.indicator, hω]
  simp only [e2, e3] at h
  have e4 : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real A := integral_indicator_one hA
  rw [e4] at h
  calc |∫ ω, A.indicator f ω ∂μ| ≤ ∫ ω, |A.indicator f ω| ∂μ := abs_integral_le_integral_abs
    _ = ∫ ω, |f ω| * A.indicator (fun _ => (1 : ℝ)) ω ∂μ := by simp only [e1]
    _ ≤ _ := h

omit [IsProbabilityMeasure μ] in
/-- `∫ 1_A g ≤ ∫ g` for a nonnegative integrable `g`. -/
theorem main_integral_indicator_le {A : Set Ω} (hA : MeasurableSet A) {g : Ω → ℝ} (hg : Integrable g μ)
    (hg0 : ∀ ω, 0 ≤ g ω) : ∫ ω, A.indicator g ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  rw [integral_indicator hA]
  exact setIntegral_le_integral hg (ae_of_all _ hg0)

end Gen

/-- **Lemma "One read"** from its pieces. -/
theorem psRead_of_specs (hS : ScreenSpec) (hLv : LevelSpec) (hPt : PointSpec) (hV : RawValueSpec)
    (hGr : RawGradSpec) : PSReadSpec := by
  intro E F _ _ _ _ _ _ _ _ _ _ P φ b fs i w ν ν' hP hd hH hw hν hν'
  have hh := hP.h_pos
  have hR : 0 ≤ P.R := by linarith [hP.R_ge]
  set fref := i.2.2.1 with hfref
  set s := i.2.2.2.2 with hs
  set y : E := P.R • w with hy
  -- the oracle's Lipschitz constant
  set Lφ : ℝ := 5 / 2 * ‖i.2.1‖ with hLφ
  have hLφ0 : 0 ≤ Lφ := by positivity
  have hφL : ∀ x x', |φ x - φ x'| ≤ Lφ * ‖x - x'‖ := fun x x' =>
    (hH.lip x x').trans (by rw [hLφ, mul_assoc]; exact mul_le_mul_of_nonneg_left (i.2.1.le_opNorm _) (by norm_num))
  have hLφ2 : Lφ ^ 2 ≤ 25 / 128 := by
    have hd64 : (64 : ℝ) ≤ P.d := by exact_mod_cast hP.d_ge
    have h2 : ‖i.2.1‖ ^ 2 ≤ 2 / (P.d : ℝ) :=
      (pow_le_pow_left₀ (norm_nonneg _) hH.L_le 2).trans_eq (Real.sq_sqrt (by positivity))
    have h3 : 2 / (P.d : ℝ) ≤ 2 / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd64
    rw [hLφ, mul_pow]
    nlinarith
  have hφc : Continuous φ := Stage.continuous_of_lip hφL
  -- the pieces
  obtain ⟨hGm, hGp⟩ := hS E F P φ b fs i w ν ν' hP hd hH hw hν hν'
  obtain ⟨hlev, hB⟩ := hLv E F P φ b fs i w hP hH hw
  obtain ⟨hVi, hVm, hV2i, hV2⟩ := hV E φ Lφ y ν ν' hLφ0 hφL hν hν'
  obtain ⟨hDi, hDm, hDu⟩ := hGr E φ Lφ y ν ν' hLφ0 hφL hν hν'
  set μ : Measure (E × ℝ × ℝ) := psStepLaw ν ν' with hμ
  have hμp : IsProbabilityMeasure μ := by rw [hμ]; unfold psStepLaw; infer_instance
  set G : Set (E × ℝ × ℝ) := {ξ | psScreenObs P fref s w ξ.1 (obsP φ y ξ) (obsM φ y ξ)} with hG
  have hGc : MeasurableSet Gᶜ := hGm.compl
  have hp : μ.real Gᶜ ≤ P.δtr := hGp
  have hp0 : √(μ.real Gᶜ) ≤ √P.δtr := Real.sqrt_le_sqrt hp
  -- the raw reads
  set Mh : E × ℝ × ℝ → ℝ := fun ξ => ((obsP φ y ξ + obsM φ y ξ) / 2 - fref) / P.h with hMh
  set mh : E × ℝ × ℝ → E := fun ξ => (P.R / P.h * (obsP φ y ξ - obsM φ y ξ)) • ξ.1 with hmh
  have hin : ∀ ξ, ξ ∈ G → psRead P φ fref s w ξ = (Mh ξ, mh ξ) := fun ξ hξ => by
    have hξ' : psScreenObs P fref s w ξ.1 (obsP φ y ξ) (obsM φ y ξ) := hξ
    show psReadObs P fref s w ξ.1 (obsP φ y ξ) (obsM φ y ξ) = _
    unfold psReadObs
    simp only [hξ', ↓reduceIte]
    rfl
  have hout : ∀ ξ, ξ ∉ G → psRead P φ fref s w ξ = (P.B, 0) := fun ξ hξ => by
    have hξ' : ¬ psScreenObs P fref s w ξ.1 (obsP φ y ξ) (obsM φ y ξ) := hξ
    show psReadObs P fref s w ξ.1 (obsP φ y ξ) (obsM φ y ξ) = _
    unfold psReadObs
    simp only [hξ', ↓reduceIte]
  have hobsc : Continuous fun ξ : E × ℝ × ℝ => obsP φ y ξ := by unfold obsP; fun_prop
  have hobsc' : Continuous fun ξ : E × ℝ × ℝ => obsM φ y ξ := by unfold obsM; fun_prop
  have hMhc : Continuous Mh := by rw [hMh]; fun_prop
  have hmhc : Continuous mh := by rw [hmh]; fun_prop
  -- the value read
  set sm := Count.smoothed φ (1 / 2) y with hsm
  set T : E × ℝ × ℝ → ℝ := fun ξ => (obsP φ y ξ + obsM φ y ξ) / 2 - sm with hT
  have hTi : Integrable T μ := hVi.sub (integrable_const sm)
  have hT0 : ∫ ξ, T ξ ∂μ = 0 := by
    rw [hT, integral_sub hVi (integrable_const sm), hVm, integral_const, probReal_univ, one_smul, sub_self]
  have hT2 : ∫ ξ, T ξ ^ 2 ∂μ ≤ 1 := by
    have := hV2
    linarith
  have hM : psM P φ fref w = (sm - fref) / P.h := rfl
  set c := psM P φ fref w - P.B with hc
  have hc2 : c ^ 2 ≤ P.HM ^ 2 := by
    have := sq_le_sq' (abs_le.1 hlev).1 (abs_le.1 hlev).2
    exact this
  have eMB : ∀ ξ, Mh ξ - P.B = T ξ / P.h + c := fun ξ => by
    simp only [hMh, hT, hc, hM]
    field_simp
    ring
  have hT2i : Integrable (fun ξ => T ξ ^ 2) μ := hV2i
  have hA1 : Integrable (fun ξ => T ξ ^ 2 / P.h ^ 2) μ := hT2i.div_const _
  have hA2 : Integrable (fun ξ => 2 * c / P.h * T ξ) μ := hTi.const_mul _
  have hA12 : Integrable (fun ξ => T ξ ^ 2 / P.h ^ 2 + 2 * c / P.h * T ξ) μ := hA1.add hA2
  have eMB2 : (fun ξ => (Mh ξ - P.B) ^ 2) = fun ξ => T ξ ^ 2 / P.h ^ 2 + 2 * c / P.h * T ξ + c ^ 2 := by
    funext ξ; rw [eMB]; field_simp; ring
  have hMBi : Integrable (fun ξ => (Mh ξ - P.B) ^ 2) μ := by
    rw [eMB2]
    exact hA12.add (integrable_const _)
  have hMB : ∫ ξ, (Mh ξ - P.B) ^ 2 ∂μ ≤ (P.HM + 1 / P.h) ^ 2 := by
    rw [eMB2, integral_add hA12 (integrable_const _), integral_add hA1 hA2, integral_div, integral_const_mul, hT0,
      integral_const, probReal_univ, one_smul]
    have hHM := param_HM_nonneg P hP
    have h1 : (∫ ξ, T ξ ^ 2 ∂μ) / P.h ^ 2 ≤ 1 / P.h ^ 2 := div_le_div_of_nonneg_right hT2 (by positivity)
    have h2 : 0 ≤ P.HM * (1 / P.h) := mul_nonneg hHM (by positivity)
    have h3 : (P.HM + 1 / P.h) ^ 2 = P.HM ^ 2 + 2 * (P.HM * (1 / P.h)) + 1 / P.h ^ 2 := by ring
    rw [h3]
    linarith
  have hMhi : Integrable Mh μ := by
    have e : Mh = fun ξ => T ξ / P.h + (sm - fref) / P.h := by
      funext ξ; simp only [hMh, hT]; ring
    rw [e]
    exact (hTi.div_const _).add (integrable_const _)
  have hMhm : ∫ ξ, Mh ξ ∂μ = psM P φ fref w := by
    have e : Mh = fun ξ => T ξ / P.h + (sm - fref) / P.h := by
      funext ξ; simp only [hMh, hT]; ring
    rw [e, integral_add (hTi.div_const _) (integrable_const _), integral_div, hT0, integral_const, probReal_univ,
      one_smul, zero_div, zero_add, hM]
  have hsq1 : √(∫ ξ, (Mh ξ - P.B) ^ 2 ∂μ) ≤ P.HM + 1 / P.h := by
    have hHM := param_HM_nonneg P hP
    calc √(∫ ξ, (Mh ξ - P.B) ^ 2 ∂μ) ≤ √((P.HM + 1 / P.h) ^ 2) := Real.sqrt_le_sqrt hMB
      _ = P.HM + 1 / P.h := Real.sqrt_sq (by positivity)
  -- (1) the value's bias
  have p1 : |∫ ξ, (psRead P φ fref s w ξ).1 ∂μ - psM P φ fref w| ≤ P.βM := by
    have e : ∀ ξ, (psRead P φ fref s w ξ).1 = Mh ξ + Gᶜ.indicator (fun ξ => -(Mh ξ - P.B)) ξ := fun ξ => by
      by_cases hξ : ξ ∈ G
      · rw [hin ξ hξ, Set.indicator_of_notMem (by simpa using hξ)]
        simp
      · rw [hout ξ hξ, Set.indicator_of_mem (by simpa using hξ)]
        ring
    have hIi : Integrable (Gᶜ.indicator fun ξ => -(Mh ξ - P.B)) μ :=
      ((hMhi.sub (integrable_const _)).neg).indicator hGc
    simp only [e]
    rw [integral_add hMhi hIi, hMhm, add_sub_cancel_left]
    have h := main_abs_integral_indicator_le hGc ((hMhc.sub continuous_const).neg.aestronglyMeasurable)
      (f := fun ξ => -(Mh ξ - P.B)) (by simpa only [neg_sq] using hMBi)
    simp only [neg_sq] at h
    calc _ ≤ _ := h
      _ ≤ (P.HM + 1 / P.h) * √P.δtr := mul_le_mul hsq1 hp0 (Real.sqrt_nonneg _) (by
          have := param_HM_nonneg P hP; positivity)
      _ = P.βM := rfl
  -- (2) the value's second moment
  have p2 : ∫ ξ, ((psRead P φ fref s w ξ).1 - P.B) ^ 2 ∂μ ≤ (P.HM + 1 / P.h) ^ 2 := by
    have e : ∀ ξ, ((psRead P φ fref s w ξ).1 - P.B) ^ 2 = G.indicator (fun ξ => (Mh ξ - P.B) ^ 2) ξ :=
      fun ξ => by
        by_cases hξ : ξ ∈ G
        · rw [hin ξ hξ, Set.indicator_of_mem hξ]
        · rw [hout ξ hξ, Set.indicator_of_notMem hξ]
          ring
    simp only [e]
    exact (main_integral_indicator_le hGm hMBi fun ξ => sq_nonneg _).trans hMB
  -- the gradient read
  set D : E × ℝ × ℝ → ℝ := fun ξ => obsP φ y ξ - obsM φ y ξ with hD
  have emh : ∀ ξ, mh ξ = (P.R / P.h) • (D ξ • ξ.1) := fun ξ => by
    simp only [hmh, hD, smul_smul]
  have hmhi : Integrable mh μ := by
    have e : mh = fun ξ => (P.R / P.h) • (D ξ • ξ.1) := funext emh
    rw [e]
    exact hDi.smul (P.R / P.h)
  have hmhm : ∫ ξ, mh ξ ∂μ = psGM P φ w := by
    have e : mh = fun ξ => (P.R / P.h) • (D ξ • ξ.1) := funext emh
    rw [e, integral_smul, hDm]
    rfl
  have hu1 : ∀ u : E, ∀ ξ, ⟪mh ξ, u⟫ = P.R / P.h * (D ξ * ⟪ξ.1, u⟫) := fun u ξ => by
    rw [emh, real_inner_smul_left, real_inner_smul_left]
  have hu2i : ∀ u : E, Integrable (fun ξ => ⟪mh ξ, u⟫ ^ 2) μ := fun u => by
    have e : (fun ξ => ⟪mh ξ, u⟫ ^ 2) = fun ξ => (P.R / P.h) ^ 2 * (D ξ * ⟪ξ.1, u⟫) ^ 2 := by
      funext ξ; rw [hu1]; ring
    rw [e]
    exact ((hDu u).1).const_mul _
  have hu2 : ∀ u : E, ∫ ξ, ⟪mh ξ, u⟫ ^ 2 ∂μ ≤ 15 * P.R ^ 2 * ‖u‖ ^ 2 / P.h ^ 2 := fun u => by
    have e : (fun ξ => ⟪mh ξ, u⟫ ^ 2) = fun ξ => (P.R / P.h) ^ 2 * (D ξ * ⟪ξ.1, u⟫) ^ 2 := by
      funext ξ; rw [hu1]; ring
    rw [e, integral_const_mul]
    have h1 := (hDu u).2
    have he : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
    have hk : 3 * Real.exp 1 * Lφ ^ 2 + 2 ≤ 15 := by nlinarith [sq_nonneg Lφ]
    have hu0 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    have h2 : ∫ ξ, (D ξ * ⟪ξ.1, u⟫) ^ 2 ∂μ ≤ 15 * ‖u‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right hk hu0)
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (P.R / P.h))
    calc _ ≤ (P.R / P.h) ^ 2 * (15 * ‖u‖ ^ 2) := h3
      _ = 15 * P.R ^ 2 * ‖u‖ ^ 2 / P.h ^ 2 := by field_simp
  -- (3) the gradient's bias
  have p3 : ∀ u : E, |∫ ξ, ⟪(psRead P φ fref s w ξ).2, u⟫ ∂μ - ⟪psGM P φ w, u⟫| ≤
      √15 * P.R * ‖u‖ * √P.δtr / P.h := fun u => by
    have e : ∀ ξ, ⟪(psRead P φ fref s w ξ).2, u⟫ = ⟪mh ξ, u⟫ + Gᶜ.indicator (fun ξ => -⟪mh ξ, u⟫) ξ :=
      fun ξ => by
        by_cases hξ : ξ ∈ G
        · rw [hin ξ hξ, Set.indicator_of_notMem (by simpa using hξ)]
          simp
        · rw [hout ξ hξ, Set.indicator_of_mem (by simpa using hξ)]
          simp
    have hi1 : Integrable (fun ξ => ⟪mh ξ, u⟫) μ := by
      have := hmhi.inner_const (𝕜 := ℝ) u
      exact this
    have hIi : Integrable (Gᶜ.indicator fun ξ => -⟪mh ξ, u⟫) μ := hi1.neg.indicator hGc
    have hm1 : ∫ ξ, ⟪mh ξ, u⟫ ∂μ = ⟪psGM P φ w, u⟫ := by
      have h := integral_inner (𝕜 := ℝ) hmhi u
      calc ∫ ξ, ⟪mh ξ, u⟫ ∂μ = ∫ ξ, ⟪u, mh ξ⟫ ∂μ :=
            integral_congr_ae (ae_of_all _ fun ξ => real_inner_comm _ _)
        _ = ⟪u, ∫ ξ, mh ξ ∂μ⟫ := h
        _ = ⟪psGM P φ w, u⟫ := by rw [hmhm, real_inner_comm]
    simp only [e]
    rw [integral_add hi1 hIi, hm1, add_sub_cancel_left]
    have h := main_abs_integral_indicator_le hGc ((hmhc.inner continuous_const).neg.aestronglyMeasurable)
      (f := fun ξ => -⟪mh ξ, u⟫) (by simpa only [neg_sq] using hu2i u)
    simp only [neg_sq] at h
    have hq : √(∫ ξ, ⟪mh ξ, u⟫ ^ 2 ∂μ) ≤ √15 * P.R * ‖u‖ / P.h := by
      have hnn : 0 ≤ √15 * P.R * ‖u‖ / P.h := by positivity
      calc √(∫ ξ, ⟪mh ξ, u⟫ ^ 2 ∂μ) ≤ √((√15 * P.R * ‖u‖ / P.h) ^ 2) := by
            refine Real.sqrt_le_sqrt ((hu2 u).trans_eq ?_)
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        _ = _ := Real.sqrt_sq hnn
    calc _ ≤ _ := h
      _ ≤ √15 * P.R * ‖u‖ / P.h * √P.δtr := mul_le_mul hq hp0 (Real.sqrt_nonneg _) (by positivity)
      _ = √15 * P.R * ‖u‖ * √P.δtr / P.h := by ring
  -- (5) the gradient's directional second moments
  have p5 : ∀ u : E, ∫ ξ, ⟪(psRead P φ fref s w ξ).2, u⟫ ^ 2 ∂μ ≤ 15 * P.R ^ 2 * ‖u‖ ^ 2 / P.h ^ 2 := fun u => by
    have e : ∀ ξ, ⟪(psRead P φ fref s w ξ).2, u⟫ ^ 2 = G.indicator (fun ξ => ⟪mh ξ, u⟫ ^ 2) ξ := fun ξ => by
      by_cases hξ : ξ ∈ G
      · rw [hin ξ hξ, Set.indicator_of_mem hξ]
      · rw [hout ξ hξ, Set.indicator_of_notMem hξ]
        simp
    simp only [e]
    exact (main_integral_indicator_le hGm (hu2i u) fun ξ => sq_nonneg _).trans (hu2 u)
  -- the almost sure bounds
  have hpt := fun ξ : E × ℝ × ℝ => hPt E P fref s w ξ.1 (obsP φ y ξ) (obsM φ y ξ) hP hB
  -- (4) the trace
  have p4 : ∫ ξ, ‖(psRead P φ fref s w ξ).2‖ ^ 2 ∂μ ≤ 15 * P.d * P.R ^ 2 / P.h ^ 2 := by
    have e : (fun ξ => (psRead P φ fref s w ξ).2) = G.indicator mh := by
      funext ξ
      by_cases hξ : ξ ∈ G
      · rw [hin ξ hξ, Set.indicator_of_mem hξ]
      · rw [hout ξ hξ, Set.indicator_of_notMem hξ]
    have hmeas : AEStronglyMeasurable (fun ξ => (psRead P φ fref s w ξ).2) μ := by
      rw [e]
      exact hmhc.aestronglyMeasurable.indicator hGm
    have hmem : MemLp (fun ξ => (psRead P φ fref s w ξ).2) 2 μ :=
      MemLp.of_bound hmeas _ (ae_of_all _ fun ξ => (hpt ξ).2.1)
    have h := integral_norm_sq_le_finrank_mul (E × ℝ × ℝ) μ E (fun ξ => (psRead P φ fref s w ξ).2)
      (15 * P.R ^ 2 / P.h ^ 2) hmem (fun u => by
        calc ∫ ξ, ⟪u, (psRead P φ fref s w ξ).2⟫ ^ 2 ∂μ = ∫ ξ, ⟪(psRead P φ fref s w ξ).2, u⟫ ^ 2 ∂μ :=
              integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; rw [real_inner_comm])
          _ ≤ _ := p5 u
          _ = 15 * P.R ^ 2 / P.h ^ 2 * ‖u‖ ^ 2 := by ring)
    rw [hd] at h
    calc _ ≤ _ := h
      _ = 15 * P.d * P.R ^ 2 / P.h ^ 2 := by ring
  exact ⟨p1, p2, p3, p4, p5, fun ξ => (hpt ξ).1, fun ξ => (hpt ξ).2.1, fun ξ => (hpt ξ).2.2.1,
    fun ξ => (hpt ξ).2.2.2⟩

end BcoDim.Persp.ReadAux
