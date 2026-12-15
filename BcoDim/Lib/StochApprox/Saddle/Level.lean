/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Saddle.LevelPath
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lemma "Levels of a run": the per-step level of a run

`sadLevel : SadLevelSpec`. The pathwise inequalities of `BcoDim.Lib.StochApprox.Saddle.LevelPath` are integrated step by
step: a function of the state `x_i` and of the input `ξ_i` has the mean of its partial mean in `ξ_i`
(`integral_iChain_step_path`, for functions bounded along the paths), and at an alive state of `C × [0, 2]` the partial
means are bounded by the hypotheses of the run:

* the value read: `M(w) ≤ E M̃ + β_M` (Lemma "One read" (e));
* the `z` row: `E Ã ≤ ωz + b + β - P(q)`, by the bias in the direction `(0, 1, 0)` and the convexity of `M` towards
  `0` (`M(w) - ⟪∇M(w), w⟫ ≤ M(0) ≤ B`, `q ≥ 0`); this gives `P(q) ≤ ωz + b + β - E Ã` and the term
  `σ r Ã/z² ≤ 2σ(ω/λ + (b + β)/λ²)` in mean;
* the second moment: `E ‖g̃‖²_{𝓜⁻¹} ≤ V`.

With `T = Σ_{i<N} 1_i`, `E T ≥ N/2` and `1/η ≤ N`: `2σ/(ηλ) ≤ 4σ E T/λ` and `ℓ₂ (z_N - λ)/η ≤ 2ℓ₂Z₊ E T`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Lib

section Path

variable {S Ξ : Type} [MeasurableSpace S] [MeasurableSpace Ξ]

/-- The step lemma for a function bounded along the chain's paths (clamped to `[-C, C]`). -/
theorem integral_iChain_step_path (G : S → Ξ → S) (Q : ℕ → ProbabilityMeasure Ξ) (H : S × Ξ → ℝ) (C : ℝ)
    (hG : Measurable fun p : S × Ξ => G p.1 p.2) (hH : Measurable H) (x : S) (n : ℕ)
    (hC : ∀ ξ u, |H (iChain G x ξ n, u)| ≤ C) :
    ∫ ξ, H (iChain G x ξ n, ξ n) ∂iLaw Q = ∫ ξ, ∫ u, H (iChain G x ξ n, u) ∂(Q n : Measure Ξ) ∂iLaw Q := by
  have hHc : Measurable fun y => max (-C) (min C (H y)) := measurable_const.max (measurable_const.min hH)
  have hb : ∀ y, |max (-C) (min C (H y))| ≤ |C| := fun y => by
    rw [abs_le]
    constructor
    · exact le_trans (neg_le_neg (le_abs_self C)) (le_max_left _ _)
    · exact max_le (neg_le_abs C) ((min_le_left _ _).trans (le_abs_self C))
  have heq : ∀ ξ u, max (-C) (min C (H (iChain G x ξ n, u))) = H (iChain G x ξ n, u) := fun ξ u => by
    have h := abs_le.1 (hC ξ u)
    rw [min_eq_right h.2, max_eq_right h.1]
  have h := integral_iChain_step S Ξ G Q (fun y => max (-C) (min C (H y))) |C| hG hHc hb x n
  simp only [heq] at h
  exact h

end Path

/-- A bounded measurable function is integrable under a finite measure. -/
theorem sadLevel_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact h x)

/-- The partial mean of a measurable function is measurable. -/
theorem sadLevel_measurable_integral {S Ξ : Type*} [MeasurableSpace S] [MeasurableSpace Ξ] (H : S × Ξ → ℝ)
    (hH : Measurable H) (ν : Measure Ξ) [SFinite ν] : Measurable fun x => ∫ u, H (x, u) ∂ν :=
  (hH.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

/-- The partial mean of a bounded function under a probability measure is bounded. -/
theorem sadLevel_abs_integral_le {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (f : Ξ → ℝ) (C : ℝ) (h : ∀ u, |f u| ≤ C) : |∫ u, f u ∂ν| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := f) (C := C)
    (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact h u)
  rw [Real.norm_eq_abs, probReal_univ, mul_one] at this
  exact this

section Run

variable {E Ξ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace Ξ] {U : Submodule ℝ E} {K : Set E} {proj : E × ℝ → E × ℝ}
  {est : E × ℝ × ℝ → Ξ → ℝ × E} {M : E → ℝ} {gM : E → E} {P dP : ℝ → ℝ} {B b ρ ω lam σ η Δ0 : ℝ} {a : E}
  {xs : E × ℝ × ℝ} {Q : ℕ → ProbabilityMeasure Ξ} {β V Γ βM LP : ℝ}

/-- The read is jointly measurable in the state and the input. -/
theorem sadLevel_measurable_read (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP) :
    Measurable fun p : (E × ℝ × ℝ) × Ξ => sadG U P dP B b ρ ω a p.1 (est p.1 p.2) := by
  have hf : Measurable fun p : (E × ℝ × ℝ) × Ξ => (p.1, est p.1 p.2) := measurable_fst.prodMk hH.est_meas
  have h0 := (measurable_sadG U hH.P_meas hH.dP_meas B b ρ ω a).comp hf
  exact h0

/-- The `z` row of the read in mean at an alive state of `C × [0, 2]`: `E Ã ≤ ωz + b + β - P(q)`. -/
theorem sadLevel_int_A (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    (hgrad : ∀ w w', M w + ⟪gM w, w' - w⟫ ≤ M w') (hM0 : M 0 ≤ B) (n : ℕ) {x : E × ℝ × ℝ}
    (hxC : (x.1, x.2.1) ∈ perspCone K lam) (hxq : x.2.2 ∈ Set.Icc (0 : ℝ) 2)
    (hal : sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) :
    ∫ u, (sadG U P dP B b ρ ω a x (est x u)).2.1 ∂(Q n : Measure Ξ) ≤ ω * x.2.1 + b + β - P x.2.2 := by
  have h1 := hH.bias n x hxC hxq hal ((0 : E), (1 : ℝ), (0 : ℝ))
  have e1 : ∀ g : E × ℝ × ℝ, sadPair g ((0 : E), (1 : ℝ), (0 : ℝ)) = g.2.1 := by
    intro g
    simp [sadPair]
  have e2 : sadNormSq U ρ σ ((0 : E), (1 : ℝ), (0 : ℝ)) = 1 := by
    simp [sadNormSq]
  simp only [e1, e2, Real.sqrt_one, mul_one] at h1
  have hF : (sadF U M gM P dP B b ρ ω a x).2.1 ≤ ω * x.2.1 + b - P x.2.2 := by
    simp only [sadF]
    have hg := hgrad (x.2.1⁻¹ • x.1) 0
    rw [zero_sub, inner_neg_right] at hg
    have hq := hxq.1
    have hneg : M (x.2.1⁻¹ • x.1) - B - ⟪gM (x.2.1⁻¹ • x.1), x.2.1⁻¹ • x.1⟫ ≤ 0 := by linarith
    have := mul_nonpos_of_nonneg_of_nonpos hq hneg
    linarith
  linarith [(abs_le.1 h1).2]


omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] in
theorem sadLevel_live_cases (x : E × ℝ × ℝ) :
    (sadLive U ρ lam σ Δ0 x = 0 ∧ ¬ sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) ∨
      (sadLive U ρ lam σ Δ0 x = 1 ∧ sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) := by
  by_cases hal : sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2
  · exact Or.inr ⟨sadLive_of_alive U hal, hal⟩
  · exact Or.inl ⟨sadLive_of_dead U hal, hal⟩

/-- The value read is integrable in the input. -/
theorem sadLevel_est_int (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    (Hr : ℝ) (hHr : ∀ x u, |(est x u).1 - B| ≤ Hr) (n : ℕ) (x : E × ℝ × ℝ) :
    Integrable (fun u => (est x u).1) (Q n : Measure Ξ) := by
  have h0 := hH.est_meas.comp (measurable_const.prodMk measurable_id : Measurable fun u : Ξ => (x, u))
  have hm : Measurable fun u : Ξ => (est x u).1 := measurable_fst.comp h0
  refine sadLevel_integrable hm (|B| + Hr) fun u => ?_
  have := hHr x u
  have e : (est x u).1 = ((est x u).1 - B) + B := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

/-- The `z` row of the read is bounded by `Γ` at an alive state of `C × [0, 2]`. -/
theorem sadLevel_A_bd (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    (hΓ : 0 ≤ Γ) {x : E × ℝ × ℝ} (hxC : (x.1, x.2.1) ∈ perspCone K lam) (hxq : x.2.2 ∈ Set.Icc (0 : ℝ) 2)
    (hal : sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) (u : Ξ) :
    |(sadG U P dP B b ρ ω a x (est x u)).2.1| ≤ Γ := by
  have hA : (sadG U P dP B b ρ ω a x (est x u)).2.1 ^ 2 ≤ sadDualSq U ρ σ (sadG U P dP B b ρ ω a x (est x u)) := by
    simp only [sadDualSq]
    have := div_nonneg (sq_nonneg ‖U.starProjection (sadG U P dP B b ρ ω a x (est x u)).1‖) hH.ρ_pos.le
    have := div_nonneg (sq_nonneg (sadG U P dP B b ρ ω a x (est x u)).2.2) hH.σ_pos.le
    nlinarith [sq_nonneg ‖Uᗮ.starProjection (sadG U P dP B b ρ ω a x (est x u)).1‖]
  have h1 := hA.trans (hH.bound x hxC hxq hal u)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hΓ]
  exact Real.sqrt_le_sqrt h1

/-- The `z` row is integrable in the input at an alive state of `C × [0, 2]`. -/
theorem sadLevel_A_int (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    (hΓ : 0 ≤ Γ) (n : ℕ) {x : E × ℝ × ℝ} (hxC : (x.1, x.2.1) ∈ perspCone K lam)
    (hxq : x.2.2 ∈ Set.Icc (0 : ℝ) 2) (hal : sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) :
    Integrable (fun u => (sadG U P dP B b ρ ω a x (est x u)).2.1) (Q n : Measure Ξ) := by
  have h0 := (sadLevel_measurable_read hH).comp
    (measurable_const.prodMk measurable_id : Measurable fun u : Ξ => (x, u))
  have hm : Measurable fun u : Ξ => (sadG U P dP B b ρ ω a x (est x u)).2.1 := measurable_fst.comp
    (measurable_snd.comp h0)
  exact sadLevel_integrable hm Γ (sadLevel_A_bd hH hΓ hxC hxq hal)

/-- The dual norm of the read is integrable in the input at an alive state of `C × [0, 2]`. -/
theorem sadLevel_D_int (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    (n : ℕ) {x : E × ℝ × ℝ} (hxC : (x.1, x.2.1) ∈ perspCone K lam)
    (hxq : x.2.2 ∈ Set.Icc (0 : ℝ) 2) (hal : sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) :
    Integrable (fun u => sadDualSq U ρ σ (sadG U P dP B b ρ ω a x (est x u))) (Q n : Measure Ξ) := by
  have h0 := (sadLevel_measurable_read hH).comp
    (measurable_const.prodMk measurable_id : Measurable fun u : Ξ => (x, u))
  have hm : Measurable fun u : Ξ => sadDualSq U ρ σ (sadG U P dP B b ρ ω a x (est x u)) :=
    (continuous_sadDualSq U ρ σ).measurable.comp h0
  refine sadLevel_integrable hm (Γ ^ 2) fun u => ?_
  rw [abs_of_nonneg (sadDualSq_nonneg U hH.ρ_pos.le hH.σ_pos.le _)]
  exact hH.bound x hxC hxq hal u

/-- `P(q) ≤ ω(λ + 3Δ₀) + b + β + Γ` at an alive state of `C × [0, 2]`. -/
theorem sadLevel_P_bd (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    (hgrad : ∀ w w', M w + ⟪gM w, w' - w⟫ ≤ M w') (hM0 : M 0 ≤ B) (hΓ : 0 ≤ Γ) (n : ℕ) {x : E × ℝ × ℝ}
    (hxC : (x.1, x.2.1) ∈ perspCone K lam) (hxq : x.2.2 ∈ Set.Icc (0 : ℝ) 2)
    (hal : sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) :
    P x.2.2 ≤ ω * (lam + 3 * Δ0) + b + β + Γ := by
  have h1 := sadLevel_int_A hH hgrad hM0 n hxC hxq hal
  have h2 := sadLevel_abs_integral_le (Q n : Measure Ξ) (fun u => (sadG U P dP B b ρ ω a x (est x u)).2.1) Γ
    (sadLevel_A_bd hH hΓ hxC hxq hal)
  have hz := sadAlive_z_le U hH.ρ_pos.le hH.σ_pos.le hH.Δ0_pos hal
  have h3 := (abs_le.1 h2).1
  have h4 : ω * x.2.1 ≤ ω * (lam + 3 * Δ0) := mul_le_mul_of_nonneg_left hz hH.ω_pos.le
  linarith

/-- `|M(w) - B| ≤ H + β_M` at an alive state of `C × [0, 2]`. -/
theorem sadLevel_M_bd (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    (Hr : ℝ) (hHr : ∀ x u, |(est x u).1 - B| ≤ Hr) (n : ℕ) {x : E × ℝ × ℝ}
    (hxC : (x.1, x.2.1) ∈ perspCone K lam) (hxq : x.2.2 ∈ Set.Icc (0 : ℝ) 2)
    (hal : sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) :
    |M (x.2.1⁻¹ • x.1) - B| ≤ Hr + βM := by
  have h1 := hH.value_bias n x hxC hxq hal
  have e : ∫ u, (est x u).1 ∂(Q n : Measure Ξ) - B = ∫ u, ((est x u).1 - B) ∂(Q n : Measure Ξ) := by
    rw [integral_sub (sadLevel_est_int hH Hr hHr n x) (integrable_const B), integral_const, probReal_univ,
      one_smul]
  have h2 := sadLevel_abs_integral_le (Q n : Measure Ξ) (fun u => (est x u).1 - B) Hr (hHr x)
  rw [← e] at h2
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  rw [abs_le]
  constructor <;> linarith

/-- (E-value) `1_x (M(w) - B) ≤ E[1_x (M̃ - B)] + β_M 1_x` on `C × [0, 2]`. -/
theorem sadLevel_E1 (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    (Hr : ℝ) (hHr : ∀ x u, |(est x u).1 - B| ≤ Hr) (n : ℕ) {x : E × ℝ × ℝ}
    (hxC : (x.1, x.2.1) ∈ perspCone K lam) (hxq : x.2.2 ∈ Set.Icc (0 : ℝ) 2) :
    sadLive U ρ lam σ Δ0 x * (M (x.2.1⁻¹ • x.1) - B) ≤
      ∫ u, sadLive U ρ lam σ Δ0 x * ((est x u).1 - B) ∂(Q n : Measure Ξ) + βM * sadLive U ρ lam σ Δ0 x := by
  rcases sadLevel_live_cases (Δ0 := Δ0) (lam := lam) (σ := σ) (ρ := ρ) (U := U) x with ⟨h, _⟩ | ⟨h, hal⟩
  · simp [h]
  · simp only [h, one_mul, mul_one]
    rw [integral_sub (sadLevel_est_int hH Hr hHr n x) (integrable_const B), integral_const, probReal_univ,
      one_smul]
    have := (abs_le.1 (hH.value_bias n x hxC hxq hal)).1
    linarith

/-- (E-ratio) `E[1_x (σ r Ã/z² + c D)] ≤ (2σ(ω/λ + (b + β)/λ²) + cV) 1_x` on `C × [0, 2]`. -/
theorem sadLevel_E2 (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    (hgrad : ∀ w w', M w + ⟪gM w, w' - w⟫ ≤ M w') (hM0 : M 0 ≤ B) (hΓ : 0 ≤ Γ)
    (hP0 : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q) (n : ℕ) {x : E × ℝ × ℝ}
    (hxC : (x.1, x.2.1) ∈ perspCone K lam) (hxq : x.2.2 ∈ Set.Icc (0 : ℝ) 2) {c : ℝ} (hc : 0 ≤ c) :
    ∫ u, sadLive U ρ lam σ Δ0 x * (σ * (2 - x.2.2) * (sadG U P dP B b ρ ω a x (est x u)).2.1 / x.2.1 ^ 2 +
        c * sadDualSq U ρ σ (sadG U P dP B b ρ ω a x (est x u))) ∂(Q n : Measure Ξ) ≤
      (2 * σ * (ω / lam + (b + β) / lam ^ 2) + c * V) * sadLive U ρ lam σ Δ0 x := by
  have hσ := hH.σ_pos
  have hω := hH.ω_pos
  have hlam := hH.lam_pos
  have hβ := hH.β_nonneg
  have hb0 := hH.b_nonneg
  rcases sadLevel_live_cases (Δ0 := Δ0) (lam := lam) (σ := σ) (ρ := ρ) (U := U) x with ⟨h, _⟩ | ⟨h, hal⟩
  · simp [h]
  · have hz : lam ≤ x.2.1 := hxC.1
    have hz0 : 0 < x.2.1 := hlam.trans_le hz
    simp only [h, one_mul, mul_one]
    have e : (fun u => σ * (2 - x.2.2) * (sadG U P dP B b ρ ω a x (est x u)).2.1 / x.2.1 ^ 2 +
        c * sadDualSq U ρ σ (sadG U P dP B b ρ ω a x (est x u))) =
        fun u => σ * (2 - x.2.2) / x.2.1 ^ 2 * (sadG U P dP B b ρ ω a x (est x u)).2.1 +
          c * sadDualSq U ρ σ (sadG U P dP B b ρ ω a x (est x u)) := by
      funext u
      ring
    rw [e, integral_add ((sadLevel_A_int hH hΓ n hxC hxq hal).const_mul _)
      ((sadLevel_D_int hH n hxC hxq hal).const_mul _), integral_const_mul, integral_const_mul]
    have hA := sadLevel_int_A hH hgrad hM0 n hxC hxq hal
    have hP := hP0 x.2.2 hxq
    have hD := hH.second n x hxC hxq hal
    have h5 : 0 ≤ 2 - x.2.2 := by linarith [hxq.2]
    have h6 : 2 - x.2.2 ≤ 2 := by linarith [hxq.1]
    have hk : 0 ≤ σ * (2 - x.2.2) / x.2.1 ^ 2 := by positivity
    have h1 : σ * (2 - x.2.2) / x.2.1 ^ 2 * ∫ u, (sadG U P dP B b ρ ω a x (est x u)).2.1 ∂(Q n : Measure Ξ) ≤
        σ * (2 - x.2.2) / x.2.1 ^ 2 * (ω * x.2.1 + b + β) :=
      mul_le_mul_of_nonneg_left (by linarith) hk
    have h2 : σ * (2 - x.2.2) / x.2.1 ^ 2 * (ω * x.2.1 + b + β) ≤ 2 * σ * (ω / lam + (b + β) / lam ^ 2) := by
      have e2 : σ * (2 - x.2.2) / x.2.1 ^ 2 * (ω * x.2.1 + b + β) =
          σ * (2 - x.2.2) * (ω / x.2.1 + (b + β) / x.2.1 ^ 2) := by
        field_simp
        ring
      rw [e2]
      have h3 : ω / x.2.1 ≤ ω / lam := div_le_div_of_nonneg_left hω.le hlam hz
      have h4 : (b + β) / x.2.1 ^ 2 ≤ (b + β) / lam ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hlam.le hz 2)
      have h7 : 0 ≤ ω / x.2.1 + (b + β) / x.2.1 ^ 2 := by positivity
      calc σ * (2 - x.2.2) * (ω / x.2.1 + (b + β) / x.2.1 ^ 2)
          ≤ σ * 2 * (ω / x.2.1 + (b + β) / x.2.1 ^ 2) := by gcongr
        _ ≤ σ * 2 * (ω / lam + (b + β) / lam ^ 2) := by gcongr
        _ = 2 * σ * (ω / lam + (b + β) / lam ^ 2) := by ring
    have h8 := mul_le_mul_of_nonneg_left hD hc
    linarith

/-- (E-penalty) `1_x P(q) ≤ (ω(λ + 3Δ₀) + b + β) 1_x - E[1_x Ã]` on `C × [0, 2]`. -/
theorem sadLevel_E3 (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    (hgrad : ∀ w w', M w + ⟪gM w, w' - w⟫ ≤ M w') (hM0 : M 0 ≤ B) (n : ℕ) {x : E × ℝ × ℝ}
    (hxC : (x.1, x.2.1) ∈ perspCone K lam) (hxq : x.2.2 ∈ Set.Icc (0 : ℝ) 2) :
    sadLive U ρ lam σ Δ0 x * P x.2.2 ≤ (ω * (lam + 3 * Δ0) + b + β) * sadLive U ρ lam σ Δ0 x -
      ∫ u, sadLive U ρ lam σ Δ0 x * (sadG U P dP B b ρ ω a x (est x u)).2.1 ∂(Q n : Measure Ξ) := by
  rcases sadLevel_live_cases (Δ0 := Δ0) (lam := lam) (σ := σ) (ρ := ρ) (U := U) x with ⟨h, _⟩ | ⟨h, hal⟩
  · simp [h]
  · simp only [h, one_mul, mul_one]
    have hA := sadLevel_int_A hH hgrad hM0 n hxC hxq hal
    have hz := sadAlive_z_le U hH.ρ_pos.le hH.σ_pos.le hH.Δ0_pos hal
    have : ω * x.2.1 ≤ ω * (lam + 3 * Δ0) := mul_le_mul_of_nonneg_left hz hH.ω_pos.le
    linarith

/-- The bounds of the functions of a step on `C × [0, 2]`. -/
theorem sadLevel_bounds (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    (hgrad : ∀ w w', M w + ⟪gM w, w' - w⟫ ≤ M w') (hM0 : M 0 ≤ B) (hΓ : 0 ≤ Γ)
    (hP0 : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q) {l1 l2 : ℝ} (hl2 : 0 ≤ l2)
    (hdP : ∀ q ∈ Set.Icc (0 : ℝ) 2, dP q ≤ l1 + l2 * P q) (Hr : ℝ) (hHr : ∀ x u, |(est x u).1 - B| ≤ Hr)
    {c : ℝ} (hc : 0 ≤ c) {x : E × ℝ × ℝ} (hxC : (x.1, x.2.1) ∈ perspCone K lam)
    (hxq : x.2.2 ∈ Set.Icc (0 : ℝ) 2) :
    |sadLive U ρ lam σ Δ0 x| ≤ 1 ∧
    |sadLive U ρ lam σ Δ0 x * (M (x.2.1⁻¹ • x.1) - B)| ≤ |Hr| + |βM| ∧
    (∀ u, |sadLive U ρ lam σ Δ0 x * ((est x u).1 - B)| ≤ |Hr|) ∧
    (∀ u, |sadLive U ρ lam σ Δ0 x * (sadG U P dP B b ρ ω a x (est x u)).2.1| ≤ Γ) ∧
    (∀ u, |sadLive U ρ lam σ Δ0 x * (σ * (2 - x.2.2) * (sadG U P dP B b ρ ω a x (est x u)).2.1 / x.2.1 ^ 2 +
        c * sadDualSq U ρ σ (sadG U P dP B b ρ ω a x (est x u)))| ≤ 2 * σ * Γ / lam ^ 2 + c * Γ ^ 2) ∧
    |sadLive U ρ lam σ Δ0 x * P x.2.2| ≤ ω * (lam + 3 * Δ0) + b + β + Γ ∧
    |sadLive U ρ lam σ Δ0 x * dP x.2.2| ≤ |l1| + l2 * (ω * (lam + 3 * Δ0) + b + β + Γ) + |dP 2| + 2 * LP := by
  have hσ := hH.σ_pos
  have hω := hH.ω_pos
  have hlam := hH.lam_pos
  have hΔ := hH.Δ0_pos
  have hβ := hH.β_nonneg
  have hb0 := hH.b_nonneg
  have hLP := hH.LP_nonneg
  have hPm : 0 ≤ ω * (lam + 3 * Δ0) + b + β + Γ := by positivity
  rcases sadLevel_live_cases (Δ0 := Δ0) (lam := lam) (σ := σ) (ρ := ρ) (U := U) x with ⟨h, _⟩ | ⟨h, hal⟩
  · simp only [h, zero_mul, abs_zero]
    have := mul_nonneg hl2 hPm
    refine ⟨zero_le_one, by positivity, fun u => abs_nonneg _, fun u => hΓ, fun u => by positivity, hPm, ?_⟩
    have := abs_nonneg l1
    have := abs_nonneg (dP 2)
    linarith
  · simp only [h, one_mul, abs_one, le_refl, true_and]
    refine ⟨?_, fun u => (hHr x u).trans (le_abs_self Hr), fun u => sadLevel_A_bd hH hΓ hxC hxq hal u, ?_, ?_, ?_⟩
    · exact (sadLevel_M_bd hH Hr hHr 0 hxC hxq hal).trans (by linarith [le_abs_self Hr, le_abs_self βM])
    · intro u
      have hz : lam ≤ x.2.1 := hxC.1
      have hz0 : 0 < x.2.1 := hlam.trans_le hz
      have hA := sadLevel_A_bd hH hΓ hxC hxq hal u
      have hq0 : 0 ≤ 2 - x.2.2 := by linarith [hxq.2]
      have hq2 : 2 - x.2.2 ≤ 2 := by linarith [hxq.1]
      have hD := hH.bound x hxC hxq hal u
      have hD0 := sadDualSq_nonneg U hH.ρ_pos.le hσ.le (sadG U P dP B b ρ ω a x (est x u))
      have h1 : |σ * (2 - x.2.2) * (sadG U P dP B b ρ ω a x (est x u)).2.1 / x.2.1 ^ 2| ≤
          2 * σ * Γ / lam ^ 2 := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hσ, abs_of_nonneg hq0,
          abs_of_pos (by positivity : 0 < x.2.1 ^ 2)]
        calc σ * (2 - x.2.2) * |(sadG U P dP B b ρ ω a x (est x u)).2.1| / x.2.1 ^ 2
            ≤ σ * 2 * Γ / x.2.1 ^ 2 := by gcongr
          _ ≤ σ * 2 * Γ / lam ^ 2 := by gcongr
          _ = 2 * σ * Γ / lam ^ 2 := by ring
      have h2 : |c * sadDualSq U ρ σ (sadG U P dP B b ρ ω a x (est x u))| ≤ c * Γ ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg hc hD0)]
        exact mul_le_mul_of_nonneg_left hD hc
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    · rw [abs_of_nonneg (hP0 _ hxq)]
      exact sadLevel_P_bd hH hgrad hM0 hΓ 0 hxC hxq hal
    · have hP := sadLevel_P_bd hH hgrad hM0 hΓ 0 hxC hxq hal
      have h1 := hdP x.2.2 hxq
      have h2 := hH.cap_P x.2.2 hxq
      have h3 : l2 * P x.2.2 ≤ l2 * (ω * (lam + 3 * Δ0) + b + β + Γ) := mul_le_mul_of_nonneg_left hP hl2
      have h4 : LP * (2 - x.2.2) ≤ 2 * LP := by nlinarith [hxq.1]
      have h5 := neg_abs_le (dP 2)
      have h6 := le_abs_self l1
      have h7 := abs_nonneg l1
      have h8 := mul_nonneg hl2 hPm
      have h9 := abs_nonneg (dP 2)
      rw [abs_le]
      constructor <;> linarith

end Run

/-- **Lemma "Levels of a run"**, the per-step level of a run. -/
theorem sadLevel : SadLevelSpec := by
  intro E Ξ _ _ _ _ _ _ U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP N l1 l2 h0 hH hMc hgrad hM0
    hηΓ hΓ hP0 hl2 hdP hN hT
  have hρ := hH.ρ_pos
  have hσ := hH.σ_pos
  have hη := hH.η_pos
  have hlam := hH.lam_pos
  have hΔ := hH.Δ0_pos
  obtain ⟨Hr, hHr⟩ := hH.read_bdd
  set G := sadNext U proj est P dP B b ρ ω lam σ η Δ0 a with hG_def
  set x0 : E × ℝ × ℝ := sadStart lam with hx0_def
  have hGm : Measurable fun p : (E × ℝ × ℝ) × Ξ => G p.1 p.2 :=
    measurable_sadNext U hH.proj_meas hH.est_meas hH.P_meas hH.dP_meas B b ρ ω lam σ η Δ0 a
  have hXm : ∀ i, Measurable fun ξ : ℕ → Ξ => iChain G x0 ξ i := fun i => by
    have h0 := (iChain_measurable (E × ℝ × ℝ) Ξ G hGm i).comp
      (measurable_const.prodMk measurable_id : Measurable fun ξ : ℕ → Ξ => (x0, ξ))
    exact h0
  have hpath : ∀ i ξ, ((iChain G x0 ξ i).1, (iChain G x0 ξ i).2.1) ∈ perspCone K lam ∧
      (iChain G x0 ξ i).2.2 ∈ Set.Icc (0 : ℝ) 2 := fun i ξ =>
    sadPath E Ξ U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP h0 hH ξ i
  -- the start is an alive state of `C × [0, 2]`; `V ≥ 0`
  have hal0 : sadNormSq U ρ σ (x0 - sadStart lam) ≤ (3 * Δ0) ^ 2 := by
    simp only [hx0_def, sub_self]
    simp [sadNormSq]
    positivity
  have hC0 : (x0.1, x0.2.1) ∈ perspCone K lam := ⟨le_rfl, by simpa [hx0_def, sadStart] using h0⟩
  have hq0 : x0.2.2 ∈ Set.Icc (0 : ℝ) 2 := ⟨le_rfl, zero_le_two⟩
  have hV : 0 ≤ V := le_trans (integral_nonneg fun u => sadDualSq_nonneg U hρ.le hσ.le _)
    (hH.second 0 x0 hC0 hq0 hal0)
  set c1 : ℝ := η * √σ / (2 * lam ^ 2) + 2 * η * σ / lam ^ 3 with hc1_def
  have hc1 : 0 ≤ c1 := by positivity
  -- the functions of a step
  set HM : (E × ℝ × ℝ) × Ξ → ℝ := fun p => sadLive U ρ lam σ Δ0 p.1 * ((est p.1 p.2).1 - B) with hHM
  set HA : (E × ℝ × ℝ) × Ξ → ℝ := fun p =>
    sadLive U ρ lam σ Δ0 p.1 * (sadG U P dP B b ρ ω a p.1 (est p.1 p.2)).2.1 with hHA
  set HR : (E × ℝ × ℝ) × Ξ → ℝ := fun p => sadLive U ρ lam σ Δ0 p.1 *
    (σ * (2 - p.1.2.2) * (sadG U P dP B b ρ ω a p.1 (est p.1 p.2)).2.1 / p.1.2.1 ^ 2 +
      c1 * sadDualSq U ρ σ (sadG U P dP B b ρ ω a p.1 (est p.1 p.2))) with hHR
  have hgm := sadLevel_measurable_read hH
  have hlv := measurable_sadLive U ρ lam σ Δ0 (E := E)
  have hlv2 : Measurable fun p : (E × ℝ × ℝ) × Ξ => sadLive U ρ lam σ Δ0 p.1 := hlv.comp measurable_fst
  have hA2 : Measurable fun p : (E × ℝ × ℝ) × Ξ => (sadG U P dP B b ρ ω a p.1 (est p.1 p.2)).2.1 :=
    measurable_fst.comp (measurable_snd.comp hgm)
  have hD2 : Measurable fun p : (E × ℝ × ℝ) × Ξ => sadDualSq U ρ σ (sadG U P dP B b ρ ω a p.1 (est p.1 p.2)) :=
    (continuous_sadDualSq U ρ σ).measurable.comp hgm
  have hq2 : Measurable fun p : (E × ℝ × ℝ) × Ξ => p.1.2.2 := by fun_prop
  have hz2 : Measurable fun p : (E × ℝ × ℝ) × Ξ => p.1.2.1 := by fun_prop
  have hHMm : Measurable HM := hlv2.mul ((measurable_fst.comp hH.est_meas).sub_const B)
  have hHAm : Measurable HA := hlv2.mul hA2
  have hHRm : Measurable HR := hlv2.mul ((((measurable_const.mul (measurable_const.sub hq2)).mul hA2).div
    (hz2.pow_const 2)).add (measurable_const.mul hD2))
  have hw : Measurable fun x : E × ℝ × ℝ => x.2.1⁻¹ • x.1 :=
    (measurable_inv.comp (by fun_prop : Measurable fun x : E × ℝ × ℝ => x.2.1)).smul measurable_fst
  have hFs : Measurable fun x : E × ℝ × ℝ => sadLive U ρ lam σ Δ0 x * (M (x.2.1⁻¹ • x.1) - B) :=
    hlv.mul ((hMc.measurable.comp hw).sub_const B)
  have hPs : Measurable fun x : E × ℝ × ℝ => sadLive U ρ lam σ Δ0 x * P x.2.2 :=
    hlv.mul (hH.P_meas.comp (by fun_prop))
  have hDs : Measurable fun x : E × ℝ × ℝ => sadLive U ρ lam σ Δ0 x * dP x.2.2 :=
    hlv.mul (hH.dP_meas.comp (by fun_prop))
  have hpair : ∀ i, Measurable fun ξ : ℕ → Ξ => (iChain G x0 ξ i, ξ i) := fun i =>
    (hXm i).prodMk (measurable_pi_apply i)
  have hIs : ∀ (H : (E × ℝ × ℝ) × Ξ → ℝ), Measurable H → ∀ i,
      Measurable fun ξ : ℕ → Ξ => ∫ u, H (iChain G x0 ξ i, u) ∂(Q i : Measure Ξ) := fun H hH i =>
    (sadLevel_measurable_integral H hH (Q i : Measure Ξ)).comp (hXm i)
  -- bounds along the paths
  have hbd := fun i ξ => sadLevel_bounds hH hgrad hM0 hΓ hP0 hl2 hdP Hr hHr hc1 (hpath i ξ).1 (hpath i ξ).2
  -- integrability
  have iF : ∀ i, Integrable (fun ξ => sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) *
      (M ((iChain G x0 ξ i).2.1⁻¹ • (iChain G x0 ξ i).1) - B)) (iLaw Q) := fun i =>
    sadLevel_integrable (hFs.comp (hXm i)) _ fun ξ => (hbd i ξ).2.1
  have iL : ∀ i, Integrable (fun ξ => sadLive U ρ lam σ Δ0 (iChain G x0 ξ i)) (iLaw Q) := fun i =>
    sadLevel_integrable (hlv.comp (hXm i)) _ fun ξ => (hbd i ξ).1
  have iP : ∀ i, Integrable (fun ξ => sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) * P (iChain G x0 ξ i).2.2)
      (iLaw Q) := fun i => sadLevel_integrable (hPs.comp (hXm i)) _ fun ξ => (hbd i ξ).2.2.2.2.2.1
  have iD : ∀ i, Integrable (fun ξ => sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) * dP (iChain G x0 ξ i).2.2)
      (iLaw Q) := fun i => sadLevel_integrable (hDs.comp (hXm i)) _ fun ξ => (hbd i ξ).2.2.2.2.2.2
  have iM : ∀ i, Integrable (fun ξ => HM (iChain G x0 ξ i, ξ i)) (iLaw Q) := fun i =>
    sadLevel_integrable (hHMm.comp (hpair i)) _ fun ξ => (hbd i ξ).2.2.1 (ξ i)
  have iA : ∀ i, Integrable (fun ξ => HA (iChain G x0 ξ i, ξ i)) (iLaw Q) := fun i =>
    sadLevel_integrable (hHAm.comp (hpair i)) _ fun ξ => (hbd i ξ).2.2.2.1 (ξ i)
  have iR : ∀ i, Integrable (fun ξ => HR (iChain G x0 ξ i, ξ i)) (iLaw Q) := fun i =>
    sadLevel_integrable (hHRm.comp (hpair i)) _ fun ξ => (hbd i ξ).2.2.2.2.1 (ξ i)
  have iIM : ∀ i, Integrable (fun ξ => ∫ u, HM (iChain G x0 ξ i, u) ∂(Q i : Measure Ξ)) (iLaw Q) := fun i =>
    sadLevel_integrable (hIs HM hHMm i) _ fun ξ =>
      sadLevel_abs_integral_le (Q i : Measure Ξ) _ _ (hbd i ξ).2.2.1
  have iIA : ∀ i, Integrable (fun ξ => ∫ u, HA (iChain G x0 ξ i, u) ∂(Q i : Measure Ξ)) (iLaw Q) := fun i =>
    sadLevel_integrable (hIs HA hHAm i) _ fun ξ =>
      sadLevel_abs_integral_le (Q i : Measure Ξ) _ _ (hbd i ξ).2.2.2.1
  have iIR : ∀ i, Integrable (fun ξ => ∫ u, HR (iChain G x0 ξ i, u) ∂(Q i : Measure Ξ)) (iLaw Q) := fun i =>
    sadLevel_integrable (hIs HR hHRm i) _ fun ξ =>
      sadLevel_abs_integral_le (Q i : Measure Ξ) _ _ (hbd i ξ).2.2.2.2.1
  -- the step lemma for the three functions of a step
  have sM : ∀ i, ∫ ξ, HM (iChain G x0 ξ i, ξ i) ∂iLaw Q =
      ∫ ξ, ∫ u, HM (iChain G x0 ξ i, u) ∂(Q i : Measure Ξ) ∂iLaw Q := fun i =>
    integral_iChain_step_path G Q HM |Hr| hGm hHMm x0 i fun ξ => (hbd i ξ).2.2.1
  have sA : ∀ i, ∫ ξ, HA (iChain G x0 ξ i, ξ i) ∂iLaw Q =
      ∫ ξ, ∫ u, HA (iChain G x0 ξ i, u) ∂(Q i : Measure Ξ) ∂iLaw Q := fun i =>
    integral_iChain_step_path G Q HA Γ hGm hHAm x0 i fun ξ => (hbd i ξ).2.2.2.1
  have sR : ∀ i, ∫ ξ, HR (iChain G x0 ξ i, ξ i) ∂iLaw Q =
      ∫ ξ, ∫ u, HR (iChain G x0 ξ i, u) ∂(Q i : Measure Ξ) ∂iLaw Q := fun i =>
    integral_iChain_step_path G Q HR _ hGm hHRm x0 i fun ξ => (hbd i ξ).2.2.2.2.1
  -- the expectations, step by step
  set k2 : ℝ := 2 * σ * (ω / lam + (b + β) / lam ^ 2) + c1 * V with hk2
  set k3 : ℝ := ω * (lam + 3 * Δ0) + b + β with hk3
  have E1 : ∀ i, ∫ ξ, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) *
      (M ((iChain G x0 ξ i).2.1⁻¹ • (iChain G x0 ξ i).1) - B) ∂iLaw Q ≤
      ∫ ξ, HM (iChain G x0 ξ i, ξ i) ∂iLaw Q +
        βM * ∫ ξ, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) ∂iLaw Q := by
    intro i
    rw [sM i, ← integral_const_mul, ← integral_add (iIM i) ((iL i).const_mul βM)]
    exact integral_mono (iF i) ((iIM i).add ((iL i).const_mul βM)) fun ξ =>
      sadLevel_E1 hH Hr hHr i (hpath i ξ).1 (hpath i ξ).2
  have E2 : ∀ i, ∫ ξ, HR (iChain G x0 ξ i, ξ i) ∂iLaw Q ≤
      k2 * ∫ ξ, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) ∂iLaw Q := by
    intro i
    rw [sR i, ← integral_const_mul]
    exact integral_mono (iIR i) ((iL i).const_mul k2) fun ξ =>
      sadLevel_E2 hH hgrad hM0 hΓ hP0 i (hpath i ξ).1 (hpath i ξ).2 hc1
  have E3 : ∀ i, ∫ ξ, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) * P (iChain G x0 ξ i).2.2 ∂iLaw Q ≤
      k3 * ∫ ξ, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) ∂iLaw Q - ∫ ξ, HA (iChain G x0 ξ i, ξ i) ∂iLaw Q := by
    intro i
    rw [sA i, ← integral_const_mul, ← integral_sub ((iL i).const_mul k3) (iIA i)]
    exact integral_mono (iP i) (((iL i).const_mul k3).sub (iIA i)) fun ξ =>
      sadLevel_E3 hH hgrad hM0 i (hpath i ξ).1 (hpath i ξ).2
  have E4 : ∀ i, ∫ ξ, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) * dP (iChain G x0 ξ i).2.2 ∂iLaw Q ≤
      l1 * ∫ ξ, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) ∂iLaw Q +
        l2 * ∫ ξ, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) * P (iChain G x0 ξ i).2.2 ∂iLaw Q := by
    intro i
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((iL i).const_mul l1) ((iP i).const_mul l2)]
    refine integral_mono (iD i) (((iL i).const_mul l1).add ((iP i).const_mul l2)) fun ξ => ?_
    rcases sadLevel_live_cases (Δ0 := Δ0) (lam := lam) (σ := σ) (ρ := ρ) (U := U) (iChain G x0 ξ i) with
      ⟨h, _⟩ | ⟨h, _⟩
    · simp [h]
    · simp only [h, one_mul, mul_one]
      exact hdP _ (hpath i ξ).2
  -- the pathwise inequalities
  have PW1 : ∀ ξ, ∑ i ∈ Finset.range N, HM (iChain G x0 ξ i, ξ i) ≤
      ∑ i ∈ Finset.range N, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) * dP (iChain G x0 ξ i).2.2 +
        2 * σ / (η * lam) + ∑ i ∈ Finset.range N, HR (iChain G x0 ξ i, ξ i) := fun ξ =>
    sadLevel_read_sum hH (fun i => iChain G x0 ξ i) ξ rfl (fun i => rfl) (fun i => (hpath i ξ).1)
      (fun i => (hpath i ξ).2) N
  have PW2 : ∀ ξ, -∑ i ∈ Finset.range N, HA (iChain G x0 ξ i, ξ i) ≤ 4 * Δ0 / η := fun ξ => by
    have h1 : -∑ i ∈ Finset.range N, HA (iChain G x0 ξ i, ξ i) ≤ ((iChain G x0 ξ N).2.1 - lam) / η :=
      sadLevel_z_sum hH (fun i => iChain G x0 ξ i) ξ rfl (fun i => rfl) (fun i => (hpath i ξ).2) N
    have h2 : (iChain G x0 ξ N).2.1 ≤ lam + 4 * Δ0 := sadLevel_z_le h0 hH hΓ hηΓ ξ N
    have h3 : ((iChain G x0 ξ N).2.1 - lam) / η ≤ 4 * Δ0 / η :=
      div_le_div_of_nonneg_right (by linarith) hη.le
    exact h1.trans h3
  -- integrate the pathwise inequalities
  have iSM := integrable_finsetSum (Finset.range N) fun i _ => iM i
  have iSD := integrable_finsetSum (Finset.range N) fun i _ => iD i
  have iSR := integrable_finsetSum (Finset.range N) fun i _ => iR i
  have iSA := integrable_finsetSum (Finset.range N) fun i _ => iA i
  have iRHS : Integrable (fun ξ => ∑ i ∈ Finset.range N, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) *
      dP (iChain G x0 ξ i).2.2 + 2 * σ / (η * lam) + ∑ i ∈ Finset.range N, HR (iChain G x0 ξ i, ξ i)) (iLaw Q) :=
    (iSD.add (integrable_const _)).add iSR
  have I1 : ∑ i ∈ Finset.range N, ∫ ξ, HM (iChain G x0 ξ i, ξ i) ∂iLaw Q ≤
      ∑ i ∈ Finset.range N, ∫ ξ, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) * dP (iChain G x0 ξ i).2.2 ∂iLaw Q +
        2 * σ / (η * lam) + ∑ i ∈ Finset.range N, ∫ ξ, HR (iChain G x0 ξ i, ξ i) ∂iLaw Q := by
    have h := integral_mono iSM iRHS PW1
    have e : ∫ ξ, (∑ i ∈ Finset.range N, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) * dP (iChain G x0 ξ i).2.2 +
        2 * σ / (η * lam) + ∑ i ∈ Finset.range N, HR (iChain G x0 ξ i, ξ i)) ∂iLaw Q =
        ∫ ξ, ∑ i ∈ Finset.range N, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) * dP (iChain G x0 ξ i).2.2 ∂iLaw Q +
          2 * σ / (η * lam) + ∫ ξ, ∑ i ∈ Finset.range N, HR (iChain G x0 ξ i, ξ i) ∂iLaw Q := by
      rw [integral_add (f := fun ξ => ∑ i ∈ Finset.range N, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) *
          dP (iChain G x0 ξ i).2.2 + 2 * σ / (η * lam)) (g := fun ξ => ∑ i ∈ Finset.range N, HR (iChain G x0 ξ i, ξ i))
          (iSD.add (integrable_const _)) iSR,
        integral_add (f := fun ξ => ∑ i ∈ Finset.range N, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) *
          dP (iChain G x0 ξ i).2.2) (g := fun _ => 2 * σ / (η * lam)) iSD (integrable_const _),
        integral_const, probReal_univ, one_smul]
    rw [e, integral_finsetSum _ (fun i _ => iM i), integral_finsetSum _ (fun i _ => iD i),
      integral_finsetSum _ (fun i _ => iR i)] at h
    exact h
  have I2 : -∑ i ∈ Finset.range N, ∫ ξ, HA (iChain G x0 ξ i, ξ i) ∂iLaw Q ≤ 4 * Δ0 / η := by
    have iNA : Integrable (fun ξ => -∑ i ∈ Finset.range N, HA (iChain G x0 ξ i, ξ i)) (iLaw Q) := iSA.neg
    have h := integral_mono iNA (integrable_const (4 * Δ0 / η)) PW2
    rw [integral_const, probReal_univ, one_smul, integral_neg, integral_finsetSum _ (fun i _ => iA i)] at h
    exact h
  -- the sums of the step inequalities
  have hTs : ∫ ξ, ∑ i ∈ Finset.range N, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) ∂iLaw Q =
      ∑ i ∈ Finset.range N, ∫ ξ, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) ∂iLaw Q :=
    integral_finsetSum _ (fun i _ => iL i)
  set T : ℝ := ∑ i ∈ Finset.range N, ∫ ξ, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) ∂iLaw Q with hT_def
  have S1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) => E1 i
  have S2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) => E2 i
  have S3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) => E3 i
  have S4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) => E4 i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at S1
  rw [← Finset.mul_sum] at S2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at S3
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at S4
  rw [hTs] at hT ⊢
  rw [integral_finsetSum _ (fun i _ => iF i)]
  -- the real inequality
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  have hiη : 1 / η ≤ 2 * T := by linarith
  have f1 : l2 * (4 * Δ0 / η) ≤ l2 * (8 * Δ0 * T) := by
    apply mul_le_mul_of_nonneg_left _ hl2
    have e : 4 * Δ0 / η = 4 * Δ0 * (1 / η) := by ring
    rw [e]
    nlinarith
  have f2 : 2 * σ / (η * lam) ≤ 4 * σ / lam * T := by
    have e : 2 * σ / (η * lam) = 2 * σ / lam * (1 / η) := by field_simp
    rw [e]
    have h2 : 0 ≤ 2 * σ / lam := by positivity
    calc 2 * σ / lam * (1 / η) ≤ 2 * σ / lam * (2 * T) := mul_le_mul_of_nonneg_left hiη h2
      _ = 4 * σ / lam * T := by ring
  have f3 : c1 * V ≤ 2 * η * V * σ / lam ^ 3 + η * V * √σ / lam ^ 2 := by
    have h1 : c1 * V = η * √σ * V / (2 * lam ^ 2) + 2 * η * V * σ / lam ^ 3 := by
      simp only [hc1_def]
      ring
    have h3 : 0 ≤ η * V * √σ / lam ^ 2 := by positivity
    have h4 : η * √σ * V / (2 * lam ^ 2) = (η * V * √σ / lam ^ 2) / 2 := by
      field_simp
    linarith
  have f4 := mul_le_mul_of_nonneg_right f3 hT0
  have f5 : 0 ≤ 2 * l2 * lam * T := by positivity
  have hS2 : k2 * T = 2 * σ * (ω / lam + (b + β) / lam ^ 2) * T + c1 * V * T := by
    simp only [hk2]
    ring
  have hfin : ∑ i ∈ Finset.range N, ∫ ξ, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) *
      (M ((iChain G x0 ξ i).2.1⁻¹ • (iChain G x0 ξ i).1) - B) ∂iLaw Q ≤
      βM * T + l1 * T + l2 * (k3 * T + 4 * Δ0 / η) + 2 * σ / (η * lam) + k2 * T := by
    have h5 := mul_le_mul_of_nonneg_left (show ∑ i ∈ Finset.range N,
      ∫ ξ, sadLive U ρ lam σ Δ0 (iChain G x0 ξ i) * P (iChain G x0 ξ i).2.2 ∂iLaw Q ≤ k3 * T + 4 * Δ0 / η by
        linarith) hl2
    linarith
  have e : (βM + l1 + l2 * k3 + 2 * l2 * (lam + 4 * Δ0) + 2 * σ * (ω / lam + (b + β) / lam ^ 2) +
      4 * σ / lam + 2 * η * V * σ / lam ^ 3 + η * V * √σ / lam ^ 2) * T =
      βM * T + l1 * T + l2 * (k3 * T) + 2 * l2 * lam * T + l2 * (8 * Δ0 * T) +
        2 * σ * (ω / lam + (b + β) / lam ^ 2) * T + 4 * σ / lam * T +
        (2 * η * V * σ / lam ^ 3 + η * V * √σ / lam ^ 2) * T := by ring
  rw [e]
  nlinarith

end BcoDim.Lib
