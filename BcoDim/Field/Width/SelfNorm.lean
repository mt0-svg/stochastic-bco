/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.SelfNorm
public import BcoDim.Field.Anchor.Setting

@[expose] public section

/-!
# The self-normalised bound without a standard Borel space

`supermartingale_expProc`, `supermartingale_integral_expProc` and `measure_exists_selfNorm_ge_le` of
`BcoDim/Width/SelfNorm.lean` with the randomness of a round in an arbitrary measurable space `β`: the freezing step is
`BcoDim.Lib.Probability.condExp_freeze_indep` (independence and Fubini) in place of `Conc.condExp_freeze` (a conditional
distribution, which needs `StandardBorelSpace β`). On a setting under a field noise the draw of a round is
`(W_t, θ_t) ∈ Euc d × Θ` with `Θ` arbitrary; `LGSettingF.measure_exists_selfNorm_ge_leF` reads the bound for increments
of `U_t = (W_t, Z_t)` with the moment generating function bounded under the noise law of the round. The other lemmas
of the N3 file do not use a standard Borel space and are used as they stand.
-/

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped InnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Probability

namespace BcoDim.Width

variable {Ω β E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace β] {ν : ℕ → Measure β}
  {F : Filtration ℕ m0} {U : ℕ → Ω → β}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The supermartingale of one direction.** For frozen bounded increments with the operator bound on their moment
generating function, `T ↦ exp(⟨θ, S_T⟩ - ⟨θ, N_T θ⟩/2)` is a supermartingale, for every `θ` and every `V₀`. -/
theorem supermartingale_expProcF (hU : ∀ t, Measurable[F (t + 1)] (U t))
    (hind : ∀ t, Indep (F t) (MeasurableSpace.comap (U t) inferInstance) μ) (hlaw : ∀ t, μ.map (U t) = ν t)
    {h : ℕ → Ω × β → E} (hh : ∀ t, Measurable[(F t).prod inferInstance] (h t)) {B : ℝ}
    (hB : ∀ t p, ‖h t p‖ ≤ B) {Γ : ℕ → Ω → E →L[ℝ] E} (hΓ : ∀ t, Measurable[F t] (Γ t))
    (hΓpos : ∀ t ω, (Γ t ω).IsPositive)
    (hmgf : ∀ t ω θ, ∫ u, exp ⟪θ, h t (ω, u)⟫_ℝ ∂(ν t) ≤ exp (⟪θ, Γ t ω θ⟫_ℝ / 2)) (V₀ : E →L[ℝ] E) (θ : E) :
    Supermartingale (expProc h U V₀ Γ θ) F μ := by
  refine supermartingale_nat (fun T => (measurable_expProc hU hh hΓ V₀ θ T).stronglyMeasurable)
    (integrable_expProc hU hh hB hΓ hΓpos V₀ θ) fun T => ?_
  -- the next value as a frozen function of `(ω, U_T ω)`
  obtain ⟨g, hg⟩ : ∃ g : Ω × β → ℝ, g = fun p => expProc h U V₀ Γ θ T p.1 *
      exp (⟪θ, h T p⟫_ℝ - ⟪θ, Γ T p.1 θ⟫_ℝ / 2) := ⟨_, rfl⟩
  have hnext : expProc h U V₀ Γ θ (T + 1) = fun ω => g (ω, U T ω) := by
    funext ω
    rw [hg, expProc_succ]
  have hgm : Measurable[(F T).prod inferInstance] g := by
    rw [hg]
    let _ : MeasurableSpace Ω := F T
    have hE : Measurable (expProc h U V₀ Γ θ T) := measurable_expProc hU hh hΓ V₀ θ T
    have hap : Continuous (fun A : E →L[ℝ] E ↦ ⟪θ, A θ⟫_ℝ) := by fun_prop
    exact (hE.comp measurable_fst).mul
      (((measurable_const.inner (hh T)).sub (((hap.measurable.comp (hΓ T)).comp measurable_fst).div_const 2)).exp)
  have hfr := condExp_freeze_indep (F.le T) ((hU T).mono (F.le (T + 1)) le_rfl) (hind T) hgm.stronglyMeasurable
    (by rw [← hnext]; exact integrable_expProc hU hh hB hΓ hΓpos V₀ θ (T + 1))
  rw [hnext]
  filter_upwards [hfr] with ω hω
  rw [hω, hlaw T, hg]
  simp only
  rw [integral_const_mul]
  have hsplit : (fun u => exp (⟪θ, h T (ω, u)⟫_ℝ - ⟪θ, Γ T ω θ⟫_ℝ / 2)) =
      fun u => exp ⟪θ, h T (ω, u)⟫_ℝ / exp (⟪θ, Γ T ω θ⟫_ℝ / 2) := by
    funext u
    rw [exp_sub]
  rw [hsplit, integral_div]
  have hle : (∫ u, exp ⟪θ, h T (ω, u)⟫_ℝ ∂(ν T)) / exp (⟪θ, Γ T ω θ⟫_ℝ / 2) ≤ 1 := by
    rw [div_le_one (exp_pos _)]
    exact hmgf T ω θ
  have hpos : 0 ≤ expProc h U V₀ Γ θ T ω := (exp_pos _).le
  calc expProc h U V₀ Γ θ T ω * ((∫ u, exp ⟪θ, h T (ω, u)⟫_ℝ ∂(ν T)) / exp (⟪θ, Γ T ω θ⟫_ℝ / 2)) ≤
      expProc h U V₀ Γ θ T ω * 1 := mul_le_mul_of_nonneg_left hle hpos
    _ = expProc h U V₀ Γ θ T ω := mul_one _


/-- **The mixture of the directions** is a supermartingale (method of mixtures over the Lebesgue measure of `E`). -/
theorem supermartingale_integral_expProcF (hU : ∀ t, Measurable[F (t + 1)] (U t))
    (hind : ∀ t, Indep (F t) (MeasurableSpace.comap (U t) inferInstance) μ) (hlaw : ∀ t, μ.map (U t) = ν t)
    {h : ℕ → Ω × β → E} (hh : ∀ t, Measurable[(F t).prod inferInstance] (h t)) {B : ℝ}
    (hB : ∀ t p, ‖h t p‖ ≤ B) {Γ : ℕ → Ω → E →L[ℝ] E} (hΓ : ∀ t, Measurable[F t] (Γ t))
    (hΓpos : ∀ t ω, (Γ t ω).IsPositive)
    (hmgf : ∀ t ω θ, ∫ u, exp ⟪θ, h t (ω, u)⟫_ℝ ∂(ν t) ≤ exp (⟪θ, Γ t ω θ⟫_ℝ / 2)) {V₀ : E →L[ℝ] E}
    (hV₀ : V₀.IsPositive) (hV₀u : IsUnit V₀) :
    Supermartingale (fun T ω ↦ ∫ θ : E, expProc h U V₀ Γ θ T ω) F μ := by
  refine LMLExplore.supermartingale_integral_of_integrable
    (fun θ ↦ supermartingale_expProcF hU hind hlaw hh hB hΓ hΓpos hmgf V₀ θ)
    (fun _ _ _ ↦ (exp_pos _).le) (fun T ↦ measurable_expProc_prod hU hh hΓ V₀ T) ?_
  refine (LMLExplore.integrable_exp_inner_sub_inner_apply hV₀ hV₀u one_pos 0).congr (ae_of_all _ fun θ ↦ ?_)
  simp [expProc, vsum, gsum]

/-- **The self-normalised bound.** Under the hypotheses of `supermartingale_expProcF`, for a positive definite `V₀` and
`δ > 0`: `P(∃ T, 2 log(1/δ) + log(det N_T / det V₀) ≤ ⟨S_T, N_T⁻¹ S_T⟩) ≤ δ`. -/
theorem measure_exists_selfNorm_ge_leF (hU : ∀ t, Measurable[F (t + 1)] (U t))
    (hind : ∀ t, Indep (F t) (MeasurableSpace.comap (U t) inferInstance) μ) (hlaw : ∀ t, μ.map (U t) = ν t)
    {h : ℕ → Ω × β → E} (hh : ∀ t, Measurable[(F t).prod inferInstance] (h t)) {B : ℝ}
    (hB : ∀ t p, ‖h t p‖ ≤ B) {Γ : ℕ → Ω → E →L[ℝ] E} (hΓ : ∀ t, Measurable[F t] (Γ t))
    (hΓpos : ∀ t ω, (Γ t ω).IsPositive)
    (hmgf : ∀ t ω θ, ∫ u, exp ⟪θ, h t (ω, u)⟫_ℝ ∂(ν t) ≤ exp (⟪θ, Γ t ω θ⟫_ℝ / 2)) {V₀ : E →L[ℝ] E}
    (hV₀ : V₀.IsPositive) (hV₀u : IsUnit V₀) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ T, 2 * log (1 / δ) +
        log (LinearMap.det (gsum V₀ Γ T ω : E →ₗ[ℝ] E) / LinearMap.det (V₀ : E →ₗ[ℝ] E)) ≤
      ⟪vsum h U T ω, Ring.inverse (gsum V₀ Γ T ω) (vsum h U T ω)⟫_ℝ} ≤ ENNReal.ofReal δ := by
  obtain ⟨D₀, hD₀def⟩ : ∃ D₀, D₀ = LinearMap.det (V₀ : E →ₗ[ℝ] E) := ⟨_, rfl⟩
  have hD₀ : 0 < D₀ := hD₀def ▸ det_pos_of_isPositive_isUnit hV₀ hV₀u
  have hKd : 0 < (2 * π) ^ finrank ℝ E := by positivity
  have hM0 (ω : Ω) : ∫ θ : E, expProc h U V₀ Γ θ 0 ω = √((2 * π) ^ finrank ℝ E / D₀) := by
    rw [integral_expProc hΓpos hV₀ hV₀u h 0 ω, hD₀def]
    simp [vsum, gsum]
  have hK : 0 < √((2 * π) ^ finrank ℝ E / D₀) := Real.sqrt_pos.2 (div_pos hKd hD₀)
  have hville := (supermartingale_integral_expProcF hU hind hlaw hh hB hΓ hΓpos hmgf hV₀ hV₀u).measure_exists_le_le
    (fun T ↦ ae_of_all _ fun ω ↦ integral_nonneg fun θ ↦ (exp_pos _).le) (div_pos hK hδ)
  simp only [hM0, integral_const, probReal_univ, one_smul] at hville
  rw [div_div_cancel₀ hK.ne'] at hville
  refine (measure_mono fun ω hω ↦ ?_).trans hville
  obtain ⟨T, hT⟩ := hω
  refine ⟨T, ?_⟩
  rw [integral_expProc hΓpos hV₀ hV₀u h T ω]
  obtain ⟨D, hDdef⟩ : ∃ D, D = LinearMap.det (gsum V₀ Γ T ω : E →ₗ[ℝ] E) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = ⟪vsum h U T ω, Ring.inverse (gsum V₀ Γ T ω) (vsum h U T ω)⟫_ℝ := ⟨_, rfl⟩
  rw [← hDdef, ← hQdef]
  rw [← hDdef, ← hQdef, ← hD₀def] at hT
  have hD : 0 < D := hDdef ▸ det_pos_of_isPositive_isUnit (isPositive_gsum hΓpos hV₀ T ω)
    (isUnit_gsum hΓpos hV₀ hV₀u T ω)
  have hlog : log (1 / δ) + log (D / D₀) / 2 ≤ Q / 2 := by linarith
  have hsqrt : √(D / D₀) = exp (log (D / D₀) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hD hD₀)]
    ring_nf
  have hmul : (2 * π) ^ finrank ℝ E / D * (D / D₀) = (2 * π) ^ finrank ℝ E / D₀ := by
    field_simp
  calc √((2 * π) ^ finrank ℝ E / D₀) / δ
      = √((2 * π) ^ finrank ℝ E / D) * (1 / δ * √(D / D₀)) := by
        rw [mul_left_comm, ← Real.sqrt_mul (div_nonneg hKd.le hD.le), hmul, one_div_mul_eq_div]
    _ ≤ √((2 * π) ^ finrank ℝ E / D) * exp (Q / 2) := by
        gcongr
        rw [hsqrt, ← exp_log (one_div_pos.2 hδ), ← exp_add]
        exact exp_le_exp.2 hlog

end BcoDim.Width

namespace BcoDim.Anchor.LGSettingF

open BcoDim.Width BcoDim.Lib.Bandit

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (G : LGSettingF d Ω)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- **The self-normalised bound** on a setting under a field noise, for increments of `U_t = (W_t, Z_t)` whose
moment generating function is bounded under the noise law of the round. -/
theorem measure_exists_selfNorm_ge_leF {h : ℕ → Ω × (Euc d × ℝ) → E}
    (hh : ∀ t, Measurable[(G.F t).prod inferInstance] (h t)) {B : ℝ} (hB : ∀ t p, ‖h t p‖ ≤ B)
    {Γ : ℕ → Ω → E →L[ℝ] E} (hΓ : ∀ t, Measurable[G.F t] (Γ t)) (hΓpos : ∀ t ω, (Γ t ω).IsPositive)
    (hmgf : ∀ t ω θ, ∫ u, exp ⟪θ, h t (ω, u)⟫_ℝ ∂(nuF d (G.lawAt t ω)) ≤ exp (⟪θ, Γ t ω θ⟫_ℝ / 2))
    {V₀ : E →L[ℝ] E} (hV₀ : V₀.IsPositive) (hV₀u : IsUnit V₀) {δ : ℝ} (hδ : 0 < δ) :
    G.P {ω | ∃ T, 2 * log (1 / δ) +
        log (LinearMap.det (gsum V₀ Γ T ω : E →ₗ[ℝ] E) / LinearMap.det (V₀ : E →ₗ[ℝ] E)) ≤
      ⟪vsum h G.U T ω, Ring.inverse (gsum V₀ Γ T ω) (vsum h G.U T ω)⟫_ℝ} ≤ ENNReal.ofReal δ := by
  have hh' : ∀ t, Measurable[(G.F t).prod inferInstance] (h t ∘ G.rzF t) := fun t =>
    (hh t).comp (G.measurable_rzF t)
  have hmgf' : ∀ t ω θ, ∫ u, exp ⟪θ, (h t ∘ G.rzF t) (ω, u)⟫_ℝ ∂((gam d).prod G.Q) ≤
      exp (⟪θ, Γ t ω θ⟫_ℝ / 2) := by
    intro t ω θ
    have hm : Measurable[(G.F t).prod inferInstance] fun x => exp ⟪θ, h t x⟫_ℝ :=
      continuous_exp.measurable.comp (measurable_const.inner (hh t))
    have e := G.integral_rzF hm ω
    simp only [Function.comp_def] at e ⊢
    rw [e]
    exact hmgf t ω θ
  exact Width.measure_exists_selfNorm_ge_leF (μ := G.P) (F := G.F) (U := G.V) (ν := fun _ => (gam d).prod G.Q)
    G.measurable_V G.indep_V G.map_V hh' (fun t p => hB t _) hΓ hΓpos hmgf' hV₀ hV₀u hδ

end BcoDim.Anchor.LGSettingF
