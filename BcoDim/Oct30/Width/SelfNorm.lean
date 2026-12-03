/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Anchor.Conc.Freeze
public import LMLExplore.Analysis.SpecialFunctions.Gaussian.QuadraticForm
public import LMLExplore.Probability.Martingale.Mixture
public import LMLExplore.Probability.Martingale.Ville
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import TauCeti.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-!
# The self-normalised bound for frozen vector increments

Step (i) of Lemma B.4 of the paper on an abstract filtration. The increments are frozen at
their round: `ξ_t = h_t(·, U_t)` with `h_t` measurable for `F_t ⊗ B` and `U_t` independent of `F_t` with law `ν_t`;
they are bounded, and their moment generating function is bounded through an `F_t`-measurable positive operator
`Γ_t`: `∫ exp⟨θ, h_t(ω, u)⟩ dν_t(u) ≤ exp(⟨θ, Γ_t(ω) θ⟩/2)` for every `ω` and `θ`. With `S_T = Σ_{t<T} ξ_t` and
`N_T = V₀ + Σ_{t<T} Γ_t` for a positive definite `V₀`, for every `δ > 0`,

  `P(∃ T, 2 log(1/δ) + log(det N_T / det V₀) ≤ ⟨S_T, N_T⁻¹ S_T⟩) ≤ δ`  (`measure_exists_selfNorm_ge_le`).

This is the method of mixtures of Abbasi-Yadkori, Pál and Szepesvári ("Improved algorithms for linear stochastic
bandits", NeurIPS 2011, Theorem 1), after de la Peña, Lai and Shao. There the increment is a sub-Gaussian scalar times
a predictable vector; here the vector increment is bounded through its own moment generating function, which is all
the argument uses. The mixture of supermartingales, Ville's inequality and the Gaussian integral are LMLExplore's
(`LMLExplore.supermartingale_integral_of_integrable`), and the last step follows the proof of
`LMLExplore.measure_exists_inner_ringInverse_designOp_ge_le`; the supermartingale of one direction is proved here for
the frozen vector increment (`supermartingale_exp_vsum`), through `Conc.condExp_freeze`.
-/

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped InnerProductSpace
open BcoDim.Oct30.Anchor

namespace BcoDim.Oct30.Width

variable {Ω β E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] {ν : ℕ → Measure β}
  {F : Filtration ℕ m0} {U : ℕ → Ω → β}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The sum `S_T = Σ_{t<T} h_t(ω, U_t ω)` of the frozen increments. -/
noncomputable def vsum (h : ℕ → Ω × β → E) (U : ℕ → Ω → β) (T : ℕ) (ω : Ω) : E :=
  ∑ t ∈ range T, h t (ω, U t ω)

/-- The operator `N_T = V₀ + Σ_{t<T} Γ_t(ω)`. -/
noncomputable def gsum (V₀ : E →L[ℝ] E) (Γ : ℕ → Ω → E →L[ℝ] E) (T : ℕ) (ω : Ω) : E →L[ℝ] E :=
  V₀ + ∑ t ∈ range T, Γ t ω

/-- The exponential process of one direction, `exp(⟨θ, S_T⟩ - ⟨θ, N_T θ⟩/2)`. -/
noncomputable def expProc (h : ℕ → Ω × β → E) (U : ℕ → Ω → β) (V₀ : E →L[ℝ] E) (Γ : ℕ → Ω → E →L[ℝ] E) (θ : E)
    (T : ℕ) (ω : Ω) : ℝ :=
  exp (⟪θ, vsum h U T ω⟫_ℝ - ⟪θ, gsum V₀ Γ T ω θ⟫_ℝ / 2)

omit [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
theorem vsum_succ (h : ℕ → Ω × β → E) (U : ℕ → Ω → β) (T : ℕ) (ω : Ω) :
    vsum h U (T + 1) ω = vsum h U T ω + h T (ω, U T ω) := by
  simp only [vsum, sum_range_succ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gsum_succ (V₀ : E →L[ℝ] E) (Γ : ℕ → Ω → E →L[ℝ] E) (T : ℕ) (ω : Ω) :
    gsum V₀ Γ (T + 1) ω = gsum V₀ Γ T ω + Γ T ω := by
  simp only [gsum, sum_range_succ, add_assoc]

omit [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
theorem expProc_succ (h : ℕ → Ω × β → E) (U : ℕ → Ω → β) (V₀ : E →L[ℝ] E) (Γ : ℕ → Ω → E →L[ℝ] E) (θ : E)
    (T : ℕ) (ω : Ω) :
    expProc h U V₀ Γ θ (T + 1) ω =
      expProc h U V₀ Γ θ T ω * exp (⟪θ, h T (ω, U T ω)⟫_ℝ - ⟪θ, Γ T ω θ⟫_ℝ / 2) := by
  simp only [expProc, vsum_succ, gsum_succ, add_apply, inner_add_right, ← exp_add]
  congr 1
  ring

omit [IsProbabilityMeasure μ] [StandardBorelSpace β] [Nonempty β] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A frozen increment read at its round is measurable for the next σ-algebra. -/
theorem measurable_frozen_vec {t : ℕ} (hU : Measurable[F (t + 1)] (U t)) {g : Ω × β → E}
    (hg : Measurable[(F t).prod inferInstance] g) : Measurable[F (t + 1)] (fun ω ↦ g (ω, U t ω)) := by
  have hid : @Measurable Ω Ω (F (t + 1)) (F t) id := measurable_id'' (F.mono (Nat.le_succ t))
  have hpair : @Measurable Ω (Ω × β) (F (t + 1)) ((F t).prod inferInstance) (fun ω ↦ (ω, U t ω)) :=
    hid.prodMk hU
  exact hg.comp hpair

omit [IsProbabilityMeasure μ] [StandardBorelSpace β] [Nonempty β] in
theorem measurable_vsum (hU : ∀ t, Measurable[F (t + 1)] (U t)) {h : ℕ → Ω × β → E}
    (hh : ∀ t, Measurable[(F t).prod inferInstance] (h t)) (T : ℕ) : Measurable[F T] (vsum h U T) := by
  let _ : MeasurableSpace Ω := F T
  refine Finset.measurable_sum _ fun t ht => ?_
  exact (measurable_frozen_vec (hU t) (hh t)).mono (F.mono (mem_range.1 ht)) le_rfl

omit [IsProbabilityMeasure μ] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace E] [BorelSpace E] in
theorem measurable_gsum {Γ : ℕ → Ω → E →L[ℝ] E} (hΓ : ∀ t, Measurable[F t] (Γ t)) (V₀ : E →L[ℝ] E) (T : ℕ) :
    Measurable[F T] (gsum V₀ Γ T) := by
  let _ : MeasurableSpace Ω := F T
  refine measurable_const.add (Finset.measurable_sum _ fun t ht => ?_)
  exact (hΓ t).mono (F.mono (mem_range.1 ht).le) le_rfl

omit [IsProbabilityMeasure μ] [StandardBorelSpace β] [Nonempty β] in
/-- `(θ, ω) ↦ exp(⟨θ, S_T⟩ - ⟨θ, N_T θ⟩/2)` is measurable for `B ⊗ F_T`. -/
theorem measurable_expProc_prod (hU : ∀ t, Measurable[F (t + 1)] (U t)) {h : ℕ → Ω × β → E}
    (hh : ∀ t, Measurable[(F t).prod inferInstance] (h t)) {Γ : ℕ → Ω → E →L[ℝ] E}
    (hΓ : ∀ t, Measurable[F t] (Γ t)) (V₀ : E →L[ℝ] E) (T : ℕ) :
    Measurable[(inferInstance : MeasurableSpace E).prod (F T)]
      (fun p : E × Ω ↦ expProc h U V₀ Γ p.1 T p.2) := by
  let _ : MeasurableSpace Ω := F T
  have hS : Measurable (vsum h U T) := measurable_vsum hU hh T
  have hN : Measurable (gsum V₀ Γ T) := measurable_gsum hΓ V₀ T
  have hap : Continuous (fun q : (E →L[ℝ] E) × E ↦ q.1 q.2) := isBoundedBilinearMap_apply.continuous
  have h1 : Measurable (fun p : E × Ω ↦ ⟪p.1, vsum h U T p.2⟫_ℝ) :=
    measurable_fst.inner (hS.comp measurable_snd)
  have h2 : Measurable (fun p : E × Ω ↦ gsum V₀ Γ T p.2 p.1) :=
    hap.measurable.comp ((hN.comp measurable_snd).prodMk measurable_fst)
  have h3 : Measurable (fun p : E × Ω ↦ ⟪p.1, gsum V₀ Γ T p.2 p.1⟫_ℝ) := measurable_fst.inner h2
  exact ((h1.sub (h3.div_const 2))).exp

omit [IsProbabilityMeasure μ] [StandardBorelSpace β] [Nonempty β] in
theorem measurable_expProc (hU : ∀ t, Measurable[F (t + 1)] (U t)) {h : ℕ → Ω × β → E}
    (hh : ∀ t, Measurable[(F t).prod inferInstance] (h t)) {Γ : ℕ → Ω → E →L[ℝ] E}
    (hΓ : ∀ t, Measurable[F t] (Γ t)) (V₀ : E →L[ℝ] E) (θ : E) (T : ℕ) :
    Measurable[F T] (expProc h U V₀ Γ θ T) := by
  let _ : MeasurableSpace Ω := F T
  have hS : Measurable (vsum h U T) := measurable_vsum hU hh T
  have hN : Measurable (gsum V₀ Γ T) := measurable_gsum hΓ V₀ T
  have hap : Continuous (fun A : E →L[ℝ] E ↦ ⟪θ, A θ⟫_ℝ) := by fun_prop
  unfold expProc
  exact ((measurable_const.inner hS).sub ((hap.measurable.comp hN).div_const 2)).exp

omit [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [IsProbabilityMeasure μ] in
/-- The exponential process is bounded: `0 < exp(⟨θ, S_T⟩ - ⟨θ, N_T θ⟩/2) ≤ exp(‖θ‖ T B + |⟨θ, V₀ θ⟩|/2)` for
positive `Γ_t` and `‖h_t‖ ≤ B`. -/
theorem expProc_le {h : ℕ → Ω × β → E} {B : ℝ} (hB : ∀ t p, ‖h t p‖ ≤ B) {Γ : ℕ → Ω → E →L[ℝ] E}
    (hΓpos : ∀ t ω, (Γ t ω).IsPositive) (V₀ : E →L[ℝ] E) (θ : E) (T : ℕ) (ω : Ω) :
    expProc h U V₀ Γ θ T ω ≤ exp (‖θ‖ * (T * B) + |⟪θ, V₀ θ⟫_ℝ| / 2) := by
  refine exp_le_exp.2 ?_
  have h1 : ⟪θ, vsum h U T ω⟫_ℝ ≤ ‖θ‖ * (T * B) := by
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_sum_le _ _).trans ?_
    calc ∑ t ∈ range T, ‖h t (ω, U t ω)‖ ≤ ∑ _t ∈ range T, B := sum_le_sum fun t _ => hB t _
      _ = T * B := by rw [sum_const, card_range, nsmul_eq_mul]
  have h2 : ⟪θ, V₀ θ⟫_ℝ ≤ ⟪θ, gsum V₀ Γ T ω θ⟫_ℝ := by
    have hsum : 0 ≤ ⟪θ, (∑ t ∈ range T, Γ t ω) θ⟫_ℝ := by
      have hp := ContinuousLinearMap.isPositive_sum (range T) (T := fun t => Γ t ω) fun t _ => hΓpos t ω
      exact hp.inner_nonneg_right θ
    simp only [gsum, add_apply, inner_add_right]
    linarith
  have h3 : -⟪θ, V₀ θ⟫_ℝ ≤ |⟪θ, V₀ θ⟫_ℝ| := neg_le_abs _
  linarith

omit [StandardBorelSpace β] [Nonempty β] in
theorem integrable_expProc (hU : ∀ t, Measurable[F (t + 1)] (U t)) {h : ℕ → Ω × β → E}
    (hh : ∀ t, Measurable[(F t).prod inferInstance] (h t)) {B : ℝ} (hB : ∀ t p, ‖h t p‖ ≤ B)
    {Γ : ℕ → Ω → E →L[ℝ] E} (hΓ : ∀ t, Measurable[F t] (Γ t)) (hΓpos : ∀ t ω, (Γ t ω).IsPositive)
    (V₀ : E →L[ℝ] E) (θ : E) (T : ℕ) : Integrable (expProc h U V₀ Γ θ T) μ := by
  refine Integrable.of_bound (((measurable_expProc hU hh hΓ V₀ θ T).mono (F.le T) le_rfl).aestronglyMeasurable)
    (exp (‖θ‖ * (T * B) + |⟪θ, V₀ θ⟫_ℝ| / 2)) (ae_of_all _ fun ω => ?_)
  have hpos : 0 < expProc h U V₀ Γ θ T ω := exp_pos _
  rw [Real.norm_eq_abs, abs_of_pos hpos]
  exact expProc_le hB hΓpos V₀ θ T ω

/-- **The supermartingale of one direction.** For frozen bounded increments with the operator bound on their moment
generating function, `T ↦ exp(⟨θ, S_T⟩ - ⟨θ, N_T θ⟩/2)` is a supermartingale, for every `θ` and every `V₀`. -/
theorem supermartingale_expProc (hU : ∀ t, Measurable[F (t + 1)] (U t))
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
  have hfr := Conc.condExp_freeze (F.le T) ((hU T).mono (F.le (T + 1)) le_rfl) (hind T) hgm.stronglyMeasurable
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


omit [StandardBorelSpace β] [Nonempty β] [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
theorem isPositive_gsum {Γ : ℕ → Ω → E →L[ℝ] E} (hΓpos : ∀ t ω, (Γ t ω).IsPositive) {V₀ : E →L[ℝ] E}
    (hV₀ : V₀.IsPositive) (T : ℕ) (ω : Ω) : (gsum V₀ Γ T ω).IsPositive :=
  hV₀.add (ContinuousLinearMap.isPositive_sum _ fun t _ => hΓpos t ω)

omit [StandardBorelSpace β] [Nonempty β] [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
theorem le_gsum {Γ : ℕ → Ω → E →L[ℝ] E} (hΓpos : ∀ t ω, (Γ t ω).IsPositive) (V₀ : E →L[ℝ] E) (T : ℕ)
    (ω : Ω) : V₀ ≤ gsum V₀ Γ T ω := by
  rw [ContinuousLinearMap.le_def]
  simp only [gsum, add_sub_cancel_left]
  exact ContinuousLinearMap.isPositive_sum _ fun t _ => hΓpos t ω

omit [StandardBorelSpace β] [Nonempty β] [IsProbabilityMeasure μ] [MeasurableSpace E]
  [BorelSpace E] in
theorem isUnit_gsum {Γ : ℕ → Ω → E →L[ℝ] E} (hΓpos : ∀ t ω, (Γ t ω).IsPositive) {V₀ : E →L[ℝ] E}
    (hV₀ : V₀.IsPositive) (hV₀u : IsUnit V₀) (T : ℕ) (ω : Ω) : IsUnit (gsum V₀ Γ T ω) :=
  hV₀.isUnit_of_le hV₀u (le_gsum hΓpos V₀ T ω)

omit [MeasurableSpace E] [BorelSpace E] in
theorem det_pos_of_isPositive_isUnit {A : E →L[ℝ] E} (hA : A.IsPositive) (hAu : IsUnit A) :
    0 < LinearMap.det (A : E →ₗ[ℝ] E) :=
  hA.toLinearMap.det_pos ((LinearMap.isUnit_iff_ker_eq_bot _).1
    (hAu.map ContinuousLinearMap.toLinearMapRingHom))

omit [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [IsProbabilityMeasure μ] in
/-- The mixture in closed form:
`∫ exp(⟨θ, S_T⟩ - ⟨θ, N_T θ⟩/2) dθ = ((2π)^d / det N_T)^{1/2} exp(⟨S_T, N_T⁻¹ S_T⟩/2)`. -/
theorem integral_expProc {Γ : ℕ → Ω → E →L[ℝ] E} (hΓpos : ∀ t ω, (Γ t ω).IsPositive) {V₀ : E →L[ℝ] E}
    (hV₀ : V₀.IsPositive) (hV₀u : IsUnit V₀) (h : ℕ → Ω × β → E) (T : ℕ) (ω : Ω) :
    ∫ θ : E, expProc h U V₀ Γ θ T ω =
      √((2 * π) ^ finrank ℝ E / LinearMap.det (gsum V₀ Γ T ω : E →ₗ[ℝ] E)) *
        exp (⟪vsum h U T ω, Ring.inverse (gsum V₀ Γ T ω) (vsum h U T ω)⟫_ℝ / 2) := by
  have := LMLExplore.integral_exp_inner_sub_inner_apply (isPositive_gsum hΓpos hV₀ T ω)
    (isUnit_gsum hΓpos hV₀ hV₀u T ω) one_pos (vsum h U T ω)
  simp only [one_mul, div_one, mul_one] at this
  exact this

/-- **The mixture of the directions** is a supermartingale (method of mixtures over the Lebesgue measure of `E`). -/
theorem supermartingale_integral_expProc (hU : ∀ t, Measurable[F (t + 1)] (U t))
    (hind : ∀ t, Indep (F t) (MeasurableSpace.comap (U t) inferInstance) μ) (hlaw : ∀ t, μ.map (U t) = ν t)
    {h : ℕ → Ω × β → E} (hh : ∀ t, Measurable[(F t).prod inferInstance] (h t)) {B : ℝ}
    (hB : ∀ t p, ‖h t p‖ ≤ B) {Γ : ℕ → Ω → E →L[ℝ] E} (hΓ : ∀ t, Measurable[F t] (Γ t))
    (hΓpos : ∀ t ω, (Γ t ω).IsPositive)
    (hmgf : ∀ t ω θ, ∫ u, exp ⟪θ, h t (ω, u)⟫_ℝ ∂(ν t) ≤ exp (⟪θ, Γ t ω θ⟫_ℝ / 2)) {V₀ : E →L[ℝ] E}
    (hV₀ : V₀.IsPositive) (hV₀u : IsUnit V₀) :
    Supermartingale (fun T ω ↦ ∫ θ : E, expProc h U V₀ Γ θ T ω) F μ := by
  refine LMLExplore.supermartingale_integral_of_integrable
    (fun θ ↦ supermartingale_expProc hU hind hlaw hh hB hΓ hΓpos hmgf V₀ θ)
    (fun _ _ _ ↦ (exp_pos _).le) (fun T ↦ measurable_expProc_prod hU hh hΓ V₀ T) ?_
  refine (LMLExplore.integrable_exp_inner_sub_inner_apply hV₀ hV₀u one_pos 0).congr (ae_of_all _ fun θ ↦ ?_)
  simp [expProc, vsum, gsum]

/-- **The self-normalised bound.** Under the hypotheses of `supermartingale_expProc`, for a positive definite `V₀` and
`δ > 0`: `P(∃ T, 2 log(1/δ) + log(det N_T / det V₀) ≤ ⟨S_T, N_T⁻¹ S_T⟩) ≤ δ`. -/
theorem measure_exists_selfNorm_ge_le (hU : ∀ t, Measurable[F (t + 1)] (U t))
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
  have hville := (supermartingale_integral_expProc hU hind hlaw hh hB hΓ hΓpos hmgf hV₀ hV₀u).measure_exists_le_le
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

end BcoDim.Oct30.Width
