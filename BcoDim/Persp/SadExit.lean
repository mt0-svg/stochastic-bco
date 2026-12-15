/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Saddle.MS
public import BcoDim.Count.Bennett

/-!
# Lemma "Exit of a run" in Bernstein's form

`sadExit : BcoDim.Lib.SadExitSpec`. With `D(x) = ‖x - x⋆‖²_𝓜`, at an alive state of `C × [0, 2]` Lemma PROJ gives
`D(x') ≤ D(x) + X` with `X = -2η⟪g̃, x - x⋆⟫ + η² ‖g̃‖²_{𝓜⁻¹}`; since `√D ≤ 4Δ₀` on an alive state (`‖x - x₀‖_𝓜 ≤ 3Δ₀`,
`‖x₀ - x⋆‖_𝓜 ≤ Δ₀`), `X ≤ c = 8ηΓΔ₀ + η²Γ²`, `E X ≤ a = η²V + 8ηβΔ₀` (bias and Lemma "Strong monotonicity at x⋆") and
`E X² ≤ v = 128η²VΔ₀² + 2η⁴Γ²V`. Bennett's one-step bound (`BcoDim.Count.lintegral_exp_mul_le_of_le`) makes
`exp(tD)` a potential of rate `exp(ta + ψ_c(t) v)` at every state of the run (a frozen state does not move), so
`E exp(t D(x_N)) ≤ exp(t(Δ₀² + Na) + ψ_c(t) Nv)` for every `t ≥ 0`, and Chernoff's bound at Bernstein's level
(`BcoDim.Count.measure_le_exp_neg_of_lintegral_exp`) bounds the probability of `D(x_N) ≥ 4Δ₀²`, which contains the
exit: a state that is not alive has `‖x - x₀‖_𝓜 > 3Δ₀`, so `√D > 2Δ₀`.

The proof is here rather than in `BcoDim.Lib` because Bennett's and Chernoff's bounds live in `BcoDim.Count`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib

namespace BcoDim.Persp

section Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection]

theorem sadExit_normSq_neg (ρ σ : ℝ) (v : E × ℝ × ℝ) : sadNormSq U ρ σ (-v) = sadNormSq U ρ σ v := by
  simp only [sadNormSq, Prod.fst_neg, Prod.snd_neg, map_neg, norm_neg, neg_sq]

theorem sadExit_psi_nonneg (b t : ℝ) : 0 ≤ Count.bennettPsi b t := by
  unfold Count.bennettPsi
  apply div_nonneg
  · linarith [Real.add_one_le_exp (t * b)]
  · positivity

end Metric

section Step

variable {E Ξ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace Ξ] {U : Submodule ℝ E} {K : Set E} {proj : E × ℝ → E × ℝ}
  {est : E × ℝ × ℝ → Ξ → ℝ × E} {M : E → ℝ} {gM : E → E} {P dP : ℝ → ℝ} {B b ρ ω lam σ η Δ0 : ℝ} {a : E}
  {xs : E × ℝ × ℝ} {Q : ℕ → ProbabilityMeasure Ξ} {β V Γ βM LP : ℝ}

/-- On an alive state, `‖x - x⋆‖_𝓜 ≤ 4Δ₀`. -/
theorem sadExit_sqrt_le (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    {x : E × ℝ × ℝ} (hal : sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) :
    √(sadNormSq U ρ σ (x - xs)) ≤ 4 * Δ0 := by
  have hΔ := hH.Δ0_pos
  have ht := sadNorm_tri E U ρ σ (x - sadStart lam) (sadStart lam - xs) hH.ρ_pos.le hH.σ_pos.le
  have e : x - sadStart lam + (sadStart lam - xs) = x - xs := by abel
  rw [e] at ht
  have h1 : √(sadNormSq U ρ σ (x - sadStart lam)) ≤ 3 * Δ0 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * Δ0)]
    exact Real.sqrt_le_sqrt hal
  have h2 : √(sadNormSq U ρ σ (sadStart lam - xs)) ≤ Δ0 := by
    rw [← Real.sqrt_sq hΔ.le]
    exact Real.sqrt_le_sqrt hH.xs_start
  linarith

/-- A state that is not alive has `‖x - x⋆‖²_𝓜 > 4Δ₀²`. -/
theorem sadExit_dead_gt (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    {x : E × ℝ × ℝ} (hd : ¬ sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) :
    4 * Δ0 ^ 2 < sadNormSq U ρ σ (x - xs) := by
  have hΔ := hH.Δ0_pos
  have hρ := hH.ρ_pos
  have hσ := hH.σ_pos
  have ht := sadNorm_tri E U ρ σ (x - xs) (xs - sadStart lam) hρ.le hσ.le
  have e : x - xs + (xs - sadStart lam) = x - sadStart lam := by abel
  rw [e] at ht
  have h1 : 3 * Δ0 < √(sadNormSq U ρ σ (x - sadStart lam)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * Δ0)]
    exact Real.sqrt_lt_sqrt (by positivity) (lt_of_not_ge hd)
  have h2 : √(sadNormSq U ρ σ (xs - sadStart lam)) ≤ Δ0 := by
    have e2 : xs - sadStart lam = -(sadStart lam - xs) := by abel
    rw [e2, sadExit_normSq_neg, ← Real.sqrt_sq hΔ.le]
    exact Real.sqrt_le_sqrt hH.xs_start
  have h3 : 2 * Δ0 < √(sadNormSq U ρ σ (x - xs)) := by linarith
  have h4 := sadNormSq_nonneg U hρ.le hσ.le (x - xs)
  have h5 : (2 * Δ0) ^ 2 < √(sadNormSq U ρ σ (x - xs)) ^ 2 := by
    have : 0 ≤ 2 * Δ0 := by positivity
    exact pow_lt_pow_left₀ h3 this two_ne_zero
  rw [Real.sq_sqrt h4] at h5
  nlinarith

/-- The exponential one-step bound at an alive state of `C × [0, 2]`, through Bennett's bound. -/
theorem sadExit_step (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    (hΓ : 0 < Γ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) {x : E × ℝ × ℝ} (hxC : (x.1, x.2.1) ∈ perspCone K lam)
    (hxq : x.2.2 ∈ Set.Icc (0 : ℝ) 2) (hal : sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * sadNormSq U ρ σ (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x ξ - xs)))
        ∂(Q n : Measure Ξ) ≤
      ENNReal.ofReal (Real.exp (t * (η ^ 2 * V + 8 * η * β * Δ0) +
          Count.bennettPsi (8 * η * Γ * Δ0 + η ^ 2 * Γ ^ 2) t *
            (128 * η ^ 2 * V * Δ0 ^ 2 + 2 * η ^ 4 * Γ ^ 2 * V))) *
        ENNReal.ofReal (Real.exp (t * sadNormSq U ρ σ (x - xs))) := by
  have hρ := hH.ρ_pos
  have hσ := hH.σ_pos
  have hη := hH.η_pos
  have hω := hH.ω_pos
  have hΔ := hH.Δ0_pos
  have hβ := hH.β_nonneg
  set g : Ξ → E × ℝ × ℝ := fun ξ => sadG U P dP B b ρ ω a x (est x ξ) with hg_def
  set D := sadNormSq U ρ σ (x - xs) with hD_def
  have hD0 : 0 ≤ D := sadNormSq_nonneg U hρ.le hσ.le _
  have hsD : √D ≤ 4 * Δ0 := sadExit_sqrt_le hH hal
  have hD16 : D ≤ 16 * Δ0 ^ 2 := by
    have := Real.sq_sqrt hD0
    nlinarith [Real.sqrt_nonneg D]
  have hgm : Measurable g := sadG_est_measurable hH x
  set f1 : Ξ → ℝ := fun ξ => sadPair (g ξ) (x - xs) with hf1_def
  set f2 : Ξ → ℝ := fun ξ => sadDualSq U ρ σ (g ξ) with hf2_def
  have hf1m : Measurable f1 := (continuous_sadPair_left (x - xs)).measurable.comp hgm
  have hf2m : Measurable f2 := (continuous_sadDualSq U ρ σ).measurable.comp hgm
  have hbd : ∀ ξ, f2 ξ ≤ Γ ^ 2 := fun ξ => hH.bound x hxC hxq hal ξ
  have hf2n : ∀ ξ, 0 ≤ f2 ξ := fun ξ => sadDualSq_nonneg U hρ.le hσ.le _
  have hf1s : ∀ ξ, |f1 ξ| ≤ √(f2 ξ) * √D := fun ξ => sadPair_le E U ρ σ (g ξ) (x - xs) hρ hσ
  have hsf2 : ∀ ξ, √(f2 ξ) ≤ Γ := fun ξ => by
    rw [← Real.sqrt_sq hΓ.le]
    exact Real.sqrt_le_sqrt (hbd ξ)
  have hf1b : ∀ ξ, |f1 ξ| ≤ Γ * (4 * Δ0) := fun ξ =>
    (hf1s ξ).trans (mul_le_mul (hsf2 ξ) hsD (Real.sqrt_nonneg _) hΓ.le)
  have hf1sq : ∀ ξ, f1 ξ ^ 2 ≤ f2 ξ * D := fun ξ => by
    have h := hf1s ξ
    have h0 : 0 ≤ √(f2 ξ) * √D := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 : f1 ξ ^ 2 ≤ (√(f2 ξ) * √D) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [mul_pow, Real.sq_sqrt (hf2n ξ), Real.sq_sqrt hD0] at h1
    exact h1
  -- the increment bound `X`
  set X : Ξ → ℝ := fun ξ => -2 * η * f1 ξ + η ^ 2 * f2 ξ with hX_def
  have hXm : Measurable X := ((measurable_const.mul hf1m).add (measurable_const.mul hf2m))
  have hXabs : ∀ ξ, |X ξ| ≤ 8 * η * Γ * Δ0 + η ^ 2 * Γ ^ 2 := fun ξ => by
    have h1 := hf1b ξ
    have h2 := hbd ξ
    have h3 := hf2n ξ
    have ha := abs_le.1 h1
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg η]
  have hXsq : ∀ ξ, X ξ ^ 2 ≤ 8 * η ^ 2 * (f2 ξ * D) + 2 * η ^ 4 * (Γ ^ 2 * f2 ξ) := fun ξ => by
    have h1 := hf1sq ξ
    have h2 : f2 ξ ^ 2 ≤ Γ ^ 2 * f2 ξ := by
      have := hf2n ξ
      have := hbd ξ
      nlinarith
    have h3 : X ξ ^ 2 ≤ 2 * (2 * η * f1 ξ) ^ 2 + 2 * (η ^ 2 * f2 ξ) ^ 2 := by
      simp only [hX_def]
      nlinarith [sq_nonneg (2 * η * f1 ξ + η ^ 2 * f2 ξ)]
    have h4 : (2 * η * f1 ξ) ^ 2 = 4 * η ^ 2 * f1 ξ ^ 2 := by ring
    have h5 : (η ^ 2 * f2 ξ) ^ 2 = η ^ 4 * f2 ξ ^ 2 := by ring
    rw [h4, h5] at h3
    have h6 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * η ^ 2)
    have h7 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * η ^ 4)
    nlinarith
  have hf1b' : ∀ ξ, ‖f1 ξ‖ ≤ Γ * (4 * Δ0) := fun ξ => by rw [Real.norm_eq_abs]; exact hf1b ξ
  have hi1 : Integrable f1 (Q n : Measure Ξ) :=
    Integrable.of_bound hf1m.aestronglyMeasurable _ (Filter.Eventually.of_forall hf1b')
  have hi2 : Integrable f2 (Q n : Measure Ξ) :=
    Integrable.of_bound hf2m.aestronglyMeasurable (Γ ^ 2) (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf2n ξ)]
      exact hbd ξ)
  have hiX : Integrable X (Q n : Measure Ξ) :=
    Integrable.of_bound hXm.aestronglyMeasurable _ (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs]; exact hXabs ξ)
  have hiX2 : Integrable (fun ξ => X ξ ^ 2) (Q n : Measure Ξ) :=
    Integrable.of_bound (hXm.pow_const 2).aestronglyMeasurable ((8 * η * Γ * Δ0 + η ^ 2 * Γ ^ 2) ^ 2)
      (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        rw [← sq_abs (X ξ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hXabs ξ) 2)
  -- the mean and the second moment of `X`
  have hb1 : ω * D - β * √D ≤ ∫ ξ, f1 ξ ∂(Q n : Measure Ξ) := by
    have h1 := hH.bias n x hxC hxq hal (x - xs)
    have h2 := hH.xs_mono x hxC hxq
    have h3 := (abs_le.1 h1).1
    linarith
  have hb2 : ∫ ξ, f2 ξ ∂(Q n : Measure Ξ) ≤ V := hH.second n x hxC hxq hal
  have hmean : ∫ ξ, X ξ ∂(Q n : Measure Ξ) ≤ η ^ 2 * V + 8 * η * β * Δ0 := by
    have e : ∫ ξ, X ξ ∂(Q n : Measure Ξ) =
        -2 * η * ∫ ξ, f1 ξ ∂(Q n : Measure Ξ) + η ^ 2 * ∫ ξ, f2 ξ ∂(Q n : Measure Ξ) := by
      simp only [hX_def]
      rw [integral_add (hi1.const_mul (-2 * η)) (hi2.const_mul (η ^ 2)), integral_const_mul, integral_const_mul]
    rw [e]
    have k1 := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 2 * η)
    have k2 := mul_le_mul_of_nonneg_left hb2 (by positivity : (0 : ℝ) ≤ η ^ 2)
    have k3 : β * √D ≤ β * (4 * Δ0) := mul_le_mul_of_nonneg_left hsD hβ
    have k4 : 0 ≤ ω * D := mul_nonneg hω.le hD0
    nlinarith
  have hsecond : ∫ ξ, X ξ ^ 2 ∂(Q n : Measure Ξ) ≤ 128 * η ^ 2 * V * Δ0 ^ 2 + 2 * η ^ 4 * Γ ^ 2 * V := by
    have hiR : Integrable (fun ξ => 8 * η ^ 2 * (f2 ξ * D) + 2 * η ^ 4 * (Γ ^ 2 * f2 ξ)) (Q n : Measure Ξ) :=
      ((hi2.mul_const D).const_mul _).add ((hi2.const_mul _).const_mul _)
    calc ∫ ξ, X ξ ^ 2 ∂(Q n : Measure Ξ)
        ≤ ∫ ξ, (8 * η ^ 2 * (f2 ξ * D) + 2 * η ^ 4 * (Γ ^ 2 * f2 ξ)) ∂(Q n : Measure Ξ) :=
          integral_mono hiX2 hiR hXsq
      _ = 8 * η ^ 2 * ((∫ ξ, f2 ξ ∂(Q n : Measure Ξ)) * D) +
            2 * η ^ 4 * (Γ ^ 2 * ∫ ξ, f2 ξ ∂(Q n : Measure Ξ)) := by
          rw [integral_add ((hi2.mul_const D).const_mul _) ((hi2.const_mul _).const_mul _), integral_const_mul,
            integral_const_mul, integral_mul_const, integral_const_mul]
      _ ≤ 8 * η ^ 2 * (V * (16 * Δ0 ^ 2)) + 2 * η ^ 4 * (Γ ^ 2 * V) := by
          have hI0 : 0 ≤ ∫ ξ, f2 ξ ∂(Q n : Measure Ξ) := integral_nonneg hf2n
          have hV0 : 0 ≤ V := hI0.trans hb2
          gcongr
      _ = 128 * η ^ 2 * V * Δ0 ^ 2 + 2 * η ^ 4 * Γ ^ 2 * V := by ring
  have hXle : ∀ᵐ ξ ∂(Q n : Measure Ξ), X ξ ≤ 8 * η * Γ * Δ0 + η ^ 2 * Γ ^ 2 :=
    Filter.Eventually.of_forall fun ξ => (le_abs_self _).trans (hXabs ξ)
  have hcpos : 0 < 8 * η * Γ * Δ0 + η ^ 2 * Γ ^ 2 := by positivity
  have hben := Count.lintegral_exp_mul_le_of_le Ξ (Q n : Measure Ξ) X _ _ _ t hcpos ht hiX hiX2 hXle hmean
    hsecond
  -- the pointwise bound `exp(t D') ≤ exp(t D) exp(t X)`
  have hpt : ∀ ξ, ENNReal.ofReal
      (Real.exp (t * sadNormSq U ρ σ (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x ξ - xs))) ≤
      ENNReal.ofReal (Real.exp (t * D)) * ENNReal.ofReal (Real.exp (t * X ξ)) := by
    intro ξ
    have hnext : sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x ξ = sadStep U proj ρ σ η x (g ξ) := by
      unfold sadNext
      simp only [hal, ↓reduceIte]
      rfl
    rw [hnext, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    have hmem := sadStep_alive_mem hH hxC hxq hal ξ
    have hs := (sadStep_spec E U K proj ρ σ η lam x (g ξ) xs hρ hσ hη.le hH.proj_mem hH.proj_fejer
      hmem.2.2).2.1 hH.xs_mem hH.xs_q
    have hle : sadNormSq U ρ σ (sadStep U proj ρ σ η x (g ξ) - xs) ≤ D + X ξ := by
      simp only [hX_def, hD_def]
      linarith
    nlinarith
  calc ∫⁻ ξ, ENNReal.ofReal
        (Real.exp (t * sadNormSq U ρ σ (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x ξ - xs))) ∂(Q n : Measure Ξ)
      ≤ ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * D)) * ENNReal.ofReal (Real.exp (t * X ξ)) ∂(Q n : Measure Ξ) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (t * D)) * ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * X ξ)) ∂(Q n : Measure Ξ) :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hXm.const_mul t)))
    _ ≤ ENNReal.ofReal (Real.exp (t * D)) * ENNReal.ofReal (Real.exp (t * (η ^ 2 * V + 8 * η * β * Δ0) +
          Count.bennettPsi (8 * η * Γ * Δ0 + η ^ 2 * Γ ^ 2) t *
            (128 * η ^ 2 * V * Δ0 ^ 2 + 2 * η ^ 4 * Γ ^ 2 * V))) := by gcongr
    _ = _ := mul_comm _ _

end Step

/-- **Lemma "Exit of a run"** in Bernstein's form. -/
theorem sadExit : SadExitSpec := by
  intro E Ξ _ _ _ _ _ _ U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP N lp h0 hH hηΓ hΓ hV hlp hcond
  have hρ := hH.ρ_pos
  have hσ := hH.σ_pos
  have hη := hH.η_pos
  have hΔ := hH.Δ0_pos
  have hβ := hH.β_nonneg
  set G := sadNext U proj est P dP B b ρ ω lam σ η Δ0 a with hG_def
  have hGm : Measurable fun p : (E × ℝ × ℝ) × Ξ => G p.1 p.2 :=
    measurable_sadNext U hH.proj_meas hH.est_meas hH.P_meas hH.dP_meas B b ρ ω lam σ η Δ0 a
  -- the start is alive
  have hal0 : sadNormSq U ρ σ ((sadStart lam : E × ℝ × ℝ) - sadStart lam) ≤ (3 * Δ0) ^ 2 := by
    simp only [sub_self]
    simp [sadNormSq]
    positivity
  rcases Nat.eq_zero_or_pos N with hN | hN
  · -- no step: the run is alive
    subst hN
    have : {ξ : ℕ → Ξ | sadLive U ρ lam σ Δ0 (iChain G (sadStart lam) ξ 0) = 0} = ∅ := by
      ext ξ
      simp only [iChain, Set.mem_ofPred_eq, sadLive_of_alive U hal0, one_ne_zero, Set.mem_empty_iff_false]
    rw [this, measure_empty]
    exact bot_le
  set A : ℝ := η ^ 2 * V + 8 * η * β * Δ0 with hA_def
  set c : ℝ := 8 * η * Γ * Δ0 + η ^ 2 * Γ ^ 2 with hc_def
  set v : ℝ := 128 * η ^ 2 * V * Δ0 ^ 2 + 2 * η ^ 4 * Γ ^ 2 * V with hv_def
  have hA0 : 0 ≤ A := by positivity
  have hc0 : 0 < c := by positivity
  have hv0 : 0 < v := by positivity
  set S : (ℕ → Ξ) → ℝ := fun ξ => sadNormSq U ρ σ (iChain G (sadStart lam) ξ N - xs) with hS_def
  have hSm : Measurable S := by
    have hm := iChain_measurable (E × ℝ × ℝ) Ξ G hGm N
    have h1 : Measurable fun ξ : ℕ → Ξ => iChain G (sadStart lam) ξ N :=
      hm.comp (measurable_const.prodMk measurable_id)
    exact (continuous_sadNormSq U ρ σ).measurable.comp (h1.sub_const xs)
  -- the exponential moment of `S` at every `t ≥ 0`
  have hmgf : ∀ t, 0 ≤ t → ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * S ξ)) ∂iLaw Q ≤
      ENNReal.ofReal (Real.exp (t * (Δ0 ^ 2 + N * A) + Count.bennettPsi c t * (N * v))) := by
    intro t ht
    set α : ℝ := Real.exp (t * A + Count.bennettPsi c t * v) with hα_def
    have hα1 : 1 ≤ α := by
      rw [hα_def]
      apply Real.one_le_exp
      have := sadExit_psi_nonneg c t
      positivity
    set Φ : E × ℝ × ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (t * sadNormSq U ρ σ (y - xs))) with hΦ_def
    have hΦ : Measurable Φ := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((continuous_sadNormSq U ρ σ).measurable.comp (measurable_id.sub_const xs)).const_mul t))
    have hstep : ∀ m ξ, ∫⁻ a', Φ (G (iChain G (sadStart lam) ξ m) a') ∂(Q m : Measure Ξ) ≤
        ENNReal.ofReal α * Φ (iChain G (sadStart lam) ξ m) + 0 := by
      intro m ξ
      rw [add_zero]
      obtain ⟨hyC, hyq⟩ := sadPath E Ξ U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP h0 hH ξ m
      set y := iChain G (sadStart lam) ξ m with hy_def
      by_cases hal : sadNormSq U ρ σ (y - sadStart lam) ≤ (3 * Δ0) ^ 2
      · exact sadExit_step hH hΓ m ht hyC hyq hal
      · have hGy : ∀ a', G y a' = y := fun a' => by
          simp only [hG_def]
          unfold sadNext
          simp only [hal, ↓reduceIte]
        simp only [hGy, lintegral_const, measure_univ, mul_one]
        calc Φ y = 1 * Φ y := (one_mul _).symm
          _ ≤ ENNReal.ofReal α * Φ y := by
            gcongr
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal hα1
    have hpot := lintegral_iChain_pot_path G Q Φ (ENNReal.ofReal α) 0 hGm hΦ (sadStart lam) hstep N
    simp only [zero_mul, add_zero] at hpot
    refine le_trans hpot ?_
    have hD0 : sadNormSq U ρ σ ((sadStart lam : E × ℝ × ℝ) - xs) ≤ Δ0 ^ 2 := hH.xs_start
    rw [hΦ_def]
    simp only
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (pow_nonneg (Real.exp_pos _).le _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left hD0 ht
    nlinarith
  -- Chernoff's bound at Bernstein's level
  have hch := Count.measure_le_exp_neg_of_lintegral_exp (ℕ → Ξ) (iLaw Q) S c (Δ0 ^ 2 + N * A) (N * v) lp hc0
    (by positivity) hlp hSm hmgf
  refine le_trans (measure_mono fun ξ hξ => ?_) hch
  simp only [Set.mem_ofPred_eq] at hξ ⊢
  have hd : ¬ sadNormSq U ρ σ (iChain G (sadStart lam) ξ N - sadStart lam) ≤ (3 * Δ0) ^ 2 := by
    intro h
    rw [sadLive_of_alive U h] at hξ
    exact one_ne_zero hξ
  have hgt := sadExit_dead_gt hH hd
  simp only [hS_def]
  have e : Δ0 ^ 2 + N * A + (√(2 * (N * v) * lp) + c * lp / 3) =
      Δ0 ^ 2 + N * (η ^ 2 * V + 8 * η * β * Δ0) +
        √(2 * (N * (128 * η ^ 2 * V * Δ0 ^ 2 + 2 * η ^ 4 * Γ ^ 2 * V)) * lp) +
        (8 * η * Γ * Δ0 + η ^ 2 * Γ ^ 2) * lp / 3 := by
    simp only [hA_def, hv_def, hc_def]
    ring
  rw [e]
  linarith

end BcoDim.Persp
