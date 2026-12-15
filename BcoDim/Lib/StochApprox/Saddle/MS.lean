/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Saddle.RunMeas
public import BcoDim.Lib.StochApprox.Saddle.Run
public import BcoDim.Lib.StochApprox.Saddle.Step
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Lemma "Mean square of a run": the mean square distance to the saddle point on the alive event

`sadMS : SadMSSpec`. With `D(x) = ‖x - x⋆‖²_𝓜`, the potential `Φ(x) = 1{x alive} D(x)` drops by the factor
`1 - ηω` up to `ηβ²/ω + η²V` in one step, at every state of the run: a frozen state has `Φ = 0` and stays frozen;
from an alive state of `C × [0, 2]` (every state of the run is one, `sadPath`), Lemma PROJ gives
`D(x') ≤ D(x) - 2η⟪g̃, x - x⋆⟫ + η² ‖g̃‖²_{𝓜⁻¹}`, and in mean over the step's input the bias, Lemma "Strong monotonicity at x⋆" and the
second moment give `E D(x') ≤ D - 2ηωD + 2ηβ√D + η²V ≤ (1 - ηω) D + ηβ²/ω + η²V`. The potential bound along the
chain (`lintegral_iChain_pot_path`) then gives `E Φ(x_n) ≤ (1 - ηω)ⁿ Δ₀² + (ηβ²/ω + η²V)/(ηω)`, and
`(1 - ηω)ⁿ ≤ e^{-ωηn}`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Lib

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection]

theorem sadLive_nonneg (ρ lam σ Δ0 : ℝ) (x : E × ℝ × ℝ) : 0 ≤ sadLive U ρ lam σ Δ0 x := by
  unfold sadLive
  split_ifs <;> norm_num

theorem sadLive_le_one (ρ lam σ Δ0 : ℝ) (x : E × ℝ × ℝ) : sadLive U ρ lam σ Δ0 x ≤ 1 := by
  unfold sadLive
  split_ifs <;> norm_num

theorem sadLive_of_alive {ρ lam σ Δ0 : ℝ} {x : E × ℝ × ℝ}
    (h : sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) : sadLive U ρ lam σ Δ0 x = 1 := by
  unfold sadLive
  simp only [h, ↓reduceIte]

theorem sadLive_of_dead {ρ lam σ Δ0 : ℝ} {x : E × ℝ × ℝ}
    (h : ¬ sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) : sadLive U ρ lam σ Δ0 x = 0 := by
  unfold sadLive
  simp only [h, ↓reduceIte]

theorem continuous_sadPair_left (y : E × ℝ × ℝ) : Continuous fun g : E × ℝ × ℝ => sadPair g y := by
  unfold sadPair
  fun_prop

end Basic

section Step

variable {E Ξ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace Ξ] {U : Submodule ℝ E} {K : Set E} {proj : E × ℝ → E × ℝ}
  {est : E × ℝ × ℝ → Ξ → ℝ × E} {M : E → ℝ} {gM : E → E} {P dP : ℝ → ℝ} {B b ρ ω lam σ η Δ0 : ℝ} {a : E}
  {xs : E × ℝ × ℝ} {Q : ℕ → ProbabilityMeasure Ξ} {β V Γ βM LP : ℝ}

/-- One step from an alive state of `C × [0, 2]` stays in `C × [0, 2]` (Lemma CAP for `q`). -/
theorem sadStep_alive_mem (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    {x : E × ℝ × ℝ} (hxC : (x.1, x.2.1) ∈ perspCone K lam) (hxq : x.2.2 ∈ Set.Icc (0 : ℝ) 2)
    (hal : sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) (ξ : Ξ) :
    ((sadStep U proj ρ σ η x (sadG U P dP B b ρ ω a x (est x ξ))).1,
      (sadStep U proj ρ σ η x (sadG U P dP B b ρ ω a x (est x ξ))).2.1) ∈ perspCone K lam ∧
    (sadStep U proj ρ σ η x (sadG U P dP B b ρ ω a x (est x ξ))).2.2 ∈ Set.Icc (0 : ℝ) 2 := by
  refine ⟨hH.proj_mem _, ?_⟩
  have hz := sadAlive_z_le U hH.ρ_pos.le hH.σ_pos.le hH.Δ0_pos hal
  have hz0 : 0 < x.2.1 := lt_of_lt_of_le hH.lam_pos hxC.1
  have hc := cap_step dP x.2.2 (est x ξ).1 B η x.2.1 σ LP hxq (mul_nonneg hH.η_pos.le hz0.le)
    hH.σ_pos hH.LP_nonneg
    (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hH.η_pos.le) hH.LP_nonneg) hH.cap_step)
    (hH.read_cap x ξ) (hH.cap_P x.2.2 hxq)
  have e : (sadStep U proj ρ σ η x (sadG U P dP B b ρ ω a x (est x ξ))).2.2 =
      max 0 (x.2.2 + η * x.2.1 / σ * ((est x ξ).1 - B - dP x.2.2)) := by
    simp only [sadStep, sadPre, sadG]
    congr 1
    ring
  rw [e]
  exact hc

/-- The read at a fixed state is measurable in the step's input. -/
theorem sadG_est_measurable (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    (x : E × ℝ × ℝ) : Measurable fun ξ : Ξ => sadG U P dP B b ρ ω a x (est x ξ) := by
  have hx : Measurable fun ξ : Ξ => (x, ξ) := measurable_const.prodMk measurable_id
  have he0 := hH.est_meas.comp hx
  have he : Measurable fun ξ : Ξ => est x ξ := he0
  have hp : Measurable fun ξ : Ξ => (x, est x ξ) := measurable_const.prodMk he
  have hg0 := (measurable_sadG U hH.P_meas hH.dP_meas B b ρ ω a).comp hp
  exact hg0

/-- `2β√D ≤ ωD + β²/ω`. -/
theorem sadMS_amgm {ω β D : ℝ} (hω : 0 < ω) (hD : 0 ≤ D) : 2 * β * √D ≤ ω * D + β ^ 2 / ω := by
  have hsq : √D ^ 2 = D := Real.sq_sqrt hD
  have k : 2 * β * √D * ω ≤ (ω * D + β ^ 2 / ω) * ω := by
    rw [add_mul, div_mul_cancel₀ _ hω.ne']
    have h2 : ω ^ 2 * √D ^ 2 = ω ^ 2 * D := by rw [hsq]
    nlinarith [sq_nonneg (ω * √D - β)]
  exact le_of_mul_le_mul_right k hω

/-- The one-step bound of Lemma "Mean square of a run" at an alive state of `C × [0, 2]`. -/
theorem sadMS_step (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP) (n : ℕ)
    {x : E × ℝ × ℝ} (hxC : (x.1, x.2.1) ∈ perspCone K lam) (hxq : x.2.2 ∈ Set.Icc (0 : ℝ) 2)
    (hal : sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) :
    ∫⁻ ξ, ENNReal.ofReal (sadLive U ρ lam σ Δ0 (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x ξ) *
        sadNormSq U ρ σ (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x ξ - xs)) ∂(Q n : Measure Ξ) ≤
      ENNReal.ofReal ((1 - η * ω) * sadNormSq U ρ σ (x - xs) + (η * β ^ 2 / ω + η ^ 2 * V)) := by
  have hρ := hH.ρ_pos
  have hσ := hH.σ_pos
  have hη := hH.η_pos
  have hω := hH.ω_pos
  set g : Ξ → E × ℝ × ℝ := fun ξ => sadG U P dP B b ρ ω a x (est x ξ) with hg_def
  set D := sadNormSq U ρ σ (x - xs) with hD_def
  have hD0 : 0 ≤ D := sadNormSq_nonneg U hρ.le hσ.le _
  have hgm : Measurable g := sadG_est_measurable hH x
  set f1 : Ξ → ℝ := fun ξ => sadPair (g ξ) (x - xs) with hf1_def
  set f2 : Ξ → ℝ := fun ξ => sadDualSq U ρ σ (g ξ) with hf2_def
  have hf1m : Measurable f1 := (continuous_sadPair_left (x - xs)).measurable.comp hgm
  have hf2m : Measurable f2 := (continuous_sadDualSq U ρ σ).measurable.comp hgm
  have hbd : ∀ ξ, f2 ξ ≤ Γ ^ 2 := fun ξ => hH.bound x hxC hxq hal ξ
  have hf2n : ∀ ξ, 0 ≤ f2 ξ := fun ξ => sadDualSq_nonneg U hρ.le hσ.le _
  have hf1b : ∀ ξ, ‖f1 ξ‖ ≤ |Γ| * √D := fun ξ => by
    rw [Real.norm_eq_abs]
    calc |f1 ξ| ≤ √(f2 ξ) * √D := sadPair_le E U ρ σ (g ξ) (x - xs) hρ hσ
      _ ≤ |Γ| * √D := by
          gcongr
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (hbd ξ)
  have hi1 : Integrable f1 (Q n : Measure Ξ) :=
    Integrable.of_bound hf1m.aestronglyMeasurable (|Γ| * √D) (Filter.Eventually.of_forall hf1b)
  have hi2 : Integrable f2 (Q n : Measure Ξ) :=
    Integrable.of_bound hf2m.aestronglyMeasurable (Γ ^ 2) (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf2n ξ)]
      exact hbd ξ)
  set f : Ξ → ℝ := fun ξ => D - 2 * η * f1 ξ + η ^ 2 * f2 ξ with hf_def
  have hpt : ∀ ξ, sadLive U ρ lam σ Δ0 (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x ξ) *
      sadNormSq U ρ σ (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x ξ - xs) ≤ f ξ := by
    intro ξ
    have hnext : sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x ξ = sadStep U proj ρ σ η x (g ξ) := by
      unfold sadNext
      simp only [hal, ↓reduceIte]
      rfl
    rw [hnext]
    have hmem := sadStep_alive_mem hH hxC hxq hal ξ
    have hs := (sadStep_spec E U K proj ρ σ η lam x (g ξ) xs hρ hσ hη.le hH.proj_mem hH.proj_fejer
      hmem.2.2).2.1 hH.xs_mem hH.xs_q
    have hn0 := sadNormSq_nonneg U hρ.le hσ.le (sadStep U proj ρ σ η x (g ξ) - xs)
    calc sadLive U ρ lam σ Δ0 (sadStep U proj ρ σ η x (g ξ)) * sadNormSq U ρ σ (sadStep U proj ρ σ η x (g ξ) - xs)
        ≤ 1 * sadNormSq U ρ σ (sadStep U proj ρ σ η x (g ξ) - xs) :=
          mul_le_mul_of_nonneg_right (sadLive_le_one U ρ lam σ Δ0 _) hn0
      _ ≤ f ξ := by rw [one_mul]; exact hs
  have hfnn : ∀ ξ, 0 ≤ f ξ := fun ξ =>
    le_trans (mul_nonneg (sadLive_nonneg U ρ lam σ Δ0 _) (sadNormSq_nonneg U hρ.le hσ.le _)) (hpt ξ)
  have hfi : Integrable f (Q n : Measure Ξ) :=
    ((integrable_const D).sub (hi1.const_mul (2 * η))).add (hi2.const_mul (η ^ 2))
  have hI : ∫ ξ, f ξ ∂(Q n : Measure Ξ) =
      D - 2 * η * ∫ ξ, f1 ξ ∂(Q n : Measure Ξ) + η ^ 2 * ∫ ξ, f2 ξ ∂(Q n : Measure Ξ) := by
    simp only [hf_def]
    rw [integral_add (f := fun ξ => D - 2 * η * f1 ξ) (g := fun ξ => η ^ 2 * f2 ξ)
        ((integrable_const D).sub (hi1.const_mul (2 * η))) (hi2.const_mul (η ^ 2)),
      integral_sub (f := fun _ => D) (g := fun ξ => 2 * η * f1 ξ) (integrable_const D) (hi1.const_mul (2 * η)), integral_const, integral_const_mul,
      integral_const_mul]
    simp
  have hb1 : ω * D - β * √D ≤ ∫ ξ, f1 ξ ∂(Q n : Measure Ξ) := by
    have h1 := hH.bias n x hxC hxq hal (x - xs)
    have h2 := hH.xs_mono x hxC hxq
    have h3 := (abs_le.1 h1).1
    linarith
  have hb2 : ∫ ξ, f2 ξ ∂(Q n : Measure Ξ) ≤ V := hH.second n x hxC hxq hal
  calc ∫⁻ ξ, ENNReal.ofReal (sadLive U ρ lam σ Δ0 (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x ξ) *
        sadNormSq U ρ σ (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x ξ - xs)) ∂(Q n : Measure Ξ)
      ≤ ∫⁻ ξ, ENNReal.ofReal (f ξ) ∂(Q n : Measure Ξ) :=
        lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (hpt ξ)
    _ = ENNReal.ofReal (∫ ξ, f ξ ∂(Q n : Measure Ξ)) :=
        (ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hfnn)).symm
    _ ≤ ENNReal.ofReal ((1 - η * ω) * D + (η * β ^ 2 / ω + η ^ 2 * V)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hI]
        have k1 := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 2 * η)
        have k2 := mul_le_mul_of_nonneg_left hb2 (by positivity : (0 : ℝ) ≤ η ^ 2)
        have k3 := mul_le_mul_of_nonneg_left (sadMS_amgm (β := β) hω hD0) hη.le
        have e3 : η * (ω * D + β ^ 2 / ω) = η * ω * D + η * β ^ 2 / ω := by ring
        nlinarith

end Step

/-- **Lemma "Mean square of a run".** -/
theorem sadMS : SadMSSpec := by
  intro E Ξ _ _ _ _ _ _ U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP h0 hH n
  have hρ := hH.ρ_pos
  have hσ := hH.σ_pos
  have hη := hH.η_pos
  have hω := hH.ω_pos
  set G := sadNext U proj est P dP B b ρ ω lam σ η Δ0 a with hG_def
  have hGm : Measurable fun p : (E × ℝ × ℝ) × Ξ => G p.1 p.2 :=
    measurable_sadNext U hH.proj_meas hH.est_meas hH.P_meas hH.dP_meas B b ρ ω lam σ η Δ0 a
  set Φ : E × ℝ × ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (sadLive U ρ lam σ Δ0 y * sadNormSq U ρ σ (y - xs))
    with hΦ_def
  have hΦ : Measurable Φ := ENNReal.measurable_ofReal.comp ((measurable_sadLive U ρ lam σ Δ0).mul
    ((continuous_sadNormSq U ρ σ).measurable.comp (measurable_id.sub_const xs)))
  -- the start is an alive state of `C × [0, 2]`
  have hC0 : ((sadStart lam : E × ℝ × ℝ).1, (sadStart lam : E × ℝ × ℝ).2.1) ∈ perspCone K lam :=
    ⟨le_rfl, by simpa [sadStart] using h0⟩
  have hq0 : (sadStart lam : E × ℝ × ℝ).2.2 ∈ Set.Icc (0 : ℝ) 2 := ⟨le_rfl, zero_le_two⟩
  have hal0 : sadNormSq U ρ σ ((sadStart lam : E × ℝ × ℝ) - sadStart lam) ≤ (3 * Δ0) ^ 2 := by
    simp only [sub_self]
    simp [sadNormSq]
    positivity
  have hV : 0 ≤ V := le_trans (integral_nonneg fun ξ => sadDualSq_nonneg U hρ.le hσ.le _)
    (hH.second 0 (sadStart lam) hC0 hq0 hal0)
  set r : ℝ := 1 - η * ω with hr_def
  set c : ℝ := η * β ^ 2 / ω + η ^ 2 * V with hc_def
  have hr0 : 0 ≤ r := by have := hH.ηω_le; linarith
  have hc0 : 0 ≤ c := by positivity
  have hstep : ∀ m ξ, ∫⁻ a', Φ (G (iChain G (sadStart lam) ξ m) a') ∂(Q m : Measure Ξ) ≤
      ENNReal.ofReal r * Φ (iChain G (sadStart lam) ξ m) + ENNReal.ofReal c := by
    intro m ξ
    obtain ⟨hyC, hyq⟩ := sadPath E Ξ U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP h0 hH ξ m
    set y := iChain G (sadStart lam) ξ m with hy_def
    by_cases hal : sadNormSq U ρ σ (y - sadStart lam) ≤ (3 * Δ0) ^ 2
    · have h1 := sadMS_step hH m hyC hyq hal
      have hΦy : Φ y = ENNReal.ofReal (sadNormSq U ρ σ (y - xs)) := by
        simp only [hΦ_def, sadLive_of_alive U hal, one_mul]
      rw [hΦy, ← ENNReal.ofReal_mul hr0,
        ← ENNReal.ofReal_add (mul_nonneg hr0 (sadNormSq_nonneg U hρ.le hσ.le _)) hc0]
      exact h1
    · have hGy : ∀ a', G y a' = y := fun a' => by
        simp only [hG_def]
        unfold sadNext
        simp only [hal, ↓reduceIte]
      have hΦy : Φ y = 0 := by
        simp only [hΦ_def, sadLive_of_dead U hal, zero_mul, ENNReal.ofReal_zero]
      simp only [hGy, hΦy, lintegral_const, mul_zero, zero_mul, zero_add]
      exact bot_le
  have hpot := lintegral_iChain_pot_path G Q Φ (ENNReal.ofReal r) (ENNReal.ofReal c) hGm hΦ (sadStart lam)
    hstep n
  refine le_trans hpot ?_
  set D0 := sadNormSq U ρ σ ((sadStart lam : E × ℝ × ℝ) - xs) with hD0_def
  have hD0n : 0 ≤ D0 := sadNormSq_nonneg U hρ.le hσ.le _
  have hD0le : D0 ≤ Δ0 ^ 2 := hH.xs_start
  have hΦ0 : Φ (sadStart lam) = ENNReal.ofReal D0 := by
    simp only [hΦ_def, sadLive_of_alive U hal0, one_mul]
    rfl
  set S : ℝ := ∑ k ∈ Finset.range n, r ^ k with hS_def
  have hSn : 0 ≤ S := Finset.sum_nonneg fun k _ => pow_nonneg hr0 k
  have hsum : ∑ k ∈ Finset.range n, ENNReal.ofReal r ^ k = ENNReal.ofReal S := by
    rw [hS_def, ENNReal.ofReal_sum_of_nonneg (fun k _ => pow_nonneg hr0 k)]
    exact Finset.sum_congr rfl fun k _ => (ENNReal.ofReal_pow hr0 k).symm
  rw [hΦ0, hsum, ← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul (pow_nonneg hr0 n), ← ENNReal.ofReal_mul hc0,
    ← ENNReal.ofReal_add (mul_nonneg (pow_nonneg hr0 n) hD0n) (mul_nonneg hc0 hSn)]
  apply ENNReal.ofReal_le_ofReal
  -- the real inequality
  have hrexp : r ≤ Real.exp (-(η * ω)) := Real.one_sub_le_exp_neg (η * ω)
  have hrn : r ^ n ≤ Real.exp (-(ω * η * n)) := by
    have h1 := pow_le_pow_left₀ hr0 hrexp n
    have e : Real.exp (-(ω * η * n)) = Real.exp (-(η * ω)) ^ n := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [e]
    exact h1
  have hS1 : S * (η * ω) ≤ 1 := by
    have hg := geom_sum_mul r n
    have e : S * (η * ω) = 1 - r ^ n := by
      rw [hS_def]
      have : η * ω = -(r - 1) := by rw [hr_def]; ring
      rw [this, mul_neg, hg]
      ring
    rw [e]
    linarith [pow_nonneg hr0 n]
  have hcS : c * S ≤ η * V / ω + β ^ 2 / ω ^ 2 := by
    have e : c * S = (η * V / ω + β ^ 2 / ω ^ 2) * (S * (η * ω)) := by
      rw [hc_def]
      field_simp
      ring
    rw [e]
    have hk : 0 ≤ η * V / ω + β ^ 2 / ω ^ 2 := by positivity
    calc (η * V / ω + β ^ 2 / ω ^ 2) * (S * (η * ω)) ≤ (η * V / ω + β ^ 2 / ω ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hS1 hk
      _ = η * V / ω + β ^ 2 / ω ^ 2 := mul_one _
  have h1 : r ^ n * D0 ≤ Real.exp (-(ω * η * n)) * Δ0 ^ 2 :=
    mul_le_mul hrn hD0le hD0n (Real.exp_pos _).le
  linarith

end BcoDim.Lib
