/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Item4Chain
public import BcoDim.Field.Stage.CalibMom
public import BcoDim.Field.Stage.GaussMGF
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The one-step bounds of the ledger chain of item 4 pathwise

At every state of the ledger chain (`ledStep`, BcoDim/Field/Stage/Item4Chain.lean), one step under the canonical input
law `cinLawF` does not raise the exponential of each compensated accumulator, and raises the count of the steps where
the gap of the noise scales leaves the truncation by at most the deviation probability of the calibration. The
truncation `c̃² ≤ c̄²` does all the work, so no invariant of the state is needed.

* `ledStep_cross`: `E exp(λ a_S)` is not raised. Given the calibration directions and the blocks, the noise
  direction `Z` is standard Gaussian (`lintegral_cinLawF_Zf`) and `c̃`, `Φ'` are fixed, so
  `E exp(λ c̃ ⟪Φ', Z⟫) = exp(λ² c̃² ‖Φ'‖²/2) ≤ exp(λ (λ c̄²/2) ‖Φ'‖²)`.
* `ledStep_chi`: `E exp(a_Q/(4c̄²))` is not raised: at `u = c̃²/(4c̄²) ≤ 1/4`,
  `E exp(u (‖Z‖² - n)) ≤ exp(2nu²) ≤ exp(nu/2)` (`integral_exp_chi_le`).
* `ledStep_Y`: `E exp(16 a_Y)` is not raised when `E (X̄ - 1)² ≤ μ` at every state: `16 (X̄ - 1)² ∈ [0, 1]` and
  `e^y ≤ 1 + 2y` on `[0, 1]`, so `E e^{16 (X̄ - 1)²} ≤ 1 + 32 μ ≤ e^{32 μ}`.
* `ledStep_bad`: `E n_bad` grows by at most `2 exp(-16 B₀ t²)` a step when `2h'ν (t + c_bias)² ≤ c̄²` and the mean of
  the calibration lies in `[1 - c_bias, 1]`: off `|X̄ - E X̄| > t` (`meas_calX_dev_le`), `c² ≤ 2h'ν (X̄ - 1)² ≤ c̄²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

variable {P : OctParams} {O : ROracle E} {φ : E → ℝ}

/-- `e^y ≤ 1 + 2y` on `[0, 1]`, by the convexity of `exp` and `e ≤ 3`. -/
theorem exp_le_one_add_two_mul {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Real.exp y ≤ 1 + 2 * y := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (by linarith : 0 ≤ 1 - y) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
  have he := Real.exp_one_lt_three
  nlinarith

/-- The calibration directions and the blocks give a measurable truncated gap at a fixed state. -/
theorem measurable_cT_left (hφ : Measurable φ) (cb : ℝ) (q : StState E) :
    Measurable fun p : (Fin P.B0 → E) × (Fin P.B0 → Fin 4 → O.Θ) => cT P O φ cb q p.1 p.2 := by
  have h := (measurable_cT (P := P) (O := O) hφ cb).comp
    (measurable_const.prodMk measurable_id :
      Measurable fun p : (Fin P.B0 → E) × (Fin P.B0 → Fin 4 → O.Θ) => (q, p))
  exact h

/-- **The cross term.** One step does not raise `E exp(λ a_S)`. -/
theorem ledStep_cross {ℓ : ℝ} (hO : StageOracleF O φ ℓ) (hB : 0 < P.B0) {cb : ℝ} (hcb : 0 ≤ cb) (lam mu : ℝ)
    (x : LState E) :
    ∫⁻ ζ, ENNReal.ofReal (Real.exp (lam * (ledStep P O φ cb lam mu x ζ).2.2.1)) ∂cinLawF E O P.B0 ≤
      ENNReal.ofReal (Real.exp (lam * x.2.2.1)) := by
  have hφ : Measurable φ := hO.measurable_mean
  set v := phiG P φ x.1 with hv
  set a := x.2.2.1 with ha
  set H : ((Fin P.B0 → E) × (Fin P.B0 → Fin 4 → O.Θ)) → E → ℝ≥0∞ := fun p z =>
    ENNReal.ofReal (Real.exp (lam * (a + (cT P O φ cb x.1.1 p.1 p.2 * ⟪v, z⟫ - lam * cb / 2 * ‖v‖ ^ 2))))
    with hH
  have hc := measurable_cT_left (P := P) (O := O) hφ cb x.1.1
  have hHm : Measurable fun y : ((Fin P.B0 → E) × (Fin P.B0 → Fin 4 → O.Θ)) × E => H y.1 y.2 :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_const.add
      (((hc.comp measurable_fst).mul (measurable_const.inner measurable_snd)).sub measurable_const))))
  have e : ∀ ζ : CInF E P.B0 O.Θ, ENNReal.ofReal (Real.exp (lam * (ledStep P O φ cb lam mu x ζ).2.2.1)) =
      H (ζ.1.2, ζ.2) (Zf P O φ x.1.1 ζ) := fun ζ => rfl
  rw [lintegral_congr e, lintegral_cinLawF_Zf hO hB x.1.1 hHm]
  have hin : ∀ p, ∫⁻ z, H p z ∂stdGaussian E ≤ ENNReal.ofReal (Real.exp (lam * a)) := by
    intro p
    set c := cT P O φ cb x.1.1 p.1 p.2 with hcdef
    have hI : ∫ z, Real.exp (lam * c * ⟪v, z⟫) ∂stdGaussian E = Real.exp ((lam * c) ^ 2 * ‖v‖ ^ 2 / 2) :=
      integral_exp_inner_std_eq v (lam * c)
    have hint : Integrable (fun z => Real.exp (lam * c * ⟪v, z⟫)) (stdGaussian E) := by
      by_contra hni
      rw [integral_undef hni] at hI
      exact (Real.exp_pos _).ne' hI.symm
    set K := Real.exp (lam * a - lam ^ 2 * cb / 2 * ‖v‖ ^ 2) with hK
    have hfun : ∀ z, H p z = ENNReal.ofReal (K * Real.exp (lam * c * ⟪v, z⟫)) := by
      intro z
      show ENNReal.ofReal (Real.exp (lam * (a + (c * ⟪v, z⟫ - lam * cb / 2 * ‖v‖ ^ 2)))) = _
      rw [hK, ← Real.exp_add]
      congr 2
      ring
    rw [lintegral_congr hfun, ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul K)
      (Filter.Eventually.of_forall fun z => by positivity), integral_const_mul, hI, hK, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hc2 : c ^ 2 ≤ cb := cT_sq_le hcb _ _ _
    have h2 := mul_le_mul_of_nonneg_left hc2 (mul_nonneg (sq_nonneg lam) (sq_nonneg ‖v‖))
    nlinarith
  refine (lintegral_mono fun p => hin p).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- **The chi-square term.** One step does not raise `E exp(a_Q/(4c̄²))`. -/
theorem ledStep_chi {ℓ : ℝ} (hO : StageOracleF O φ ℓ) (hB : 0 < P.B0) {cb : ℝ} (hcb : 0 < cb) (lam mu : ℝ)
    (x : LState E) :
    ∫⁻ ζ, ENNReal.ofReal (Real.exp (1 / (4 * cb) * (ledStep P O φ cb lam mu x ζ).2.2.2.1)) ∂cinLawF E O P.B0 ≤
      ENNReal.ofReal (Real.exp (1 / (4 * cb) * x.2.2.2.1)) := by
  have hφ : Measurable φ := hO.measurable_mean
  set θ := 1 / (4 * cb) with hθ
  set a := x.2.2.2.1 with ha
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  set H : ((Fin P.B0 → E) × (Fin P.B0 → Fin 4 → O.Θ)) → E → ℝ≥0∞ := fun p z =>
    ENNReal.ofReal (Real.exp (θ * (a + (cT P O φ cb x.1.1 p.1 p.2 ^ 2 * (‖z‖ ^ 2 - Module.finrank ℝ E) -
      Module.finrank ℝ E / 2 * cT P O φ cb x.1.1 p.1 p.2 ^ 2)))) with hH
  have hc := measurable_cT_left (P := P) (O := O) hφ cb x.1.1
  have hHm : Measurable fun y : ((Fin P.B0 → E) × (Fin P.B0 → Fin 4 → O.Θ)) × E => H y.1 y.2 :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_const.add
      ((((hc.comp measurable_fst).pow_const 2).mul ((measurable_snd.norm.pow_const 2).sub_const _)).sub
        (((hc.comp measurable_fst).pow_const 2).const_mul _)))))
  have e : ∀ ζ : CInF E P.B0 O.Θ,
      ENNReal.ofReal (Real.exp (θ * (ledStep P O φ cb lam mu x ζ).2.2.2.1)) =
        H (ζ.1.2, ζ.2) (Zf P O φ x.1.1 ζ) := fun ζ => rfl
  rw [lintegral_congr e, lintegral_cinLawF_Zf hO hB x.1.1 hHm]
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hin : ∀ p, ∫⁻ z, H p z ∂stdGaussian E ≤ ENNReal.ofReal (Real.exp (θ * a)) := by
    intro p
    set c := cT P O φ cb x.1.1 p.1 p.2 with hcdef
    set u := θ * c ^ 2 with hu
    have hu0 : 0 ≤ u := by positivity
    have hu4 : u ≤ 1 / 4 := by
      have hc2 : c ^ 2 ≤ cb := cT_sq_le hcb.le _ _ _
      rw [hu, hθ, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
    have hint : Integrable (fun z : E => Real.exp (u * (‖z‖ ^ 2 - Module.finrank ℝ E))) (stdGaussian E) :=
      integrable_exp_chi u (by linarith)
    set K := Real.exp (θ * a - θ * (n / 2) * c ^ 2) with hK
    have hfun : ∀ z, H p z = ENNReal.ofReal (K * Real.exp (u * (‖z‖ ^ 2 - Module.finrank ℝ E))) := by
      intro z
      show ENNReal.ofReal (Real.exp (θ * (a + (c ^ 2 * (‖z‖ ^ 2 - Module.finrank ℝ E) -
        Module.finrank ℝ E / 2 * c ^ 2)))) = _
      rw [hK, ← Real.exp_add]
      congr 2
      rw [hu, hn]
      ring
    rw [lintegral_congr hfun, ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul K)
      (Filter.Eventually.of_forall fun z => by positivity), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (integral_exp_chi_le hu0 hu4)
      (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : 2 * n * u ^ 2 ≤ θ * (n / 2) * c ^ 2 := by
      have e2 : θ * (n / 2) * c ^ 2 = n * u / 2 := by rw [hu]; ring
      rw [e2]
      nlinarith [mul_nonneg hn0 hu0]
    linarith
  refine (lintegral_mono fun p => hin p).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- **The calibration term.** One step does not raise `E exp(16 a_Y)` when `E (X̄ - 1)² ≤ μ` at every state. -/
theorem ledStep_Y {ℓ : ℝ} (hO : StageOracleF O φ ℓ) (hB : 0 < P.B0) {mu : ℝ}
    (hmu : ∀ q : StState E, ∫ ζ, (calX P O φ q ζ - 1) ^ 2 ∂cinLawF E O P.B0 ≤ mu) (cb lam : ℝ) (x : LState E) :
    ∫⁻ ζ, ENNReal.ofReal (Real.exp (16 * (ledStep P O φ cb lam mu x ζ).2.2.2.2.1)) ∂cinLawF E O P.B0 ≤
      ENNReal.ofReal (Real.exp (16 * x.2.2.2.2.1)) := by
  have hφ : Measurable φ := hO.measurable_mean
  set a := x.2.2.2.2.1 with ha
  set q := x.1.1 with hq
  set Y : CInF E P.B0 O.Θ → ℝ := fun ζ => (calX P O φ q ζ - 1) ^ 2 with hY
  have hXm : Measurable fun ζ : CInF E P.B0 O.Θ => calX P O φ q ζ := by
    have h := (measurable_calX (P := P) (O := O) hφ).comp
      (measurable_const.prodMk measurable_id : Measurable fun ζ : CInF E P.B0 O.Θ => (q, ζ))
    exact h
  have hYm : Measurable Y := (hXm.sub_const 1).pow_const 2
  have hY0 : ∀ ζ, 0 ≤ Y ζ := fun ζ => sq_nonneg _
  have hY1 : ∀ ζ, 16 * Y ζ ≤ 1 := by
    intro ζ
    have h := abs_calX_sub_one_le hO hB q ζ
    have h2 : (calX P O φ q ζ - 1) ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    simp only [hY]
    nlinarith
  have hYi : Integrable Y (cinLawF E O P.B0) :=
    integrable_of_abs_le hYm (C := 1) fun ζ => by
      rw [abs_of_nonneg (hY0 ζ)]
      linarith [hY1 ζ]
  have hmu' : ∫ ζ, Y ζ ∂cinLawF E O P.B0 ≤ mu := hmu q
  set K := Real.exp (16 * a - 32 * mu) with hK
  have hpt : ∀ ζ, ENNReal.ofReal (Real.exp (16 * (ledStep P O φ cb lam mu x ζ).2.2.2.2.1)) ≤
      ENNReal.ofReal (K * (1 + 32 * Y ζ)) := by
    intro ζ
    have e : Real.exp (16 * (ledStep P O φ cb lam mu x ζ).2.2.2.2.1) = K * Real.exp (16 * Y ζ) := by
      rw [hK, ← Real.exp_add]
      congr 1
      show 16 * (a + ((calX P O φ q ζ - 1) ^ 2 - 2 * mu)) = 16 * a - 32 * mu + 16 * (calX P O φ q ζ - 1) ^ 2
      ring
    rw [e]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have h := exp_le_one_add_two_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (hY0 ζ)) (hY1 ζ)
    linarith
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  have hint : Integrable (fun ζ => K * (1 + 32 * Y ζ)) (cinLawF E O P.B0) :=
    ((integrable_const 1).add (hYi.const_mul 32)).const_mul K
  have hI : ∫ ζ, K * (1 + 32 * Y ζ) ∂cinLawF E O P.B0 = K * (1 + 32 * ∫ ζ, Y ζ ∂cinLawF E O P.B0) := by
    rw [integral_const_mul, integral_add (integrable_const 1) (hYi.const_mul 32), integral_const_mul]
    simp
  refine (lintegral_mono hpt).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun ζ => mul_nonneg hK0 (by linarith [hY0 ζ])), hI]
  refine ENNReal.ofReal_le_ofReal ?_
  calc K * (1 + 32 * ∫ ζ, Y ζ ∂cinLawF E O P.B0) ≤ K * (1 + 32 * mu) :=
        mul_le_mul_of_nonneg_left (by linarith) hK0
    _ ≤ K * Real.exp (32 * mu) := by
        refine mul_le_mul_of_nonneg_left ?_ hK0
        linarith [Real.add_one_le_exp (32 * mu)]
    _ = Real.exp (16 * a) := by
        rw [hK, ← Real.exp_add]
        congr 1
        ring

/-- **The count of the steps off the truncation.** One step raises `E n_bad` by at most `2 exp(-16 B₀ t²)` when
`2h'ν (t + c_bias)² ≤ c̄²` and the mean of the calibration is at least `1 - c_bias`. -/
theorem ledStep_bad {ℓ : ℝ} (hO : StageOracleF O φ ℓ) (hB : 0 < P.B0) (hh : 0 ≤ 2 * (P.h / 2) * P.ν)
    {cb t cbias : ℝ} (ht : 0 ≤ t) (hcb : 2 * (P.h / 2) * P.ν * (t + cbias) ^ 2 ≤ cb)
    (hm : ∀ z : E, -(4 * cbias) ≤ calMean O φ P.s z) (lam mu : ℝ) (x : LState E) :
    ∫⁻ ζ, ENNReal.ofReal (ledStep P O φ cb lam mu x ζ).2.1 ∂cinLawF E O P.B0 ≤
      ENNReal.ofReal x.2.1 + ENNReal.ofReal (2 * Real.exp (-16 * P.B0 * t ^ 2)) := by
  have hφ : Measurable φ := hO.measurable_mean
  set q := x.1.1 with hq
  set m := 1 + calMean O φ P.s (q.1 + q.2.1) / 4 with hm_def
  set T := {ζ : CInF E P.B0 O.Θ | t < |calX P O φ q ζ - m|} with hT
  have hmle : calMean O φ P.s (q.1 + q.2.1) ≤ 0 := calMean_le hO P.s _
  have hmge := hm (q.1 + q.2.1)
  have hcb0 : 0 ≤ cbias := by linarith
  -- off `T`, the gap of the noise scales stays in the truncation
  have hin : ∀ ζ : CInF E P.B0 O.Θ, cb < cW P O φ q ζ.1.2 ζ.2 ^ 2 → ζ ∈ T := by
    intro ζ hζ
    by_contra hnot
    simp only [hT, Set.mem_ofPred_eq, not_lt] at hnot
    have hX0 : 0 ≤ calXW P O φ q ζ.1.2 ζ.2 := le_trans (by norm_num) (calX_ge hO hB q ζ)
    have h1 := cW_sq_le (P := P) (O := O) (φ := φ) (q := q) (W' := ζ.1.2) (β := ζ.2) hh hX0
    have hX : |calX P O φ q ζ - 1| ≤ t + cbias := by
      have e : calX P O φ q ζ - 1 = (calX P O φ q ζ - m) + (m - 1) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add hnot ?_)
      rw [abs_le]
      constructor <;> simp only [hm_def] <;> linarith
    have h2 : (calXW P O φ q ζ.1.2 ζ.2 - 1) ^ 2 ≤ (t + cbias) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hX 2
    have h3 := mul_le_mul_of_nonneg_left h2 hh
    linarith
  have hpt : ∀ ζ, ENNReal.ofReal (ledStep P O φ cb lam mu x ζ).2.1 ≤
      ENNReal.ofReal x.2.1 + T.indicator 1 ζ := by
    intro ζ
    show ENNReal.ofReal (x.2.1 + (if cb < cW P O φ q ζ.1.2 ζ.2 ^ 2 then 1 else 0)) ≤ _
    refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
    by_cases hc : cb < cW P O φ q ζ.1.2 ζ.2 ^ 2
    · rw [Set.indicator_of_mem (hin ζ hc)]
      simp [hc]
    · simp [hc]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact add_le_add le_rfl ((lintegral_indicator_one_le T).trans (meas_calX_dev_le P hO hB q ht))

end

end BcoDim.Stage.N3
