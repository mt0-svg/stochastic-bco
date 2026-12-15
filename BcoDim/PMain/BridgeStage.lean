/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Top
public import BcoDim.PRun.Spec.Run
public import BcoDim.Stage.Centre.Spec
public import BcoDim.Stage.Spec.SmoothPhi

@[expose] public section

/-!
# Bridge a: the count's stage hypotheses from the stage at a general centre level

The count (BcoDim/PRun/Spec/Run.lean) reads the stage in scaled frame coordinates `y = x/R`: `stagePS R St` plays the
stage `St` at the centre `R y` and reads its output `x̄` (an estimate of the Gibbs mean's displacement `m(R y)`) as
`a = x̄/R`. With `J(y) = (Φ(R y) - f⋆)/G` (`JS`), `Φ` the free energy at `γ = R²/G`, the gradient is
`∇J(y) = -m(R y)/R` (`gJS`), and the stage's error in the count is
`n = a + ∇J(y) = (x̄ - m)/R = -(R/G) e`, `e = γ⁻¹ (m - x̄)` the error of `StageGoodAt`.

* `stageGood_of_at`: on `StageGoodAt S Λ (R • S_set) m (span s) x̄`, the count's `StageGood` holds at `a = x̄/R`:
  `|⟪n, w⟫| = |⟪e, R w⟫|/G ≤ b_F(Λ)` on `S_set`, `|⟪n, s⟫| ≤ (R/G) ‖Π_{span s} e‖ ‖s‖ ≤ (R b_S(Λ)/D) ‖s‖`, and
  `‖n‖ = (R/G) ‖e‖ ≤ R e_N(Λ)/G`.
* `stageHypPS_of_at`: `StageHypPS` from `StageSpecAt` at `Λ = C_J K²`, `V = span s` (dimension at most `1 ≤ d_S`) and
  `K_out = R • S_set`, when `K R ≤ 2 D`, `b_F(Λ) ≤ b^S_F`, `b_S(Λ) ≤ b_U`, `R e_N(Λ) ≤ G`, `p_st ≤ p_st'`.
* `stageBillPS_of_at`: `StageBillPS` from the stage's `cost` at `w = m(R y)`, with two bounds of Lemma 4.2:
  `f̂(R y + m) ≤ Φ(R y)` and `‖m‖² ≤ R²/(2C₀) + 4γ (Φ(R y) - f⋆)`, so the bill is at most
  `plays (2.2 G J(y) + (29/60) G/C₀)`.

Junk values: `R⁻¹`, `S.γ⁻¹` and the divisions by `G`, `D`, `C₀`, `K` are read at positive values under the stage's
regime (`R, G > 0`, `D ≥ R`, `C₀ ≥ 25`) and `K > 0`.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal Pointwise

namespace BcoDim.PMain

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage BcoDim.PRun

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The scaled free energy `J(y) = (Φ(R y) - f⋆)/G`. -/
noncomputable def JS (S : StageParams) (φ : E → ℝ) (ψs : ℝ) (y : E) : ℝ :=
  (freeEnergy (smoothed φ S.s) S.ν S.γ (S.R • y) - ψs) / S.G

/-- The gradient of the scaled free energy, `∇J(y) = -m(R y)/R`. -/
noncomputable def gJS (S : StageParams) (φ : E → ℝ) (y : E) : E :=
  -(S.R⁻¹) • gibbsMean (smoothed φ S.s) S.ν S.γ (S.R • y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The stage's error in the count is `-(R/G)` times the error of `StageGoodAt`. -/
theorem stage_err_eq (S : StageParams) (hR : 0 < S.R) (hG : 0 < S.G) (m xbar : E) :
    S.R⁻¹ • xbar + -(S.R⁻¹) • m = -(S.R / S.G) • (S.γ⁻¹ • (m - xbar)) := by
  have hγ : S.γ = S.R ^ 2 / S.G := rfl
  rw [hγ, smul_smul, inv_div]
  have e : -(S.R / S.G) * (S.G / S.R ^ 2) = -S.R⁻¹ := by field_simp
  rw [e]
  module

omit [BorelSpace E] in
/-- **The count's good event from the stage's**, at `a = x̄/R`. -/
theorem stageGood_of_at (S : StageParams) (hR : RegimeCore S.toOctParams) (C : PRun.PSParams) (Λ : ℝ)
    (Sset : Set E) (φ : E → ℝ) (y s xbar : E) (hK : 0 < C.K) (hKR : C.K * S.R ≤ 2 * S.D)
    (hbF : S.bFAt Λ ≤ C.bSF) (hbU : S.bSAt Λ ≤ C.bU) (heN : S.R * S.eNormAt Λ ≤ S.G)
    (hgood : StageGoodAt S Λ (S.R • Sset) (gibbsMean (smoothed φ S.s) S.ν S.γ (S.R • y)) (Submodule.span ℝ {s})
      xbar) :
    StageGood C (gJS S φ) Sset y s (S.R⁻¹ • xbar) := by
  have hRp : 0 < S.R := hR.pos_R
  have hG : 0 < S.G := hR.pos_G
  have hD : 0 < S.D := lt_of_lt_of_le hRp hR.R_le_D
  set m := gibbsMean (smoothed φ S.s) S.ν S.γ (S.R • y)
  set e := S.γ⁻¹ • (m - xbar) with he
  have key : S.R⁻¹ • xbar + gJS S φ y = -(S.R / S.G) • e := stage_err_eq S hRp hG m xbar
  obtain ⟨h1, h2, h3⟩ := hgood
  have hc : 0 < S.R / S.G := div_pos hRp hG
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  · rw [key, inner_smul_left]
    have hRw : S.R • w ∈ S.R • Sset := Set.smul_mem_smul_set hw
    have hb := h1 _ hRw
    rw [inner_smul_right] at hb
    have e1 : (starRingEnd ℝ) (-(S.R / S.G)) * ⟪e, w⟫ = -(1 / S.G) * (S.R * ⟪e, w⟫) := by
      simp only [conj_trivial]
      field_simp
    rw [e1, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / S.G)]
    calc 1 / S.G * |S.R * ⟪e, w⟫| ≤ 1 / S.G * (S.bFAt Λ * S.G) := by gcongr
      _ = S.bFAt Λ := by field_simp
      _ ≤ C.bSF := hbF
  · set V := Submodule.span ℝ {s}
    have hsV : s ∈ V := Submodule.mem_span_singleton_self s
    have hproj : ⟪e, s⟫ = ⟪V.starProjection e, s⟫ := by
      rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hsV]
    have hbS : 0 ≤ S.bSAt Λ := by
      have : 0 ≤ S.D * ‖V.starProjection e‖ := by positivity
      exact nonneg_of_mul_nonneg_left (this.trans h2) hG
    have hPe : ‖V.starProjection e‖ ≤ S.bSAt Λ * S.G / S.D := by
      rw [le_div_iff₀ hD]
      linarith
    rw [key, inner_smul_left, conj_trivial, abs_mul, abs_neg, abs_of_pos hc, hproj]
    have hcs := abs_real_inner_le_norm (V.starProjection e) s
    have hfin : S.R / S.G * (S.bSAt Λ * S.G / S.D) ≤ 2 * C.bU / C.K := by
      have e2 : S.R / S.G * (S.bSAt Λ * S.G / S.D) = S.R * S.bSAt Λ / S.D := by field_simp
      rw [e2, div_le_div_iff₀ hD hK]
      nlinarith [mul_le_mul_of_nonneg_right hKR hbS]
    calc S.R / S.G * |⟪V.starProjection e, s⟫| ≤ S.R / S.G * (‖V.starProjection e‖ * ‖s‖) := by gcongr
      _ ≤ S.R / S.G * (S.bSAt Λ * S.G / S.D * ‖s‖) := by gcongr
      _ = S.R / S.G * (S.bSAt Λ * S.G / S.D) * ‖s‖ := by ring
      _ ≤ 2 * C.bU / C.K * ‖s‖ := by gcongr
  · rw [key, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc]
    calc S.R / S.G * ‖e‖ ≤ S.R / S.G * S.eNormAt Λ := by gcongr
      _ = S.R * S.eNormAt Λ / S.G := by ring
      _ ≤ 1 := by rw [div_le_one hG]; exact heN

omit [FiniteDimensional ℝ E] in
/-- The stage read in scaled coordinates has the image law of the stage at `R y` by `x̄ ↦ x̄/R`, on every set. -/
theorem olawN_stagePS_apply [Inhabited E] {R : ℝ} (hR : R ≠ 0) (St : Machine E E E) {N : NoiseSeq} {φ : E → ℝ}
    (hφ : Measurable φ) (y : E) (T : Set E) :
    (stagePS R St).olawN N φ y T = St.olawN N φ (R • y) ((fun x : E => R⁻¹ • x) ⁻¹' T) := by
  have hne : (R⁻¹ : ℝ) ≠ 0 := inv_ne_zero hR
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero R⁻¹ hne).toMeasurableEquiv
  have he : (e : E → E) = fun x : E => R⁻¹ • x := rfl
  have hmap : (stagePS R St).olawN N φ y = (St.olawN N φ (R • y)).map e := by
    ext A hA
    rw [stagePS, Machine.olawN_andThen_pure hφ _ (measurable_const_smul R⁻¹) y hA, Machine.olawN_comap,
      Measure.map_apply e.measurable hA, he]
  rw [hmap, e.map_apply, he]

omit [FiniteDimensional ℝ E] in
/-- The stage read in scaled coordinates bills as the stage at `R y`. -/
theorem ecostN_stagePS [Inhabited E] (R : ℝ) (St : Machine E E E) {N : NoiseSeq} {φ : E → ℝ} {b : E → ℝ≥0∞}
    (hφ : Measurable φ) (hb : Measurable b) (y : E) :
    (stagePS R St).ecostN N φ b y = St.ecostN N φ b (R • y) := by
  rw [stagePS, Machine.ecostN_andThen_pure hφ hb, Machine.ecostN_comap]

/-- **Bridge a, the good event**: the count's `StageHypPS` from the stage at the centre level `Λ = C_J K²`. -/
theorem stageHypPS_of_at [Inhabited E] (S : StageParams) (hR : S.Regime') (C : PRun.PSParams) {φ : E → ℝ}
    (hφ : Measurable φ) {ψs : ℝ} {Sset : Set E} {St : Machine E E E}
    (hSt : StageSpecAt S φ ψs (S.R • Sset) St) (hK : 0 < C.K) (hKR : C.K * S.R ≤ 2 * S.D)
    (hbF : S.bFAt (C.CJ * C.K ^ 2) ≤ C.bSF) (hbU : S.bSAt (C.CJ * C.K ^ 2) ≤ C.bU)
    (heN : S.R * S.eNormAt (C.CJ * C.K ^ 2) ≤ S.G) (hpst : S.pst ≤ C.pst) :
    StageHypPS C φ (JS S φ ψs) (gJS S φ) Sset (stagePS S.R St) := by
  intro N hN y s hy _
  have hRp : 0 < S.R := hR.pos_R
  have hG : 0 < S.G := hR.pos_G
  set Λ := C.CJ * C.K ^ 2
  set V := Submodule.span ℝ {s}
  have hV : Module.finrank ℝ V ≤ S.dS := ((finrank_span_le_card ({s} : Set E)).trans (by simp)).trans hR.dS_pos
  have hlev : freeEnergy (smoothed φ S.s) S.ν S.γ (S.R • y) - ψs ≤ Λ * S.G := by
    have h : JS S φ ψs y ≤ Λ := hy
    unfold JS at h
    rwa [div_le_iff₀ hG] at h
  rw [olawN_stagePS_apply hRp.ne' St hφ y]
  refine (measure_mono fun xbar hx => ?_).trans ((hSt.good N hN Λ (S.R • y) V hV hlev).trans
    (ENNReal.ofReal_le_ofReal hpst))
  intro hgood
  exact hx (stageGood_of_at S hR.toRegimeCore C Λ Sset φ y s xbar hK hKR hbF hbU heN hgood)

/-- **Bridge a, the bill**: the count's `StageBillPS` from the stage's `cost` at `w = m(R y)`, with the bound on
`f̂(c + m(c))` and the mean bound of Lemma 4.2 of the paper. -/
theorem stageBillPS_of_at [Inhabited E] (S : StageParams) (hR : RegimeCore S.toOctParams) (C : PRun.PSParams)
    {φ : E → ℝ} (hφ : Measurable φ) {ψs : ℝ} {Kout : Set E} {St : Machine E E E}
    (hSt : StageSpecAt S φ ψs Kout St) (hS : SmoothPhiAt S.toOctParams (smoothed φ S.s) ψs)
    (hB0 : (stagePlaysN S.toOctParams : ℝ) * (29 / 60 * S.G / S.C0) ≤ C.B0)
    (hB1 : (stagePlaysN S.toOctParams : ℝ) * (11 / 5 * S.G) ≤ C.B1) :
    StageBillPS C φ (octBill φ ψs) (JS S φ ψs) (stagePS S.R St) := by
  intro N hN y _
  have hRp : 0 < S.R := hR.pos_R
  have hG : 0 < S.G := hR.pos_G
  have hC0 : 0 < S.C0 := by linarith [hR.C0_ge.2]
  have hb : Measurable (octBill φ ψs) := ENNReal.measurable_ofReal.comp (hφ.sub_const _)
  rw [ecostN_stagePS S.R St hφ hb y]
  set c := S.R • y
  set m := gibbsMean (smoothed φ S.s) S.ν S.γ c
  set x := freeEnergy (smoothed φ S.s) S.ν S.γ c - ψs with hx
  have hx0 : 0 ≤ x := sub_nonneg.2 (hS.lower c)
  have hJ : x = S.G * JS S φ ψs y := by
    unfold JS
    field_simp
    exact hx
  have hγ : S.γ = S.R ^ 2 / S.G := rfl
  have hγp : 0 < S.γ := by rw [hγ]; positivity
  have h1 : smoothed φ S.s (c + m) - ψs ≤ x := by rw [hx]; linarith [hS.mean_le c]
  have h2 : 3 / 10 * ‖m‖ ^ 2 / S.γ ≤ 3 / 20 * S.G / S.C0 + 6 / 5 * x := by
    have hm := hS.mean_sq c
    rw [div_le_iff₀ hγp]
    have e : (3 / 20 * S.G / S.C0 + 6 / 5 * x) * S.γ = 3 / 10 * (S.R ^ 2 / (2 * S.C0) + 4 * S.γ * x) := by
      rw [hγ]
      field_simp
      ring
    rw [e]
    have : ‖m‖ ^ 2 ≤ S.R ^ 2 / (2 * S.C0) + 4 * S.γ * x := hm
    linarith
  have hJ0 : 0 ≤ JS S φ ψs y := div_nonneg hx0 hG.le
  have hpl : (0 : ℝ) ≤ stagePlaysN S.toOctParams := Nat.cast_nonneg _
  refine (hSt.cost N hN c m).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hpl]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : smoothed φ S.s (c + m) - ψs + 3 / 10 * ‖m‖ ^ 2 / S.γ + S.G / (3 * S.C0) ≤
      11 / 5 * S.G * JS S φ ψs y + 29 / 60 * S.G / S.C0 := by
    have e : S.G / (3 * S.C0) = 1 / 3 * S.G / S.C0 := by field_simp
    rw [e]
    have h4 : 11 / 5 * S.G * JS S φ ψs y = 11 / 5 * x := by rw [hJ]; ring
    rw [h4]
    have e2 : 3 / 20 * S.G / S.C0 + 1 / 3 * S.G / S.C0 = 29 / 60 * S.G / S.C0 := by field_simp; ring
    linarith
  calc (stagePlaysN S.toOctParams : ℝ) *
        (smoothed φ S.s (c + m) - ψs + 3 / 10 * ‖m‖ ^ 2 / S.γ + S.G / (3 * S.C0))
      ≤ (stagePlaysN S.toOctParams : ℝ) * (11 / 5 * S.G * JS S φ ψs y + 29 / 60 * S.G / S.C0) := by gcongr
    _ = (stagePlaysN S.toOctParams : ℝ) * (29 / 60 * S.G / S.C0) +
          (stagePlaysN S.toOctParams : ℝ) * (11 / 5 * S.G) * JS S φ ψs y := by ring
    _ ≤ C.B0 + C.B1 * JS S φ ψs y := by gcongr

end

end BcoDim.PMain
