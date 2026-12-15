/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Centre.Item5
public import BcoDim.Stage.Lift.Good

@[expose] public section

/-!
# The good event of the stage at (R') with the centre at the level `Λ`

The assembly of `stage_goodN'` (BcoDim/Stage/Lift/Good.lean) at a centre with `Φ(y) - ψs ≤ ΛG`: items 3, 4 and 6
are those of `stage_goodN'`, which do not read the centre's level; item 5 is `itemFiveN_at`, whose burn-in starts
from `(R²/(2C₀))^{1/2} + (2Λ)^{1/2} R + W₂`, the share `b_bu(Λ)`. `stageGoodAt_of_bounds` is `stageGood'_of_bounds`
(BcoDim/Stage/Lift/GoodBounds.lean) at the shares of the level `Λ`, without its bound `‖x̄‖ ≤ 12 R`, the only step
that read `‖m‖ ≤ 3R` (with `3 + b_ng + b_norm ≤ 12`). The failure is the same `p_st` (`stage_goodN_at`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine BcoDim.Stage.N3

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The good event at the level `Λ` is closed in the output. -/
theorem isClosed_stageGoodAt (S : StageParams) (Λ : ℝ) (Kout : Set E) (my : E) (V : Submodule ℝ E) :
    IsClosed {xbar | StageGoodAt S Λ Kout my V xbar} := by
  have h1 : IsClosed {xbar : E | ∀ p ∈ Kout, |⟪S.γ⁻¹ • (my - xbar), p⟫| ≤ S.bFAt Λ * S.G} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {xbar : E | S.D * ‖V.starProjection (S.γ⁻¹ • (my - xbar))‖ ≤ S.bSAt Λ * S.G} :=
    isClosed_le (by fun_prop) continuous_const
  have h3 : IsClosed {xbar : E | ‖S.γ⁻¹ • (my - xbar)‖ ≤ S.eNormAt Λ} :=
    isClosed_le (continuous_norm.comp (continuous_const.smul (continuous_const.sub continuous_id)))
      continuous_const
  exact h1.inter (h2.inter h3)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The good event at the level `Λ` from the bounds of items 3 to 6: `stageGood'_of_bounds` with `b_bu(Λ)` in
place of `b_bu`, without the bound on `‖x̄‖`. -/
theorem stageGoodAt_of_bounds (S : StageParams) (hR : RegimeCore S.toOctParams) (Λ : ℝ) {Kout : Set E}
    (hK : Kout ⊆ Metric.closedBall 0 (3 * S.D)) (V : Submodule ℝ E) {my u xt xbar mΨ : E}
    (h5 : ‖my - u‖ ≤ S.γ * S.G * (S.b5 + S.bbuAt Λ) / S.D) (h4 : ‖S.γ • mΨ - u‖ ≤ S.γ * S.G * S.b4 / S.D)
    (h3 : ‖xbar - xt‖ ≤ S.γ * S.G * S.b3 / S.D)
    (h6K : supportFn (Kout ∪ -Kout) (S.γ⁻¹ • xt - mΨ) ≤ S.G * S.bLip)
    (h6S : S.D * supportFn ((V : Set E) ∩ Metric.closedBall 0 1) (S.γ⁻¹ • xt - mΨ) ≤
      S.D * S.L0 * (Real.pi / 2 * √(S.dS : ℝ) + S.tail))
    (h6T : supportFn (((⊤ : Submodule ℝ E) : Set E) ∩ Metric.closedBall 0 1) (S.γ⁻¹ • xt - mΨ) ≤
      S.L0 * (Real.pi / 2 * √(S.n : ℝ) + S.tail)) :
    StageGoodAt S Λ Kout my V xbar := by
  have hγ : 0 < S.γ := stage_γ_pos hR
  have hD : 0 < S.D := stage_D_pos S.toOctParams hR
  have hG : 0 < S.G := hR.pos_G
  have hγne : S.γ ≠ 0 := hγ.ne'
  have hDne : S.D ≠ 0 := hD.ne'
  have hGne : S.G ≠ 0 := hG.ne'
  set ξ := S.γ⁻¹ • xt - mΨ with hξ
  set r := S.γ⁻¹ • (my - u) + S.γ⁻¹ • (u - S.γ • mΨ) + S.γ⁻¹ • (xt - xbar) with hr_def
  have key : S.γ⁻¹ • (my - xbar) = r - ξ := by
    rw [hr_def, hξ]
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hγne, one_smul]
    abel
  -- the non-Gaussian part: `‖r‖ ≤ G b_ng(Λ) / D`
  have hr : ‖r‖ ≤ S.G * S.bngAt Λ / S.D := by
    have h1 := goodBounds_norm_inv_smul_le hγ h5
    have h2 := goodBounds_norm_inv_smul_le (G := S.G) (b := S.b4) hγ (v := u - S.γ • mΨ)
      (by rw [norm_sub_rev]; exact h4)
    have h3' := goodBounds_norm_inv_smul_le (G := S.G) (b := S.b3) hγ (v := xt - xbar)
      (by rw [norm_sub_rev]; exact h3)
    have t1 := norm_add_le (S.γ⁻¹ • (my - u) + S.γ⁻¹ • (u - S.γ • mΨ)) (S.γ⁻¹ • (xt - xbar))
    have t2 := norm_add_le (S.γ⁻¹ • (my - u)) (S.γ⁻¹ • (u - S.γ • mΨ))
    have hsum : S.G * (S.b5 + S.bbuAt Λ) / S.D + S.G * S.b4 / S.D + S.G * S.b3 / S.D =
        S.G * S.bngAt Λ / S.D := by
      unfold StageParams.bngAt
      ring
    rw [hr_def]
    linarith
  have hGb : 0 ≤ S.G * S.bngAt Λ / S.D := (norm_nonneg r).trans hr
  rw [supportFn_subspace_ball] at h6S
  -- the Euclidean part: `‖ξ‖ ≤ L₀ ((π/2) √n + t)`
  have hξ' : ‖ξ‖ ≤ S.L0 * (Real.pi / 2 * √(S.n : ℝ) + S.tail) := by
    have hT : (⊤ : Submodule ℝ E).starProjection ξ = ξ :=
      (⊤ : Submodule ℝ E).starProjection_eq_self_iff.2 Submodule.mem_top
    rw [supportFn_subspace_ball, hT] at h6T
    exact h6T
  have hMK : ∀ p ∈ Kout, ‖p‖ ≤ 3 * S.D := fun p hp => by simpa using hK hp
  -- items 3, 4 and 5 and item 6 on `K_out`: `|⟪r - ξ, p⟫| ≤ 3 G b_ng(Λ) + G b_Lip`
  have c1 : ∀ p ∈ Kout, |⟪S.γ⁻¹ • (my - xbar), p⟫| ≤ S.bFAt Λ * S.G := by
    intro p hp
    rw [key]
    have hs := abs_inner_le_supportFn_symm hMK hp ξ
    have hrp : |⟪r, p⟫| ≤ S.G * S.bngAt Λ / S.D * (3 * S.D) :=
      (abs_real_inner_le_norm r p).trans (mul_le_mul hr (hMK p hp) (norm_nonneg _) hGb)
    have e : |⟪r - ξ, p⟫| ≤ |⟪r, p⟫| + |⟪p, ξ⟫| := by
      rw [inner_sub_left, real_inner_comm p ξ]
      exact abs_sub _ _
    have e2 : S.G * S.bngAt Λ / S.D * (3 * S.D) = 3 * (S.G * S.bngAt Λ) := by
      rw [div_mul_eq_mul_div, div_eq_iff hDne]
      ring
    unfold StageParams.bFAt
    linarith
  -- item 6 on the span with items 3 to 5: `D ‖Π_V (r - ξ)‖ ≤ G b_ng(Λ) + D L₀ ((π/2) √d_S + t)`
  have c2 : S.D * ‖V.starProjection (S.γ⁻¹ • (my - xbar))‖ ≤ S.bSAt Λ * S.G := by
    rw [key]
    have h1 : ‖V.starProjection (r - ξ)‖ ≤ ‖r‖ + ‖V.starProjection ξ‖ := by
      rw [map_sub]
      have := V.norm_starProjection_apply_le r
      linarith [norm_sub_le (V.starProjection r) (V.starProjection ξ)]
    have h2 : S.D * ‖r‖ ≤ S.G * S.bngAt Λ := by
      have h := mul_le_mul_of_nonneg_left hr hD.le
      have e : S.D * (S.G * S.bngAt Λ / S.D) = S.G * S.bngAt Λ := by field_simp
      linarith
    have e : S.bSAt Λ * S.G = S.D * S.L0 * (Real.pi / 2 * √(S.dS : ℝ) + S.tail) + S.G * S.bngAt Λ := by
      unfold StageParams.bSAt
      rw [add_mul, div_mul_cancel₀ _ hGne]
      ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left h1 hD.le
    linarith
  -- the error: `‖γ⁻¹ (m - x̄)‖ = ‖r - ξ‖ ≤ G b_ng(Λ) / D + L₀ ((π/2) √n + t) = e_N(Λ)`
  have c4 : ‖S.γ⁻¹ • (my - xbar)‖ ≤ S.eNormAt Λ := by
    rw [key]
    unfold StageParams.eNormAt
    have e : S.bngAt Λ * S.G / S.D = S.G * S.bngAt Λ / S.D := by ring
    linarith [norm_sub_le r ξ]
  exact ⟨c1, c2, c4⟩

/-- The good event of the stage at (R') at the level `Λ` of the centre: for every centre with `Φ(y) - ψs ≤ ΛG`, the
output of `stageN` fails `StageGoodAt S Λ` with probability at most `p_st`, from item 3 at the moment `p`. -/
theorem stage_goodN_at (S : StageParams) (φ : E → ℝ) {ψs : ℝ} {Kout : Set E} (hR : S.Regime')
    (h3m : Item3MomSpec S) (hF' : StageFrame' S φ ψs Kout) {N : NoiseSeq} (hN : N ∈ noiseN3) (Λ : ℝ) (y : E)
    (V : Submodule ℝ E) (hSd : Module.finrank ℝ V ≤ S.dS)
    (hy : freeEnergy (smoothed φ S.s) S.ν S.γ y - ψs ≤ Λ * S.G) :
    (stageN S.toOctParams).olawN N φ y
      {xbar | ¬ StageGoodAt S Λ Kout (gibbsMean (smoothed φ S.s) S.ν S.γ y) V xbar} ≤ ENNReal.ofReal S.pst := by
  set P := S.toOctParams with hP
  have hRc : RegimeCore P := hR.toRegimeCore
  have hF : StageFrame P φ ψs Kout := hF'.toFrame hR
  have hS := stepHyp_of_regime P hRc hF
  have hg := continuous_steinGrad_of_stepHyp P φ hS
  have hφm : Measurable φ := (continuous_of_lip hF.lip).measurable
  have hγ := stage_γ_pos hRc
  have hD := stage_D_pos P hRc
  set my := gibbsMean (smoothed φ P.s) P.ν P.γ y with hmy
  set Bad := {xbar : E | ¬ StageGoodAt S Λ Kout my V xbar} with hBad
  have hA : MeasurableSet Bad := (isClosed_stageGoodAt S Λ Kout my V).measurableSet.compl
  rw [olawN_stageN_apply hφm N y hA]
  set c3 := ENNReal.ofReal S.item3Fail with hc3
  set cn := ENNReal.ofReal S.δ' with hcn
  set Gb := {ζ : Fin (nstepsN P) → ZetaN P.B0 | ¬ NoiseGoodN P ζ} with hGb
  have hGbm : MeasurableSet Gb := (measurableSet_noiseGoodN P).compl
  have hMK : ∀ p ∈ Kout, ‖p‖ ≤ 3 * P.D := fun p hp => by simpa using hF.kout_ball hp
  set μD := stdGaussian (DirSp (nstepsN P) (P.B0 + 1) E) with hμD
  have hset : MeasurableSet {ω : Fin (nstepsN P) → InN E P.B0 | outN P (stXN P φ) y ω ∈ Bad} :=
    measurable_outN P (measurable_stXN P φ hφm) y hA
  have hpt : ∀ ζ : Fin (nstepsN P) → ZetaN P.B0,
      (Measure.pi fun k : Fin (nstepsN P) => inLaw (E := E) P (zext P ζ) k)
        {ω | outN P (stXN P φ) y ω ∈ Bad} ≤ c3 + (cn + cn + cn) + Gb.indicator 1 ζ := by
    intro ζ
    by_cases hz : NoiseGoodN P ζ
    · -- the noise event: items 3 to 6
      have hzr : ∑ j ∈ Finset.range (nstepsN P), (√(statX P.B0 (zext P ζ j).1 (zext P ζ j).2) - 1) ^ 2 ≤
          39 / 5 * (burnN P : ℝ) / P.B0 := by
        have h2 := hz.2
        simp only [sqDev] at h2
        rw [Finset.sum_range]
        simp only [zext_fin]
        exact h2
      have hγmΨ : P.γ • fluctMeanN P φ y ζ = ∫ ω, outN P (tildeXN P φ) y ω
          ∂(Measure.pi fun k : Fin (nstepsN P) => inLaw (E := E) P (zext P ζ) k) := by
        rw [← map_mkPathN P ζ, integral_map (measurable_mkPathN P ζ).aemeasurable
          (measurable_outN P (measurable_tildeXN P φ hg) y).aestronglyMeasurable]
        unfold fluctMeanN fluctMapN
        rw [← integral_smul]
        congr 1
        funext v
        rw [smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
      set B3 := {ω : Fin (nstepsN P) → InN E P.B0 |
        S.γ * S.G * S.b3 / S.D < ‖outN P (stXN P φ) y ω - outN P (tildeXN P φ) y ω‖} with hB3
      set TK := Kout ∪ -Kout
      set TS := (V : Set E) ∩ Metric.closedBall 0 1
      set TT := ((⊤ : Submodule ℝ E) : Set E) ∩ Metric.closedBall 0 1
      have hsub : mkPathN P ζ ⁻¹' {ω | outN P (stXN P φ) y ω ∈ Bad} ⊆
          mkPathN P ζ ⁻¹' B3 ∪ (tailEvN' S φ y ζ TK (3 * P.D) ∪ tailEvN' S φ y ζ TS 1 ∪
            tailEvN' S φ y ζ TT 1) := by
        intro v hv
        by_contra hc
        simp only [Set.mem_union, not_or] at hc
        obtain ⟨h3, ⟨hK6, hS6⟩, hT6⟩ := hc
        apply hv
        have hlt : ∀ {T : Set E} {ρ : ℝ}, v ∉ tailEvN' S φ y ζ T ρ →
            supportFn T (fluctMapN P φ y ζ v - fluctMeanN P φ y ζ) < thr6' S T ρ := fun h => not_le.1 h
        have h4 : ‖P.γ • fluctMeanN P φ y ζ - ulaMeanN P φ y‖ ≤ S.γ * S.G * S.b4 / S.D := by
          rw [hγmΨ, S.gG_b4 hR]
          exact item4N_mean_le_sqrt φ hRc hF (zext P ζ) y hzr
        -- item 5 at the level `Λ`: the only use of the centre's level
        have h5 : ‖my - ulaMeanN P φ y‖ ≤ S.γ * S.G * (S.b5 + S.bbuAt Λ) / S.D := by
          rw [S.gG_b5_bbuAt hR Λ, norm_sub_rev]
          exact itemFiveN_at P hRc hF.dim hF.convex hF.lip hF.lower y hy
        exact stageGoodAt_of_bounds S hRc Λ hF.kout_ball V (u := ulaMeanN P φ y)
          (xt := outN P (tildeXN P φ) y (mkPathN P ζ v)) (mΨ := fluctMeanN P φ y ζ)
          h5 h4 (not_lt.1 h3)
          ((hlt hK6).le.trans (thrK_le' S hR hF'))
          ((mul_le_mul_of_nonneg_left (hlt hS6).le hD.le).trans (thrS_le' S hR V hSd))
          ((hlt hT6).le.trans (thrT_le' S hR hF.dim))
      have h0 : ∀ p ∈ Kout ∪ -Kout, ‖p‖ ≤ 3 * P.D := norm_le_of_mem_symm hMK
      have hK6 := tailEvN_le' S hR hF y ζ hz (T := TK) ⟨0, Or.inl hF.kout_zero⟩ (by positivity) h0
      have hS6 := tailEvN_le' S hR hF y ζ hz (T := TS) ⟨0, V.zero_mem, by simp⟩ one_pos
        (norm_le_one_of_mem_subspace_ball V)
      have hT6 := tailEvN_le' S hR hF y ζ hz (T := TT) ⟨0, Submodule.zero_mem _, by simp⟩ one_pos
        (norm_le_one_of_mem_subspace_ball ⊤)
      have h3b : μD (mkPathN P ζ ⁻¹' B3) ≤ c3 :=
        (Measure.le_map_apply (measurable_mkPathN P ζ).aemeasurable B3).trans
          (by rw [map_mkPathN P ζ]; exact h3m E φ ψs Kout hF' (zext P ζ) y)
      rw [← map_mkPathN P ζ, Measure.map_apply (measurable_mkPathN P ζ) hset]
      calc μD (mkPathN P ζ ⁻¹' {ω | outN P (stXN P φ) y ω ∈ Bad})
          ≤ μD (mkPathN P ζ ⁻¹' B3 ∪
              (tailEvN' S φ y ζ TK (3 * P.D) ∪ tailEvN' S φ y ζ TS 1 ∪ tailEvN' S φ y ζ TT 1)) :=
            measure_mono hsub
        _ ≤ μD (mkPathN P ζ ⁻¹' B3) + (μD (tailEvN' S φ y ζ TK (3 * P.D)) + μD (tailEvN' S φ y ζ TS 1) +
              μD (tailEvN' S φ y ζ TT 1)) :=
            (measure_union_le _ _).trans (add_le_add le_rfl
              ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)))
        _ ≤ c3 + (cn + cn + cn) := add_le_add h3b (add_le_add (add_le_add hK6 hS6) hT6)
        _ ≤ c3 + (cn + cn + cn) + Gb.indicator 1 ζ := le_self_add
    · -- off the noise event
      have h1 : Gb.indicator (1 : (Fin (nstepsN P) → ZetaN P.B0) → ℝ≥0∞) ζ = 1 := Set.indicator_of_mem hz 1
      rw [h1]
      exact prob_le_one.trans le_add_self
  have hnoise : zetaLaw P N Gb ≤ ENNReal.ofReal S.noiseFail :=
    noiseN_not_good_le P (stageN_B0_ge hRc) (stageN_burn_pos P hRc) hN
  have hδ := hR.δ'_pos
  have hi3 := item3Fail_nonneg S hR
  have hnf : 0 ≤ S.noiseFail := by unfold StageParams.noiseFail; positivity
  calc ∫⁻ ζ, (Measure.pi fun k : Fin (nstepsN P) => inLaw (E := E) P (zext P ζ) k)
        {ω | outN P (stXN P φ) y ω ∈ Bad} ∂(Measure.pi fun k : Fin (nstepsN P) => cnLaw P.B0 (shiftN^[4 * P.B0 * k] N))
      ≤ ∫⁻ ζ, (c3 + (cn + cn + cn) + Gb.indicator 1 ζ) ∂zetaLaw P N := lintegral_mono hpt
    _ = c3 + (cn + cn + cn) + zetaLaw P N Gb := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one hGbm]
    _ ≤ c3 + (cn + cn + cn) + ENNReal.ofReal S.noiseFail := add_le_add le_rfl hnoise
    _ = ENNReal.ofReal S.pst := by
        rw [hc3, hcn, ← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le,
          ← ENNReal.ofReal_add hi3 (by positivity), ← ENNReal.ofReal_add (by positivity) hnf]
        unfold StageParams.pst
        ring_nf

end

end BcoDim.Stage
