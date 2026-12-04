/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Lift.Items
public import BcoDim.Stage.Lift.GoodBounds
public import BcoDim.Stage.Spec.Item3Mom

@[expose] public section

/-!
# The calibrated stage at (R'): `LemmaStage'` from item 3 at the moment `p`

The assembly of `stage_goodN` at the shares of the shares lemma. At fixed coins and noise `ζ` in the noise event,
the output fails `StageGood'` only if item 3 fails (probability `item3Fail`, the hypothesis `Item3MomSpec`) or one of
the three tail events of item 6 at the confidence `δ'` occurs (`tailEvN_le'`): items 4 and 5 hold at every such `ζ`
(`item4N_mean_le_sqrt`, `itemFiveN`), and `stageGood'_of_bounds` concludes. The noise event fails with Chebyshev's
probability `p_ζ = 180/(B₀ b) + 20 B₀/b` (`noiseN_not_good_le`). The failures add up to
`p_st = item3Fail + 3δ' + p_ζ` (`stage_goodN'`). With the bound of the plays and the cost of the stage, which carry
no share, `lemmaStage'_of_item3 : (∀ S, S.Regime' → Item3MomSpec S) → LemmaStage'`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine BcoDim.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The good event (S3) is closed in the output at every pair of shares. -/
theorem isClosed_stageGood_at (P : OctParams) (bF bS : ℝ) (Kout : Set E) (my : E) (V : Submodule ℝ E) :
    IsClosed {xbar : E | StageGood P bF bS Kout my V xbar} := by
  unfold StageGood
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_le continuous_norm continuous_const))

omit [MeasurableSpace E] [BorelSpace E] in
/-- The good event at (R') is closed in the output. -/
theorem isClosed_stageGood' (S : StageParams) (Kout : Set E) (my : E) (V : Submodule ℝ E) :
    IsClosed {xbar | StageGood' S Kout my V xbar} := by
  have h1 := isClosed_stageGood_at S.toOctParams S.bF S.bS Kout my V
  have h2 : IsClosed {xbar : E | ‖S.γ⁻¹ • (my - xbar)‖ ≤ S.eNorm} :=
    isClosed_le (continuous_norm.comp (continuous_const.smul (continuous_const.sub continuous_id)))
      continuous_const
  exact h1.inter h2

/-- `0 ≤ item3Fail` in the regime. -/
theorem item3Fail_nonneg (S : StageParams) (hR : S.Regime') : 0 ≤ S.item3Fail := by
  have hΛ := hR.Λq_pos
  have hc3 := hR.c3_pos
  have hγ := S.γ_pos hR
  have hD := S.D_pos hR
  have hG := hR.pos_G
  unfold StageParams.item3Fail StageParams.b3 StageParams.b4 StageParams.unitInv StageParams.m3
  positivity

/-- The field `good` of `StageSpec'` for `stageN S`, from item 3 at the moment `p`. -/
theorem stage_goodN' (S : StageParams) (φ : E → ℝ) {ψs : ℝ} {Kout : Set E} (hR : S.Regime')
    (h3m : Item3MomSpec S) (hF' : StageFrame' S φ ψs Kout) {N : NoiseSeq} (hN : N ∈ noiseN3) (y : E)
    (V : Submodule ℝ E) (hSd : Module.finrank ℝ V ≤ S.dS)
    (hy : freeEnergy (smoothed φ S.s) S.ν S.γ y - ψs ≤ 4 * S.G) :
    (stageN S.toOctParams).olawN N φ y
      {xbar | ¬ StageGood' S Kout (gibbsMean (smoothed φ S.s) S.ν S.γ y) V xbar} ≤ ENNReal.ofReal S.pst := by
  set P := S.toOctParams with hP
  have hRc : RegimeCore P := hR.toRegimeCore
  have hF : StageFrame P φ ψs Kout := hF'.toFrame hR
  have hS := stepHyp_of_regime P hRc hF
  have hg := continuous_steinGrad_of_stepHyp P φ hS
  have hφm : Measurable φ := (continuous_of_lip hF.lip).measurable
  have hγ := stage_γ_pos hRc
  have hD := stage_D_pos P hRc
  set my := gibbsMean (smoothed φ P.s) P.ν P.γ y with hmy
  set Bad := {xbar : E | ¬ StageGood' S Kout my V xbar} with hBad
  have hA : MeasurableSet Bad := (isClosed_stageGood' S Kout my V).measurableSet.compl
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
        have h5 : ‖my - ulaMeanN P φ y‖ ≤ S.γ * S.G * (S.b5 + S.bbu) / S.D := by
          rw [S.gG_b5_bbu hR, norm_sub_rev]
          exact itemFiveN P hRc hF.dim hF.convex hF.lip hF.lower y hy
        exact stageGood'_of_bounds S hRc hR.norm_le hF.kout_ball V (u := ulaMeanN P φ y)
          (xt := outN P (tildeXN P φ) y (mkPathN P ζ v)) (mΨ := fluctMeanN P φ y ζ)
          (norm_gibbsMean_le P hRc hF y hy) h5 h4 (not_lt.1 h3)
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

/-- The stage at (R') from item 3 at the moment `p`: `stageN` serves every frame of (R') under every noise of the
class (N3), with the shares and the failure `p_st` of the shares lemma. -/
theorem lemmaStage'_of_item3 (h3m : ∀ S : StageParams, S.Regime' → Item3MomSpec S) : LemmaStage' := by
  intro E _ _ _ _ _ S hR
  exact ⟨stageN S.toOctParams, fun φ ψs Kout hF => ⟨stageN_bound_le S.toOctParams,
    fun N hN y V hV hy => stage_goodN' S φ hR (h3m S hR) hF hN y V hV hy,
    fun N hN y w => stageN_ecostN_le hR.toRegimeCore (hF.toFrame hR) hN y w⟩⟩

end

end BcoDim.Stage.N3
