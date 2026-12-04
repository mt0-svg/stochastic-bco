/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.N3.Item5
public import BcoDim.Stage.N3.Fluct
public import BcoDim.Stage.N3.NoiseEv

@[expose] public section

/-!
# The calibrated stage serves every stage frame: `LemmaStageN`

At fixed coins and noise `ζ` (`olawN_stageN_apply`), the stage runs on the image of the standard Gaussian of
`DirSp` (`map_mkPathN`). For `ζ` in the noise event, the output fails `StageGood` only if item 3 fails (probability
`(R/D)²/(64K)`, `item3N_le`) or one of the three tail events of item 6 occurs (probability `n⁻²` each,
`tailEvN_le`): items 4 and 5 hold at every such `ζ` (`item4N_mean_le`, `item5N_le`), and `stageGood_of_bounds`
concludes. The noise event fails with probability `(R/D)²/(128K)` (`noiseN_fail_le`), and the shares add up to
`(R/D)²/(32K)` (`stage_goodN`). With the bound of the plays and the cost of the stage, `lemmaStageN : LemmaStageN`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine BcoDim.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

section Good

variable (P : OctParams) (φ : E → ℝ)

/-- The centring of item 6 at the coins and noise `ζ`: `m_Ψ = E_v Ψ`. -/
def fluctMeanN (y : E) (ζ : Fin (nstepsN P) → ZetaN P.B0) : E :=
  ∫ v, fluctMapN P φ y ζ v ∂stdGaussian (DirSp (nstepsN P) (P.B0 + 1) E)

/-- The tail event of item 6 for `T` at the coins and noise `ζ`. -/
def tailEvN (y : E) (ζ : Fin (nstepsN P) → ZetaN P.B0) (T : Set E) (ρ : ℝ) :
    Set (DirSp (nstepsN P) (P.B0 + 1) E) :=
  {v | thr6 P T ρ ≤ supportFn T (fluctMapN P φ y ζ v - fluctMeanN P φ y ζ)}

/-- Item 6: at coins and noise in the noise event, each tail event has probability at most `n⁻²`. -/
theorem tailEvN_le {ψs : ℝ} {Kout : Set E} (hR : RegimeCore P) (hF : StageFrame P φ ψs Kout) (y : E)
    (ζ : Fin (nstepsN P) → ZetaN P.B0) (hz : NoiseGoodN P ζ) {T : Set E} (hT : T.Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    (hM : ∀ p ∈ T, ‖p‖ ≤ ρ) :
    stdGaussian (DirSp (nstepsN P) (P.B0 + 1) E) (tailEvN P φ y ζ T ρ) ≤ ENNReal.ofReal (((P.n : ℝ) ^ 2)⁻¹) := by
  have hS := stepHyp_of_regime P hR hF
  have hγ := stage_γ_pos hR
  have hL0 := stage_L0_pos P hR
  have htail := fluctN_tail P φ hS hγ y ζ (lipZN_le_L0 P hR ζ hz.1) hT hM
    (t := ρ * P.L0 * √(2 * Real.log ((P.n : ℝ) ^ 2))) (by positivity)
  rw [tail_exp_eq P hR hρ] at htail
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal htail

/-- The field `good` of `StageSpecN` for `stageN P`. -/
theorem stage_goodN {ψs : ℝ} {Kout : Set E} (hR : Regime P) (hF : StageFrame P φ ψs Kout) {N : NoiseSeq}
    (hN : N ∈ noiseN3) (y : E) (S : Submodule ℝ E) (hSd : Module.finrank ℝ S ≤ P.K + 1)
    (hy : freeEnergy (smoothed φ P.s) P.ν P.γ y - ψs ≤ 4 * P.G) :
    (stageN P).olawN N φ y {xbar | ¬ StageGood P 0.0085 0.001 Kout (gibbsMean (smoothed φ P.s) P.ν P.γ y) S xbar} ≤
      ENNReal.ofReal ((P.R / P.D) ^ 2 / (32 * P.K)) := by
  have hS := stepHyp_of_regime P hR hF
  have hg := continuous_steinGrad_of_stepHyp P φ hS
  have hφm : Measurable φ := (continuous_of_lip hF.lip).measurable
  have hγ := stage_γ_pos hR.core
  have hD := stage_D_pos P hR
  have hK := stage_K_pos P hR
  set my := gibbsMean (smoothed φ P.s) P.ν P.γ y with hmy
  set Bad := {xbar : E | ¬ StageGood P 0.0085 0.001 Kout my S xbar} with hBad
  have hA : MeasurableSet Bad := (isClosed_stageGood P Kout my S).measurableSet.compl
  rw [olawN_stageN_apply hφm N y hA]
  set c3 := ENNReal.ofReal ((P.R / P.D) ^ 2 / (64 * P.K)) with hc3
  set cn := ENNReal.ofReal (((P.n : ℝ) ^ 2)⁻¹) with hcn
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
        P.γ * P.G / (4000 * P.D) < ‖outN P (stXN P φ) y ω - outN P (tildeXN P φ) y ω‖} with hB3
      set TK := Kout ∪ -Kout
      set TS := (S : Set E) ∩ Metric.closedBall 0 1
      set TT := ((⊤ : Submodule ℝ E) : Set E) ∩ Metric.closedBall 0 1
      have hsub : mkPathN P ζ ⁻¹' {ω | outN P (stXN P φ) y ω ∈ Bad} ⊆
          mkPathN P ζ ⁻¹' B3 ∪ (tailEvN P φ y ζ TK (3 * P.D) ∪ tailEvN P φ y ζ TS 1 ∪ tailEvN P φ y ζ TT 1) := by
        intro v hv
        by_contra hc
        simp only [Set.mem_union, not_or] at hc
        obtain ⟨h3, ⟨hK6, hS6⟩, hT6⟩ := hc
        apply hv
        have hlt : ∀ {T : Set E} {ρ : ℝ}, v ∉ tailEvN P φ y ζ T ρ →
            supportFn T (fluctMapN P φ y ζ v - fluctMeanN P φ y ζ) < thr6 P T ρ := fun h => not_le.1 h
        have h4 : ‖P.γ • fluctMeanN P φ y ζ - ulaMeanN P φ y‖ ≤ P.γ * P.G / (4000 * P.D) := by
          rw [hγmΨ]
          exact item4N_mean_le P φ hR hF (zext P ζ) y hzr
        exact stageGood_of_bounds P hR hF.kout_ball S (u := ulaMeanN P φ y)
          (xt := outN P (tildeXN P φ) y (mkPathN P ζ v)) (mΨ := fluctMeanN P φ y ζ)
          (norm_gibbsMean_le P hR hF y hy) (item5N_le P φ hR hF y hy) h4 (not_lt.1 h3)
          ((hlt hK6).le.trans (thrK_le P hR hF))
          ((mul_le_mul_of_nonneg_left (hlt hS6).le hD.le).trans (thrS_le P hR S hSd))
          ((mul_le_mul_of_nonneg_left (hlt hT6).le hγ.le).trans (thrT_le P hR hF.dim))
      have h0 : ∀ p ∈ Kout ∪ -Kout, ‖p‖ ≤ 3 * P.D := norm_le_of_mem_symm hMK
      have hK6 := tailEvN_le P φ hR hF y ζ hz (T := TK) ⟨0, Or.inl hF.kout_zero⟩ (by positivity) h0
      have hS6 := tailEvN_le P φ hR hF y ζ hz (T := TS) ⟨0, S.zero_mem, by simp⟩ one_pos
        (norm_le_one_of_mem_subspace_ball S)
      have hT6 := tailEvN_le P φ hR hF y ζ hz (T := TT) ⟨0, Submodule.zero_mem _, by simp⟩ one_pos
        (norm_le_one_of_mem_subspace_ball ⊤)
      have h3b : μD (mkPathN P ζ ⁻¹' B3) ≤ c3 :=
        (Measure.le_map_apply (measurable_mkPathN P ζ).aemeasurable B3).trans
          (by rw [map_mkPathN P ζ]; exact item3N_le P φ hR hF (zext P ζ) y)
      rw [← map_mkPathN P ζ, Measure.map_apply (measurable_mkPathN P ζ) hset]
      calc μD (mkPathN P ζ ⁻¹' {ω | outN P (stXN P φ) y ω ∈ Bad})
          ≤ μD (mkPathN P ζ ⁻¹' B3 ∪
              (tailEvN P φ y ζ TK (3 * P.D) ∪ tailEvN P φ y ζ TS 1 ∪ tailEvN P φ y ζ TT 1)) := measure_mono hsub
        _ ≤ μD (mkPathN P ζ ⁻¹' B3) + (μD (tailEvN P φ y ζ TK (3 * P.D)) + μD (tailEvN P φ y ζ TS 1) +
              μD (tailEvN P φ y ζ TT 1)) :=
            (measure_union_le _ _).trans (add_le_add le_rfl
              ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)))
        _ ≤ c3 + (cn + cn + cn) := add_le_add h3b (add_le_add (add_le_add hK6 hS6) hT6)
        _ ≤ c3 + (cn + cn + cn) + Gb.indicator 1 ζ := le_self_add
    · -- off the noise event
      have h1 : Gb.indicator (1 : (Fin (nstepsN P) → ZetaN P.B0) → ℝ≥0∞) ζ = 1 := Set.indicator_of_mem hz 1
      rw [h1]
      exact prob_le_one.trans le_add_self
  calc ∫⁻ ζ, (Measure.pi fun k : Fin (nstepsN P) => inLaw (E := E) P (zext P ζ) k)
        {ω | outN P (stXN P φ) y ω ∈ Bad} ∂(Measure.pi fun k : Fin (nstepsN P) => cnLaw P.B0 (shiftN^[4 * P.B0 * k] N))
      ≤ ∫⁻ ζ, (c3 + (cn + cn + cn) + Gb.indicator 1 ζ) ∂zetaLaw P N := lintegral_mono hpt
    _ = c3 + (cn + cn + cn) + zetaLaw P N Gb := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one hGbm]
    _ ≤ c3 + (cn + cn + cn) + ENNReal.ofReal ((P.R / P.D) ^ 2 / (128 * P.K)) :=
        add_le_add le_rfl (noiseN_fail_le P hR hN)
    _ = ENNReal.ofReal ((P.R / P.D) ^ 2 / (64 * P.K) + (((P.n : ℝ) ^ 2)⁻¹ + ((P.n : ℝ) ^ 2)⁻¹ +
          ((P.n : ℝ) ^ 2)⁻¹) + (P.R / P.D) ^ 2 / (128 * P.K)) := by
        rw [hc3, hcn, ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add]
        all_goals positivity
    _ ≤ ENNReal.ofReal ((P.R / P.D) ^ 2 / (32 * P.K)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : (P.R / P.D) ^ 2 / (64 * P.K) + (P.R / P.D) ^ 2 / (128 * P.K) + (P.R / P.D) ^ 2 / (128 * P.K) =
            (P.R / P.D) ^ 2 / (32 * P.K) := by ring
        linarith [tails_const_le P hR]

end Good

/-- Link 3 in the class (N3): in the regime (R), the calibrated stage `stageN P` serves every stage frame under every
noise of the class, with failure probability `(R/D)²/(32K)`. -/
theorem lemmaStageN : LemmaStageN := by
  intro E _ _ _ _ _ P hR
  exact ⟨stageN P, fun φ ψs Kout hF => ⟨stageN_bound_le P,
    fun N hN y S hS hy => stage_goodN P φ hR hF hN y S hS hy, fun N hN y w => stageN_ecostN_le hR hF hN y w⟩⟩

end

end BcoDim.Stage.N3
