/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Spec.Lift
public import BcoDim.Count.Spec.Run

@[expose] public section

/-!
# The stage's hypothesis of the run from the stage lemma

The run reads a stage as a machine whose output is the gradient estimate `ĝ`; the stage lemma's machine outputs the
point `x̄`, with `ĝ = -x̄/γ`. Composed with this map (`stageGrad`), the stage meets the run's hypothesis `StageHyp` when
the run's `Φ` is the free energy of the smoothed loss and its gradient is `-m_y/γ` (`m_y` the Gibbs mean at `y`):
then `ĝ - ∇Φ(y) = (m_y - x̄)/γ` is the stage's error `e`, and the stage's good event gives the run's `StageOK`
(`stageOK_of_good`):
* (S3) on a span of dimension at most `5 ≤ d_S`;
* on the far body: `|⟪e, v - o⟫| ≤ |⟪e, v⟫| + |⟪e, o⟫| ≤ 2 b_F G` for `v` of the cut set and `o`, both in `K_out`, and
  `⟪e, u⟫ ≤ b_F G` for `u ∈ K_out`;
* `‖e‖ ≤ e_N`, and `‖ĝ‖ = ‖x̄‖/γ ≤ 12 R/γ ≤ a_max`.
The centres where the run asks it, `Φ(y) - f⋆ ≤ 2 E_max G`, are among the stage lemma's, `Φ(y) - f⋆ ≤ 4 G`, when
`E_max ≤ 2` (`stageHyp_of_spec`). The output map is a linear homeomorphism, so the law of `ĝ` is the image of the law
of `x̄` on every set, measurable or not.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Main

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

attribute [local instance] Run.inhab

/-- The map from the stage's point to the gradient estimate, `x̄ ↦ -x̄/γ`. -/
noncomputable def stageGradMap (γ : ℝ) (x : E) : E := (-γ⁻¹) • x

theorem measurable_stageGradMap (γ : ℝ) : Measurable (stageGradMap (E := E) γ) :=
  (continuous_const_smul _).measurable

/-- The stage read as a gradient estimate: the stage lemma's machine followed by `x̄ ↦ -x̄/γ`. -/
noncomputable def stageGrad (γ : ℝ) (St : Machine E E E) : Machine E E E :=
  Machine.andThen St (Machine.pure (X := E) (stageGradMap γ) (measurable_stageGradMap γ))

/-- The output law of `stageGrad` is the image of the stage's, on every set. -/
theorem olawN_stageGrad_apply {γ : ℝ} (hγ : γ ≠ 0) (St : Machine E E E) {N : NoiseSeq} {φ : E → ℝ}
    (hφ : Measurable φ) (y : E) (T : Set E) :
    (stageGrad γ St).olawN N φ y T = St.olawN N φ y (stageGradMap γ ⁻¹' T) := by
  have hne : (-γ⁻¹ : ℝ) ≠ 0 := neg_ne_zero.2 (inv_ne_zero hγ)
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero (-γ⁻¹) hne).toMeasurableEquiv
  have he : (e : E → E) = stageGradMap γ := rfl
  have hmap : (stageGrad γ St).olawN N φ y = (St.olawN N φ y).map e := by
    ext A hA
    rw [stageGrad, Machine.olawN_andThen_pure hφ St (measurable_stageGradMap γ) y hA,
      Measure.map_apply e.measurable hA, he]
  rw [hmap, e.map_apply, he]

/-- The stage's good event gives the run's `StageOK` at `ĝ = -x̄/γ`. -/
theorem stageOK_of_good {S : StageParams} {C : CountParams} {φ M : E → ℝ} {grad : E → E} {o u y xbar : E}
    {Kout : Set E} {V : Submodule ℝ E} (hγ : 0 < S.γ)
    (hgrad : grad y = (-S.γ⁻¹) • gibbsMean (smoothed φ S.s) S.ν S.γ y)
    (hKo : o ∈ Kout) (hKu : u ∈ Kout) (hKcut : ∀ v, M v ≤ M o + C.b0 → ‖v - o‖ ≤ C.R → v ∈ Kout)
    (hD : S.D = C.D) (hG : S.G = C.G) (hbF : S.bF = C.bF) (hbS : S.bS = C.bS) (heN : S.eNorm = C.eN)
    (hamax : 12 * S.R / S.γ ≤ C.amax)
    (hgood : StageGood' S Kout (gibbsMean (smoothed φ S.s) S.ν S.γ y) V xbar) :
    StageOK C grad M o u V y (stageGradMap S.γ xbar) := by
  obtain ⟨⟨hK, hS3, hx⟩, heNorm⟩ := hgood
  set my := gibbsMean (smoothed φ S.s) S.ν S.γ y
  have he : stageGradMap S.γ xbar - grad y = S.γ⁻¹ • (my - xbar) := by
    rw [hgrad, stageGradMap, smul_sub, neg_smul, neg_smul]
    abel
  unfold StageOK
  rw [← hD, ← hG, ← hbF, ← hbS, ← heN]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [he]; exact hS3
  · intro v hv hvo
    rw [he, inner_sub_right]
    have h1 := hK v (hKcut v hv hvo)
    have h2 := hK o hKo
    calc |⟪S.γ⁻¹ • (my - xbar), v⟫ - ⟪S.γ⁻¹ • (my - xbar), o⟫|
        ≤ |⟪S.γ⁻¹ • (my - xbar), v⟫| + |⟪S.γ⁻¹ • (my - xbar), o⟫| := abs_sub _ _
      _ ≤ 2 * S.bF * S.G := by linarith
  · rw [he]; exact (le_abs_self _).trans (hK u hKu)
  · rw [he]; exact heNorm
  · have hn : ‖stageGradMap S.γ xbar‖ = S.γ⁻¹ * ‖xbar‖ := by
      rw [stageGradMap, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg hγ.le]
    rw [hn]
    calc S.γ⁻¹ * ‖xbar‖ ≤ S.γ⁻¹ * (12 * S.R) := mul_le_mul_of_nonneg_left hx (inv_nonneg.2 hγ.le)
      _ = 12 * S.R / S.γ := by ring
      _ ≤ C.amax := hamax

/-- **The stage's hypothesis of the run**, from the stage lemma's conclusion at the far body `K_out` holding `o`, `u`
and the cut set, with the run's `Φ` the free energy and its gradient `-m_y/γ`. -/
theorem stageHyp_of_spec {S : StageParams} {C : CountParams} {φ Φ M : E → ℝ} {grad : E → E} {fs : ℝ} {o u : E}
    {Kout : Set E} {St : Machine E E E} (hS : StageSpec' S φ fs Kout St) (hφ : Measurable φ) (hγ : 0 < S.γ)
    (hΦ : ∀ y, Φ y = freeEnergy (smoothed φ S.s) S.ν S.γ y)
    (hgrad : ∀ y, grad y = (-S.γ⁻¹) • gibbsMean (smoothed φ S.s) S.ν S.γ y)
    (hKo : o ∈ Kout) (hKu : u ∈ Kout) (hKcut : ∀ v, M v ≤ M o + C.b0 → ‖v - o‖ ≤ C.R → v ∈ Kout)
    (hD : S.D = C.D) (hG : S.G = C.G) (hbF : S.bF = C.bF) (hbS : S.bS = C.bS) (heN : S.eNorm = C.eN)
    (hpst : S.pst = C.pst) (hdS : 5 ≤ S.dS) (hE : 2 * C.Emax * C.G ≤ 4 * S.G)
    (hamax : 12 * S.R / S.γ ≤ C.amax) :
    StageHyp C φ Φ fs grad M o u (stageGrad S.γ St) := by
  intro N hN y V hV hy
  rw [olawN_stageGrad_apply hγ.ne' St hφ y]
  have hy' : freeEnergy (smoothed φ S.s) S.ν S.γ y - fs ≤ 4 * S.G := by
    rw [← hΦ]; linarith
  refine le_trans (measure_mono ?_) (hpst ▸ hS.good N hN y V (hV.trans hdS) hy')
  intro xbar hx hgood
  exact hx (stageOK_of_good hγ (hgrad y) hKo hKu hKcut hD hG hbF hbS heN hamax hgood)

end BcoDim.Main
