/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.TopHyps
public import BcoDim.PMain.TopPlays
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The final phase of the run by route PS at a point

The final phase `finalM (finalParRho Q ρ_f) Q` from the centre `R ξ`, `ξ` the loop's output, in the frame:

* `psFrame_grad_sq`, `psFrame_level_le`: on the count's frame, `‖∇J(x)‖² ≤ 2 J(x)` (a nonnegative `1`-smooth function),
  so `‖ξ - ū‖ ≤ C_ξ K` gives `J(ξ) ≤ J_ū + (2 J_ū)^{1/2} C_ξ K + C_ξ² K²/2 ≤ C_J K²` (`CJ_ge` of the count,
  `K ≥ 1`): the final phase's ball of radius `ρ_f ≥ R (0.02 + 4 C_J K²)^{1/2}` holds its comparator.
* `continuous_of_psFrame`: `J` is continuous (`|J y - J x| ≤ (‖∇J(x)‖ + 1/2) ‖y - x‖` near `x`).
* `final_fail_at`: from `ξ` with `J(ξ) ≤ c_out` (and `‖ξ - ū‖ ≤ C_ξ K`), the final phase lands above `0.46 G` in
  excess with probability at most `(1.06 c_out + 0.006675)/0.46` (Markov's inequality on its value).
* `final_bill_at`: its bill from `ξ` with `‖ξ - ū‖ ≤ C_ξ K` is at most `T (2.12 G J(ξ) + 0.01335 G)`.

Junk values: `0.46 G > 0`; `√(2 J_ū)` with `J_ū ≥ 0`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.PMain

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Main BcoDim.Persp BcoDim.PRun BcoDim.Stage

section Frame

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : PRun.PSParams} {J : E → ℝ} {gJ : E → E}
  {S : Set E} {ub xi0 : E}

/-- On the count's frame, `‖∇J(x)‖² ≤ 2 J(x)`. -/
theorem psFrame_grad_sq (hF : PSFrame C J gJ S ub xi0) (x : E) : ‖gJ x‖ ^ 2 ≤ 2 * J x := by
  have h := hF.upper x (x - gJ x)
  have h0 := hF.nonneg (x - gJ x)
  rw [show x - gJ x - x = -gJ x by abel, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg] at h
  linarith

/-- On the count's frame, `J(ξ) ≤ C_J K²` within `C_ξ K` of `ū`. -/
theorem psFrame_level_le (hV : C.Valid) (hF : PSFrame C J gJ S ub xi0) {ξ : E} (hξ : ‖ξ - ub‖ ≤ C.Cxi * C.K) :
    J ξ ≤ C.CJ * C.K ^ 2 := by
  have hK : 1 ≤ C.K := hV.K_ge
  have hJub0 := hV.Jub_nonneg
  have hCxi : 0 ≤ C.Cxi := by
    unfold PRun.PSParams.Cxi
    have := hV.cxi0_ge
    have := hV.vmax_nonneg
    have := hV.vmax_lt
    have := hV.Crun_nonneg
    have : 0 ≤ C.Cv := by linarith
    positivity
  have hg : ‖gJ ub‖ ≤ √(2 * C.Jub) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt ((psFrame_grad_sq hF ub).trans (by linarith [hF.Jub]))
  have hup := hF.upper ub ξ
  have hin : ⟪gJ ub, ξ - ub⟫ ≤ √(2 * C.Jub) * (C.Cxi * C.K) :=
    (real_inner_le_norm _ _).trans (mul_le_mul hg hξ (norm_nonneg _) (Real.sqrt_nonneg _))
  have hsq : ‖ξ - ub‖ ^ 2 ≤ (C.Cxi * C.K) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ 2
  have hCJ := hV.CJ_ge
  have hs0 := Real.sqrt_nonneg (2 * C.Jub)
  have hY := sq_nonneg C.Ymax
  have hK2 : C.K ≤ C.K ^ 2 := by nlinarith
  have h1 : C.Jub ≤ C.Jub * C.K ^ 2 := by nlinarith
  have h2 : √(2 * C.Jub) * (C.Cxi * C.K) ≤ √(2 * C.Jub) * C.Cxi * C.K ^ 2 := by
    have := mul_nonneg hs0 hCxi
    nlinarith
  have h3 : 1 / 2 * (C.Cxi * C.K) ^ 2 ≤ C.Cxi ^ 2 * C.K ^ 2 := by nlinarith [sq_nonneg (C.Cxi * C.K)]
  have h4 : (C.Jub + √(2 * C.Jub) * C.Cxi + C.Cxi ^ 2) * C.K ^ 2 ≤ C.CJ * C.K ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := mul_nonneg hs0 hCxi
    nlinarith
  nlinarith [hF.Jub]

/-- `J` is continuous on the count's frame. -/
theorem continuous_of_psFrame (hF : PSFrame C J gJ S ub xi0) : Continuous J := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine continuousAt_of_locally_lipschitz zero_lt_one (‖gJ x‖ + 1 / 2) fun y hy => ?_
  rw [Real.dist_eq, dist_eq_norm] at *
  have hup := hF.upper x y
  have hlo := hF.lower x y
  have hc := abs_real_inner_le_norm (gJ x) (y - x)
  have hn := norm_nonneg (y - x)
  rw [abs_le] at hc ⊢
  have hsq : ‖y - x‖ ^ 2 ≤ ‖y - x‖ := by nlinarith
  constructor <;> nlinarith

end Frame

attribute [local instance] Count.inhabE

/-- The final phase of the point. -/
noncomputable def PSPoint.Fm (P : PSPoint) : Machine (Euc P.n) (Euc P.n) (Euc P.n) :=
  finalM (finalParRho P.Q P.rhoF) P.Q

/-- `Φ(R ξ) - f⋆ = G J(ξ)`. -/
theorem freeEnergy_eq_JS (S : StageParams) (hG : 0 < S.G) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (φ : E → ℝ) (ψs : ℝ) (ξ : E) :
    freeEnergy (smoothed φ S.s) S.ν S.γ (S.R • ξ) - ψs = S.G * JS S φ ψs ξ := by
  unfold JS
  field_simp

/-- **The final phase's failure at `0.46 G`** from `ξ` with `J(ξ) ≤ c_out` and `J(ξ) ≤ C_J K²`. -/
theorem final_fail_at (P : PSPoint) (hV : P.Valid) {f : Euc P.n → ℝ} (hf : f ∈ LossB P.n) {xo : Euc P.n}
    (hxo : f xo = minB f) {fr : LinkFrame P.n} {k : Anchor.LGConst} {h : ℝ} (hok : LinkFrameOK k h fr) {ξ : Euc P.n}
    (hout : JS P.stage (frameLoss f fr) (f xo) ξ ≤ P.count.cout)
    (hlev : JS P.stage (frameLoss f fr) (f xo) ξ ≤ P.count.CJ * P.count.K ^ 2) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    P.Fm.olawN N (frameLoss f fr) (P.stage.R • ξ) (framePt fr ⁻¹' {y | 23 / 50 * P.G < excess f y}) ≤
      ENNReal.ofReal P.topPFin := by
  have hRc := hV.stage_reg.toRegimeCore
  have hG : 0 < P.G := hV.stage_G ▸ hRc.pos_G
  have hJ0 : 0 ≤ JS P.stage (frameLoss f fr) (f xo) ξ :=
    jS_nonneg P.stage hRc (smoothPhiAt_point P hV hf hxo hok) ξ
  have he := freeEnergy_eq_JS P.stage hRc.pos_G (frameLoss f fr) (f xo) ξ
  rw [hV.stage_G] at he
  have hc : freeEnergy (smoothed (frameLoss f fr) P.Q.s) P.Q.ν P.Q.γ (P.stage.R • ξ) - f xo ≤ P.Lam * P.Q.G := by
    show _ ≤ P.count.CJ * P.count.K ^ 2 * P.stage.G
    rw [he, hV.stage_G]
    nlinarith
  have hval := final_value_rho hRc (by rw [finrank_euclideanSpace_fin]; exact hV.stage_n.symm)
    (frameLoss_convex hf) (frameLoss_finalL P hV hf hok) (frameLoss_ge hf hxo) hV.rhoF_pos hV.rhoF_ge hc hN
  have hφ : Measurable (frameLoss f fr) :=
    (show Continuous fun z => ext f (fr.1 + fr.2.1 z) from
      (LossB.ext_lipschitz hf).continuous.comp (continuous_const.add fr.2.1.continuous)).measurable
  have hgm : Measurable fun w => ENNReal.ofReal (frameLoss f fr w - f xo) :=
    ENNReal.measurable_ofReal.comp (hφ.sub_const _)
  have hε : ENNReal.ofReal (23 / 50 * P.G) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hsub : framePt fr ⁻¹' {y | 23 / 50 * P.G < excess f y} ⊆
      {w | ENNReal.ofReal (23 / 50 * P.G) ≤ ENNReal.ofReal (frameLoss f fr w - f xo)} := by
    intro w hw
    have h1 := excess_le_ext (f := f) (framePt fr w)
    have hw' : 23 / 50 * P.G < excess f (framePt fr w) := hw
    refine ENNReal.ofReal_le_ofReal ?_
    show 23 / 50 * P.G ≤ ext f (fr.1 + fr.2.1 w) - f xo
    rw [hxo]
    exact (lt_of_lt_of_le hw' h1).le
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hgm.aemeasurable hε ENNReal.ofReal_ne_top).trans ?_)
  have hval' : ∫⁻ w, ENNReal.ofReal (frameLoss f fr w - f xo) ∂(P.Fm.olawN N (frameLoss f fr) (P.stage.R • ξ)) ≤
      ENNReal.ofReal ((1.06 * P.count.cout + 0.006675) * P.G) := by
    refine hval.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [he]
    show 1.06 * (P.G * _) + 0.006675 * P.stage.G ≤ _
    rw [hV.stage_G]
    nlinarith
  calc (∫⁻ w, ENNReal.ofReal (frameLoss f fr w - f xo) ∂(P.Fm.olawN N (frameLoss f fr) (P.stage.R • ξ))) /
        ENNReal.ofReal (23 / 50 * P.G)
      ≤ ENNReal.ofReal ((1.06 * P.count.cout + 0.006675) * P.G) / ENNReal.ofReal (23 / 50 * P.G) :=
        ENNReal.div_le_div_right hval' _
    _ = ENNReal.ofReal P.topPFin := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        unfold PSPoint.topPFin
        field_simp
        ring

/-- **The final phase's bill** from `ξ` with `J(ξ) ≤ C_J K²`: at most `T (2.12 G J(ξ) + 0.01335 G)`. -/
theorem final_bill_at (P : PSPoint) (hV : P.Valid) {f : Euc P.n → ℝ} (hf : f ∈ LossB P.n) {xo : Euc P.n}
    (hxo : f xo = minB f) {fr : LinkFrame P.n} {k : Anchor.LGConst} {h : ℝ} (hok : LinkFrameOK k h fr) {ξ : Euc P.n}
    (hlev : JS P.stage (frameLoss f fr) (f xo) ξ ≤ P.count.CJ * P.count.K ^ 2) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    P.Fm.ecostN N (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (P.stage.R • ξ) ≤
      ENNReal.ofReal (finalT P.Q * (2.12 * (P.G * JS P.stage (frameLoss f fr) (f xo) ξ) + 0.01335 * P.G)) := by
  have hRc := hV.stage_reg.toRegimeCore
  have he := freeEnergy_eq_JS P.stage hRc.pos_G (frameLoss f fr) (f xo) ξ
  have hJ0 : 0 ≤ JS P.stage (frameLoss f fr) (f xo) ξ :=
    jS_nonneg P.stage hRc (smoothPhiAt_point P hV hf hxo hok) ξ
  have hG := hRc.pos_G
  have hc : freeEnergy (smoothed (frameLoss f fr) P.Q.s) P.Q.ν P.Q.γ (P.stage.R • ξ) - f xo ≤ P.Lam * P.Q.G := by
    show _ ≤ P.count.CJ * P.count.K ^ 2 * P.stage.G
    rw [he]
    nlinarith
  have hb := final_bill_lin_rho hRc (by rw [finrank_euclideanSpace_fin]; exact hV.stage_n.symm)
    (frameLoss_convex hf) (frameLoss_finalL P hV hf hok) (frameLoss_ge hf hxo) hV.rhoF_pos hV.rhoF_ge hc hN
  refine hb.trans (le_of_eq ?_)
  rw [he]
  show ENNReal.ofReal (finalT P.Q * (2.12 * (P.stage.G * _) + 0.01335 * P.stage.G)) = _
  rw [hV.stage_G]

end BcoDim.PMain
