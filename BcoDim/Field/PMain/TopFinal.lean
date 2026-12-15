/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.TopFinal
public import BcoDim.Field.PMain.TopHyps
public import BcoDim.Field.PRun.Final

@[expose] public section

/-!
# The final phase of the point against a random loss

The field form of `final_fail_at` and `final_bill_at` (BcoDim/PMain/TopFinal.lean; the final machine `PSPoint.Fm`
and `freeEnergy_eq_JS` are reused): against the frame oracle `frameOracle RL fr`, centred at the frame loss of the mean
(proxy `1/4 ≤ 1`), the final phase from `ξ` with `J(ξ) ≤ c_out` fails at `0.46 G` with probability at most
`topPFin` (`final_fail_atF`), and bills at most `T (2.12 G J(ξ) + 0.01335 G)` (`final_bill_atF`).
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.PMain

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Main BcoDim.Persp BcoDim.PRun BcoDim.Stage

lemma frameOracle_centred_one {n : ℕ} (RL : RandLoss n) (fr : LinkFrame n) :
    (frameOracle RL fr).Centred (frameLoss RL.mean fr) 1 :=
  (frameOracle_centred RL fr).mono (by rw [one_div]; exact inv_le_one_of_one_le₀ (by norm_num))

/-- **The final phase's failure at `0.46 G` against a random loss** from `ξ` with `J(ξ) ≤ c_out` and `J(ξ) ≤ C_J K²`. -/
theorem final_fail_atF (P : PSPoint) (hV : P.Valid) (RL : RandLoss P.n) {xo : Euc P.n}
    (hxo : RL.mean xo = minB RL.mean) {fr : LinkFrame P.n} {k : Anchor.LGConst} {h : ℝ} (hok : LinkFrameOK k h fr) {ξ : Euc P.n}
    (hout : JS P.stage (frameLoss RL.mean fr) (RL.mean xo) ξ ≤ P.count.cout)
    (hlev : JS P.stage (frameLoss RL.mean fr) (RL.mean xo) ξ ≤ P.count.CJ * P.count.K ^ 2) :
    P.Fm.olawF (frameOracle RL fr) (P.stage.R • ξ) (framePt fr ⁻¹' {y | 23 / 50 * P.G < excess RL.mean y}) ≤
      ENNReal.ofReal P.topPFin := by
  set f := RL.mean with hfdef
  have hf : f ∈ LossB P.n := RL.mean_mem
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
  have hval := final_value_rhoF hRc (by rw [finrank_euclideanSpace_fin]; exact hV.stage_n.symm)
    (frameLoss_convex hf) (frameLoss_finalL P hV hf hok) (frameLoss_ge hf hxo) hV.rhoF_pos hV.rhoF_ge hc (frameOracle_centred_one RL fr)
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
  have hval' : ∫⁻ w, ENNReal.ofReal (frameLoss f fr w - f xo) ∂(P.Fm.olawF (frameOracle RL fr) (P.stage.R • ξ)) ≤
      ENNReal.ofReal ((1.06 * P.count.cout + 0.006675) * P.G) := by
    refine hval.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [he]
    show 1.06 * (P.G * _) + 0.006675 * P.stage.G ≤ _
    rw [hV.stage_G]
    nlinarith
  calc (∫⁻ w, ENNReal.ofReal (frameLoss f fr w - f xo) ∂(P.Fm.olawF (frameOracle RL fr) (P.stage.R • ξ))) /
        ENNReal.ofReal (23 / 50 * P.G)
      ≤ ENNReal.ofReal ((1.06 * P.count.cout + 0.006675) * P.G) / ENNReal.ofReal (23 / 50 * P.G) :=
        ENNReal.div_le_div_right hval' _
    _ = ENNReal.ofReal P.topPFin := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        unfold PSPoint.topPFin
        field_simp
        ring

/-- **The final phase's bill against a random loss** from `ξ` with `J(ξ) ≤ C_J K²`: at most `T (2.12 G J(ξ) + 0.01335 G)`. -/
theorem final_bill_atF (P : PSPoint) (hV : P.Valid) (RL : RandLoss P.n) {xo : Euc P.n}
    (hxo : RL.mean xo = minB RL.mean) {fr : LinkFrame P.n} {k : Anchor.LGConst} {h : ℝ} (hok : LinkFrameOK k h fr) {ξ : Euc P.n}
    (hlev : JS P.stage (frameLoss RL.mean fr) (RL.mean xo) ξ ≤ P.count.CJ * P.count.K ^ 2) :
    P.Fm.ecostF (frameOracle RL fr) (octBill (frameLoss RL.mean fr) (RL.mean xo)) (P.stage.R • ξ) ≤
      ENNReal.ofReal (finalT P.Q * (2.12 * (P.G * JS P.stage (frameLoss RL.mean fr) (RL.mean xo) ξ) + 0.01335 * P.G)) := by
  set f := RL.mean with hfdef
  have hf : f ∈ LossB P.n := RL.mean_mem
  have hRc := hV.stage_reg.toRegimeCore
  have he := freeEnergy_eq_JS P.stage hRc.pos_G (frameLoss f fr) (f xo) ξ
  have hJ0 : 0 ≤ JS P.stage (frameLoss f fr) (f xo) ξ :=
    jS_nonneg P.stage hRc (smoothPhiAt_point P hV hf hxo hok) ξ
  have hG := hRc.pos_G
  have hc : freeEnergy (smoothed (frameLoss f fr) P.Q.s) P.Q.ν P.Q.γ (P.stage.R • ξ) - f xo ≤ P.Lam * P.Q.G := by
    show _ ≤ P.count.CJ * P.count.K ^ 2 * P.stage.G
    rw [he]
    nlinarith
  have hb := final_bill_lin_rhoF hRc (by rw [finrank_euclideanSpace_fin]; exact hV.stage_n.symm)
    (frameLoss_convex hf) (frameLoss_finalL P hV hf hok) (frameLoss_ge hf hxo) hV.rhoF_pos hV.rhoF_ge hc (frameOracle_centred_one RL fr)
  refine hb.trans (le_of_eq ?_)
  rw [he]
  show ENNReal.ofReal (finalT P.Q * (2.12 * (P.stage.G * _) + 0.01335 * P.stage.G)) = _
  rw [hV.stage_G]

end BcoDim.PMain
