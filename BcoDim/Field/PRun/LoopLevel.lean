/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.LoopLevel
public import BcoDim.Field.PRun.Affine
public import BcoDim.Field.PRun.LoopMean
public import BcoDim.Field.PRun.LoopPot
public import BcoDim.Field.PRun.Spec.Run

/-!
# Theorem "The count" (a) to (c) on the loop against a random oracle: the expected level and the bill

The field form of BcoDim/PRun/LoopLevel.lean. The stage potentials `phiD` grow at most linearly in mean, stage by stage
(`stageM_driftF`), and the bill of a stage is affine in them (`stageM_billF`); `seqDriftF` and `seqBillF` carry both
through the `N` stages, all runs facing the one random oracle `O`. The start bound `phiD_initS` and the algebra
`ofReal_affine` are noise-free, used by name from BcoDim/PRun/LoopLevel.lean.

* `loopLevelF : LoopLevelSpecF`: `𝔼 J(ξ_N) ≤ P̄/(c_A K²)`.
* `loopBillF : LoopBillSpecF`: the loop's expected bill is at most `N (B₀ + B₁ C_y + B_sv)`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.PRun

/-- Theorem "The count" (a), (b) on the loop against a random oracle: the expected level of the final iterate is at most
`P̄/(c_A K²)`. -/
theorem loopLevelF : LoopLevelSpecF := by
  intro P X Θ E _ _ _ _ _ _ _ _ hv St Sv θ O J gJ S ub xi0 vOp hF hV hSt hSv
  rw [olawF_loopM P St Sv O (θ, xi0)]
  refine (lintegral_map_le _ measurable_outS.aemeasurable).trans ?_
  have hr : 0 ≤ 1 + P.rD := by linarith [hv.rD_nonneg]
  have hdrift := seqDriftF X (PState Θ E) O (stageM P St Sv) (phiD P θ J ub) (ENNReal.ofReal (1 + P.rD))
    (ENNReal.ofReal P.cD) P.N (ENNReal.one_le_ofReal.2 (by linarith [hv.rD_nonneg])) ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top (fun j hj y => stageM_driftF hv hF hV hSt hSv hj y) (initS (θ, xi0))
  have hK2 := hv.cAK_pos
  have hc : ENNReal.ofReal (1 / (P.cA * P.K ^ 2)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hpt : ∀ s : PState Θ E, ENNReal.ofReal (J (outS s).1) ≤
      ENNReal.ofReal (1 / (P.cA * P.K ^ 2)) * phiD P θ J ub P.N s := by
    intro s
    classical
    by_cases hs : InvB P θ ub s ∧ (sdead s = false → sk s = P.N)
    · have e : phiD P θ J ub P.N s = ENNReal.ofReal (psiH P J ub s) := by unfold phiD; exact ite_eq_left hs
      rw [e, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := J_xi_le_psiH hv hF s
      rw [one_div_mul_eq_div]
      exact this
    · have e : phiD P θ J ub P.N s = ⊤ := by unfold phiD; exact ite_eq_right hs
      rw [e, ENNReal.mul_top hc]; exact le_top
  calc ∫⁻ s, ENNReal.ofReal (J (outS s).1) ∂((stagesM P St Sv P.N).olawF O (initS (θ, xi0)))
      ≤ ∫⁻ s, ENNReal.ofReal (1 / (P.cA * P.K ^ 2)) * phiD P θ J ub P.N s
          ∂((stagesM P St Sv P.N).olawF O (initS (θ, xi0))) := lintegral_mono hpt
    _ = ENNReal.ofReal (1 / (P.cA * P.K ^ 2)) *
          ∫⁻ s, phiD P θ J ub P.N s ∂((stagesM P St Sv P.N).olawF O (initS (θ, xi0))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1 / (P.cA * P.K ^ 2)) * (ENNReal.ofReal (1 + P.rD) ^ P.N *
          (ENNReal.ofReal ((P.cA * P.Jxi0 + 1 / 2) * P.K ^ 2) + P.N * ENNReal.ofReal P.cD)) := by
        gcongr
        exact hdrift.trans (by gcongr; exact phiD_initS hv hF)
    _ = ENNReal.ofReal P.levelB := by
        have hX : 0 ≤ (P.cA * P.Jxi0 + 1 / 2) * P.K ^ 2 := by
          have := hv.Jub_nonneg.trans hv.Jub_le; have := hv.cA_pos; positivity
        rw [ofReal_affine hr hX hv.cD_nonneg, ← ENNReal.ofReal_mul (div_nonneg zero_le_one hK2.le)]
        congr 1
        unfold PSParams.levelB PSParams.Pbar
        ring

/-- Theorem "The count" (c) on the loop against a random oracle: its expected bill is at most `N (B₀ + B₁ C_y + B_sv)`. -/
theorem loopBillF : LoopBillSpecF := by
  intro P X Θ E _ _ _ _ _ _ _ _ hv St Sv θ O b J gJ S ub xi0 vOp hb hF hV hSt hStB hSv hSvB
  rw [loopM, Machine.ecostF_pure_andThen hb, Machine.ecostF_andThen_pure hb]
  have hr : 0 ≤ 1 + P.rD := by linarith [hv.rD_nonneg]
  have hβ : 0 ≤ P.B0 + P.B1 * P.Ymax ^ 2 + P.Bsv := by
    have := hv.B0_nonneg; have := hv.B1_pos; have := hv.Bsv_nonneg; positivity
  have hK2 := hv.cAK_pos
  have hγ : 0 ≤ 2 * P.B1 / (P.cA * P.K ^ 2) := by have := hv.B1_pos; positivity
  have hbill := seqBillF X (PState Θ E) O b (stageM P St Sv) (phiD P θ J ub) (ENNReal.ofReal (1 + P.rD))
    (ENNReal.ofReal P.cD) (ENNReal.ofReal (P.B0 + P.B1 * P.Ymax ^ 2 + P.Bsv))
    (ENNReal.ofReal (2 * P.B1 / (P.cA * P.K ^ 2))) P.N hb
    (ENNReal.one_le_ofReal.2 (by linarith [hv.rD_nonneg])) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (fun j hj y => stageM_driftF hv hF hV hSt hSv hj y)
    (fun j hj y => stageM_billF hv hF hStB hSvB hb hj y) (initS (θ, xi0))
  have hX : 0 ≤ (P.cA * P.Jxi0 + 1 / 2) * P.K ^ 2 := by
    have := hv.Jub_nonneg.trans hv.Jub_le; have := hv.cA_pos; positivity
  have hP : 0 ≤ (1 + P.rD) ^ P.N * ((P.cA * P.Jxi0 + 1 / 2) * P.K ^ 2 + P.N * P.cD) := by
    have := hv.cD_nonneg; positivity
  calc (stagesM P St Sv P.N).ecostF O b (initS (θ, xi0))
      ≤ (P.N : ℝ≥0∞) * (ENNReal.ofReal (P.B0 + P.B1 * P.Ymax ^ 2 + P.Bsv) +
          ENNReal.ofReal (2 * P.B1 / (P.cA * P.K ^ 2)) * (ENNReal.ofReal (1 + P.rD) ^ P.N *
            (phiD P θ J ub 0 (initS (θ, xi0)) + P.N * ENNReal.ofReal P.cD))) := hbill
    _ ≤ (P.N : ℝ≥0∞) * (ENNReal.ofReal (P.B0 + P.B1 * P.Ymax ^ 2 + P.Bsv) +
          ENNReal.ofReal (2 * P.B1 / (P.cA * P.K ^ 2)) * (ENNReal.ofReal (1 + P.rD) ^ P.N *
            (ENNReal.ofReal ((P.cA * P.Jxi0 + 1 / 2) * P.K ^ 2) + P.N * ENNReal.ofReal P.cD))) := by
        gcongr
        exact phiD_initS hv hF
    _ = ENNReal.ofReal (P.N * (P.B0 + P.B1 * P.Ymax ^ 2 + P.Bsv + 2 * P.B1 / (P.cA * P.K ^ 2) *
          ((1 + P.rD) ^ P.N * ((P.cA * P.Jxi0 + 1 / 2) * P.K ^ 2 + P.N * P.cD)))) := by
        rw [ofReal_affine hr hX hv.cD_nonneg, ← ENNReal.ofReal_mul hγ, ← ENNReal.ofReal_add hβ (by positivity),
          ← ENNReal.ofReal_natCast P.N, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ = ENNReal.ofReal P.billB := by
        congr 1
        unfold PSParams.billB PSParams.Cy PSParams.levelB PSParams.Pbar
        field_simp
        ring

end BcoDim.PRun
