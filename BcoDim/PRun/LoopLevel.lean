/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.LoopMean
public import BcoDim.PRun.Affine

/-!
# Theorem "The count" (a) to (c) on the loop: the expected level and the bill

The stage potentials `phiD` (LoopMean.lean) grow at most linearly in mean, stage by stage (`stageM_drift`), and
the bill of a stage is affine in them (`stageM_bill`); `seqDrift` and `seqBill` carry both through the `N` stages.
At the start the potential is `c_A K² J(ξ₀) + ‖ū‖²/2 ≤ (c_A J_{ξ₀} + 1/2) K²`; at the end `J(ξ) ≤ Ψ̂/(c_A K²)`.

* `loopLevel : LoopLevelSpec`: `𝔼 J(ξ_N) ≤ P̄/(c_A K²)`.
* `loopBill : LoopBillSpec`: the loop's expected bill is at most `N (B₀ + B₁ C_y + B_sv)`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.PRun

variable {Θ E X : Type} [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [Inhabited X] {P : PSParams} {St : Machine X E E}
  {Sv : Machine X (Θ × (E × E)) E} {ℓ : X → ℝ} {J : E → ℝ} {gJ : E → E} {S : Set E} {ub xi0 : E}
  {vOp : E → E → E} {θ : Θ}

omit [MeasurableSpace Θ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The potential at the start. -/
lemma phiD_initS (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) :
    phiD P θ J ub 0 (initS (θ, xi0)) ≤ ENNReal.ofReal ((P.cA * P.Jxi0 + 1 / 2) * P.K ^ 2) := by
  have hc : InvB P θ ub (initS (θ, xi0)) ∧ (sdead (initS (θ, xi0)) = false → sk (initS (θ, xi0)) = 0) :=
    ⟨invB_initS hv hF θ, fun _ => rfl⟩
  have e : phiD P θ J ub 0 (initS (θ, xi0)) = ENNReal.ofReal (psiH P J ub (initS (θ, xi0))) := by
    unfold phiD; exact ite_eq_left hc
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : psiH P J ub (initS (θ, xi0)) = P.cA * P.K ^ 2 * J xi0 + 1 / 2 * ‖(0 : E) - ub‖ ^ 2 := by
    simp [psiH, initS, sk, sξ, ss, PSParams.wA]
  rw [h0, zero_sub, norm_neg]
  have h1 : ‖ub‖ ^ 2 ≤ P.K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hF.ub_le 2
  have h2 := mul_le_mul_of_nonneg_left hF.Jxi0 hv.cAK_pos.le
  nlinarith

/-- `ofReal a ^ n * (ofReal b + n ofReal c) = ofReal (a^n (b + n c))` for nonnegative reals. -/
lemma ofReal_affine {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (n : ℕ) :
    ENNReal.ofReal a ^ n * (ENNReal.ofReal b + n * ENNReal.ofReal c) = ENNReal.ofReal (a ^ n * (b + n * c)) := by
  rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ← ENNReal.ofReal_add hb (mul_nonneg (Nat.cast_nonneg n) hc), ← ENNReal.ofReal_mul (pow_nonneg ha n)]

/-- Theorem "The count" (a), (b) on the loop. -/
theorem loopLevel : LoopLevelSpec := by
  intro P X Θ E _ _ _ _ _ _ _ _ hv St Sv θ ℓ J gJ S ub xi0 vOp hℓ hF hV hSt hSv N hN
  rw [olawN_loopM P St Sv hℓ N (θ, xi0)]
  refine (lintegral_map_le _ measurable_outS.aemeasurable).trans ?_
  have hr : 0 ≤ 1 + P.rD := by linarith [hv.rD_nonneg]
  have hdrift := seqDrift X (PState Θ E) ℓ (stageM P St Sv) (phiD P θ J ub) (ENNReal.ofReal (1 + P.rD))
    (ENNReal.ofReal P.cD) P.N hℓ (ENNReal.one_le_ofReal.2 (by linarith [hv.rD_nonneg])) ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top (fun j hj N' hN' y => stageM_drift hv hF hV hSt hSv hℓ hj hN' y) N hN (initS (θ, xi0))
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
  calc ∫⁻ s, ENNReal.ofReal (J (outS s).1) ∂((stagesM P St Sv P.N).olawN N ℓ (initS (θ, xi0)))
      ≤ ∫⁻ s, ENNReal.ofReal (1 / (P.cA * P.K ^ 2)) * phiD P θ J ub P.N s
          ∂((stagesM P St Sv P.N).olawN N ℓ (initS (θ, xi0))) := lintegral_mono hpt
    _ = ENNReal.ofReal (1 / (P.cA * P.K ^ 2)) *
          ∫⁻ s, phiD P θ J ub P.N s ∂((stagesM P St Sv P.N).olawN N ℓ (initS (θ, xi0))) :=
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

/-- Theorem "The count" (c) on the loop. -/
theorem loopBill : LoopBillSpec := by
  intro P X Θ E _ _ _ _ _ _ _ _ hv St Sv θ ℓ b J gJ S ub xi0 vOp hℓ hb hF hV hSt hStB hSv hSvB N hN
  rw [loopM, Machine.ecostN_pure_andThen hℓ hb, Machine.ecostN_andThen_pure hℓ hb]
  have hr : 0 ≤ 1 + P.rD := by linarith [hv.rD_nonneg]
  have hβ : 0 ≤ P.B0 + P.B1 * P.Ymax ^ 2 + P.Bsv := by
    have := hv.B0_nonneg; have := hv.B1_pos; have := hv.Bsv_nonneg; positivity
  have hK2 := hv.cAK_pos
  have hγ : 0 ≤ 2 * P.B1 / (P.cA * P.K ^ 2) := by have := hv.B1_pos; positivity
  have hbill := seqBill X (PState Θ E) ℓ b (stageM P St Sv) (phiD P θ J ub) (ENNReal.ofReal (1 + P.rD))
    (ENNReal.ofReal P.cD) (ENNReal.ofReal (P.B0 + P.B1 * P.Ymax ^ 2 + P.Bsv))
    (ENNReal.ofReal (2 * P.B1 / (P.cA * P.K ^ 2))) P.N hℓ hb
    (ENNReal.one_le_ofReal.2 (by linarith [hv.rD_nonneg])) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (fun j hj N' hN' y => stageM_drift hv hF hV hSt hSv hℓ hj hN' y)
    (fun j hj N' hN' y => stageM_bill hv hF hStB hSvB hℓ hb hj hN' y) N hN (initS (θ, xi0))
  have hX : 0 ≤ (P.cA * P.Jxi0 + 1 / 2) * P.K ^ 2 := by
    have := hv.Jub_nonneg.trans hv.Jub_le; have := hv.cA_pos; positivity
  have hP : 0 ≤ (1 + P.rD) ^ P.N * ((P.cA * P.Jxi0 + 1 / 2) * P.K ^ 2 + P.N * P.cD) := by
    have := hv.cD_nonneg; positivity
  calc (stagesM P St Sv P.N).ecostN N ℓ b (initS (θ, xi0))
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
