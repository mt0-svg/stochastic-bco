/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.RunBill
public import BcoDim.Count.Bill.SpecFail
public import BcoDim.Count.Bill.RunStep
public import BcoDim.Count.InductionAlg
public import BcoDim.Count.RunFail

/-!
# The run's bill (the bill of the count theorem on the run)

`runBill_of_fail : FailBillSpec → RunBillSpec`. The bill's potential (Count/Bill/Run.lean, RunStep.lean) with the
failure potential of `FailBillSpec`: the constants of `RunBillSpec` are those of `BillK` with the sign terms' budget
`z_B = (c_ZB + c_sign) G/γ_a`, the parameters' facts (`γ_a > 0`, `R₀ > 0`, the clip `c_max = (κ_f/λ') clip η`, the
signs of `c_ZB` and `c_sign`) come from `consts_nonneg` and `cmax_eq`, and the failure probability
`K p_st + 2δ + K p_v + δ_T` is nonnegative under `CountParams.Valid`. `runBill_spec`: with `failBill` (RunFail.lean).
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count

open Run

/-- The run's bill from the failure potential. -/
theorem runBill_of_fail (hF : FailBillSpec) : RunBillSpec := by
  intro C E _ _ _ _ _ hP hC St Tm Sv φ Φ M grad gradM fs o u x0 b cT cG cB cVg cVz cVb ρ hφ hb hFr hSt hTm hSv hρ
    hT hG hB hVg hVz hVb htilt hstG hstB hsvG hsvB N hN
  obtain ⟨F0, F1, F2, hf0, hf1, hf2, hc1, hc2, hinit⟩ := hF C E hP hC St Tm Sv φ Φ M grad gradM fs o u x0 hφ hFr hSt
    hTm hSv
  obtain ⟨hγ, hlam, hκf, -, -, hcmax, -, -, -, -, -, hcsign, -, -, -, -, -, -, hcZB, -⟩ := C.consts_nonneg hP hC
  have hG0 : 0 < C.G := hP.pos_G
  let B : BillK := ⟨cT, cG, cB, cVg, cVz, cVb, (C.cZB + C.csign) * C.G / C.γa⟩
  have H : BillHyp C B St Tm Sv φ Φ grad M gradM fs o u x0 b ρ F0 F1 F2 :=
    { γa_pos := hγ
      R_nonneg := mul_nonneg hP.R0_pos.le (Real.sqrt_nonneg _)
      ρ_ge := hρ
      clip := ⟨div_nonneg hκf.le hlam.le, mul_nonneg hC.clip_nonneg hP.η_pos.le, (C.cmax_eq hP).ge⟩
      cT_nonneg := hT
      cG_nonneg := hG
      cB_nonneg := hB
      cVg_nonneg := hVg
      cVz_nonneg := hVz
      cVb_nonneg := hVb
      zB_nonneg := div_nonneg (mul_nonneg (add_nonneg hcZB hcsign) hG0.le) hγ.le
      tilt := htilt
      stageG := hstG
      stageB := hstB
      solveG := hsvG
      solveB := hsvB
      f0 := hf0
      f1 := hf1
      f2 := hf2
      c1 := hc1
      c2 := hc2 }
  have hp : 0 ≤ C.K * C.pst + 2 * C.δc + C.K * C.pv + C.δT := by
    have hK : (0 : ℝ) ≤ C.K := Nat.cast_nonneg _
    have := hC.pst_nonneg; have := hC.δc_pos; have := hC.pv_nonneg; have := hC.δT_nonneg
    positivity
  exact runM_ecostN_le_of_fail H hφ hb hp hinit hN

/-- **The run's bill** (the bill of the count theorem on the run), from the failure potential of RunFail.lean. -/
theorem runBill_spec : RunBillSpec := runBill_of_fail failBill

end BcoDim.Count
