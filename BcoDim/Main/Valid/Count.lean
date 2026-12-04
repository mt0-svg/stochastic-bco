/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Valid.CountBound

@[expose] public section

/-!
# The count's inequalities at every large `n` (the limits of the budget)

At a point where the count's vanishing quantities are at most `t` (`Point.CntSmall`) and the bounds of
BcoDim/Main/Valid/CountT.lean at `t` are below `E_max`, `P̄` and `c̄_fin`, the count's parameters are valid
(`Point.count_valid_of`): (BUD-B), the potential's inequality at `P̄` and `c_fin ≤ c̄_fin` from
BcoDim/Main/Valid/CountBound.lean, the rest from the positivity of the parameters and `Abs`.
-/

open Real

namespace BcoDim.Main

namespace Point

variable {P : Point} {t : ℝ}

/-- The count's parameters are valid at a point of smallness `t` whose bounds are below the constants. -/
theorem count_valid_of (hA : P.A.Valid) (hL : P.A.LimValid) (hp : P.Pos) (hs : P.CntSmall t)
    (hbud : CntT.bud P.A t < P.A.Emax) (hpot : CntT.pot P.A t < P.A.Pbar)
    (hcfin : CntT.cfin P.A t < P.A.cfinBar) : P.count.Valid := by
  have f := cntFacts hA hL hp
  have c := f.pos
  have hn := c.n
  have hG := c.G
  have hD := cnt_D_pos c
  have hρo : 0 ≤ P.A.ρo := (div_pos (mul_pos hA.dTest_pos hA.C1_pos) hA.cp_pos).le
  have hlo : 0 ≤ P.A.lo := by linarith [hA.lo_ge, hA.one_lt_vTest]
  have hn1 : (1 : ℝ) ≤ P.n := by have := hp.n_ge; exact_mod_cast (show 1 ≤ P.n by omega)
  refine
    { D1_pos := c.D1
      D1_le := hp.D1_le_D
      ρo_nonneg := hρo
      Emax_pos := hA.Emax_pos
      E0_pos := hL.E0_pos
      cδ_pos := hA.cδ_pos
      bS_nonneg := f.bS
      bng_nonneg := hp.bng_nonneg
      eN_nonneg := ?_
      pst_nonneg := ?_
      σh_pos := f.σ
      bsv_pos := hA.bsv_pos
      ℓB_nonneg := ?_
      pv_nonneg := ?_
      δc_pos := ?_
      δc_le := ?_
      δT_nonneg := ?_
      δo_nonneg := ?_
      cmpLev_pos := hA.cmpLev_pos
      gapE_pos := hA.gapE_pos
      finReg_pos := hA.finReg_pos
      finTol_pos := hA.finTol_pos
      succLev_pos := hA.succLev_pos
      Pbar_pos := hA.Pbar_pos
      cfinBar_pos := hA.cfinBar_pos
      budget := (cnt_budget_le hA f hs).trans hbud.le
      pot := (cnt_pot_le hA f hs).trans hpot.le
      cfin_le := (cnt_cfin_le hA f hs).trans hcfin.le
      noise_cut := ?_
      Emax_le := hL.Emax_le
      C1_nonneg := hA.C1_pos.le
      lo_nonneg := hlo
      clip_nonneg := f.clip.le
      abortS_nonneg := f.abortS.le }
  · -- `e_N = L₀((π/2) n^{1/2} + t) + b_ng G/D ≥ 0`
    show 0 ≤ P.stage.L0 * (π / 2 * √(P.n : ℝ) + P.stage.tail) + P.stage.bng * P.G / P.D
    have hL0 : 0 ≤ P.stage.L0 := by
      show 0 ≤ √5 * P.G / (2 * √((P.Mb : ℝ) * P.C0 * P.n) * P.R0)
      have := c.R0; positivity
    have ht : 0 ≤ P.stage.tail := Real.sqrt_nonneg _
    have := hp.bng_nonneg; have := Real.pi_pos
    positivity
  · -- `p_st ≥ 0`: the moment is even
    show 0 ≤ P.stage.item3Fail + 3 * ((P.n : ℝ) ^ 2)⁻¹ + P.stage.noiseFail
    have h3 : 0 ≤ P.stage.item3Fail := by
      show 0 ≤ (P.stage.Λq * P.stage.m3 / (P.stage.b3 * (P.stage.γ * P.stage.G / P.stage.D))) ^ P.A.p
      have he : Even P.A.p := ⟨P.A.p / 2, by have := hA.p_even; omega⟩
      exact he.pow_nonneg _
    have hN : 0 ≤ P.stage.noiseFail := by
      show 0 ≤ 180 / ((P.n : ℝ) * P.stage.burn) + 20 * (P.n : ℝ) / P.stage.burn
      positivity
    positivity
  · show 0 ≤ P.σh / (16 * √2 * P.A.bsv) + P.A.voteK / √(P.K : ℝ) + P.A.voteB * P.A.bsv / (P.σh * P.K)
    have := f.σ; have := hA.bsv_pos; have := hA.voteK_pos; have := hA.voteB_pos
    positivity
  · show 0 ≤ ((P.n : ℝ) ^ 5)⁻¹ / P.K; positivity
  · show 0 < 1 / (64 * (P.n : ℝ)); positivity
  · show 1 / (64 * (P.n : ℝ)) ≤ 1
    rw [div_le_one (by positivity)]; linarith
  · show 0 ≤ ((P.n : ℝ) ^ 5)⁻¹; positivity
  · show 0 ≤ P.G / (P.n : ℝ) ^ 2; positivity
  · show 2 * P.G ≤ P.A.cut2 * (P.G / P.A.τDen)
    have hτ := hA.τDen_pos
    rw [mul_div_assoc', le_div_iff₀ hτ]
    nlinarith [hA.cut2_ge]

end Point

end BcoDim.Main
