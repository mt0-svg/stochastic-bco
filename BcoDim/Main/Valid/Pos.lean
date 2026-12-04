/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Spec.Valid
public import BcoDim.Main.Orders.Level
public import BcoDim.Main.Orders.Depth
public import BcoDim.Main.Orders.Ratio

@[expose] public section

/-!
# Positivity and the first orders of the parameters

`PosSpec` (BcoDim/Main/Spec/Valid.lean): at every large `n`, uniformly in `G` in the range, the parameters of the run
are positive and of their first orders, as `Point.Pos` lists them. The orders come from the order Specs
(BcoDim/Main/Orders/), the range facts from BcoDim/Main/Asymp.lean. The positivity of the stage's shares and of the
derived constants is algebra on the formulas of BcoDim/Main/Params.lean and BcoDim/Const/Stage.lean.

The stage's helpers are stated for a `StageParams` with the positivity they need as hypotheses, and instantiated at
`P.stage` by definitional unfolding (its fields are `P`'s).
-/

open Real

namespace BcoDim.Main

/-! ### The stage's shares -/

/-- The factor `D/(γ G)` of the stage's shares is nonnegative. -/
theorem pos_unitInv (S : StageParams) (hG : 0 < S.G) (hD : 0 ≤ S.D) : 0 ≤ S.unitInv := by
  have hγ : 0 ≤ S.γ := by
    unfold BcoDim.Count.OctParams.γ
    exact div_nonneg (sq_nonneg _) hG.le
  unfold BcoDim.StageParams.unitInv
  exact div_nonneg hD (mul_nonneg hγ hG.le)

/-- The share `b₄` is nonnegative. -/
theorem pos_b4 (S : StageParams) (hG : 0 < S.G) (hD : 0 ≤ S.D) : 0 ≤ S.b4 := by
  unfold BcoDim.StageParams.b4
  exact mul_nonneg (pos_unitInv S hG hD) (Real.sqrt_nonneg _)

/-- The share `b₅` is nonnegative. -/
theorem pos_b5 (S : StageParams) (hG : 0 < S.G) (hD : 0 ≤ S.D) : 0 ≤ S.b5 := by
  unfold BcoDim.StageParams.b5
  exact mul_nonneg (pos_unitInv S hG hD) (Real.sqrt_nonneg _)

/-- The burn-in share is nonnegative. -/
theorem pos_bbu (S : StageParams) (hG : 0 < S.G) (hD : 0 ≤ S.D) : 0 ≤ S.bbu := by
  unfold BcoDim.StageParams.bbu
  exact mul_nonneg (pos_unitInv S hG hD)
    (mul_nonneg (exp_pos _).le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- The non-Gaussian part `b_ng` is nonnegative. -/
theorem pos_bng (S : StageParams) (hG : 0 < S.G) (hD : 0 ≤ S.D) (hc3 : 0 ≤ S.c3) : 0 ≤ S.bng := by
  have h4 := pos_b4 S hG hD
  have h3 : 0 ≤ S.b3 := by
    unfold BcoDim.StageParams.b3
    exact mul_nonneg hc3 h4
  have h5 := pos_b5 S hG hD
  have hb := pos_bbu S hG hD
  unfold BcoDim.StageParams.bng
  linarith

/-- The stage's endpoint `L₀ = √5 G/(2 √(M C₀ n) R)` is positive. -/
theorem pos_L0 (S : StageParams) (hG : 0 < S.G) (hR : 0 < S.R) (hM : 0 < (S.M : ℝ)) (hC0 : 0 < S.C0)
    (hn : 0 < (S.n : ℝ)) : 0 < S.L0 := by
  unfold BcoDim.Count.OctParams.L0
  exact div_pos (mul_pos (Real.sqrt_pos.2 (by norm_num)) hG)
    (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 (mul_pos (mul_pos hM hC0) hn))) hR)

/-- The Gaussian tail `√(2 log(1/δ'))` is positive when `0 < δ' < 1`. -/
theorem pos_tail (S : StageParams) (hδ0 : 0 < S.δ') (hδ1 : S.δ' < 1) : 0 < S.tail := by
  unfold BcoDim.StageParams.tail
  exact Real.sqrt_pos.2 (mul_pos (by norm_num) (Real.log_pos ((one_lt_div₀ hδ0).2 hδ1)))

/-- The Gaussian part `b_Lip` is positive. -/
theorem pos_bLip (S : StageParams) (hG : 0 < S.G) (hL0 : 0 < S.L0) (hw : 0 ≤ S.w) (hD : 0 < S.D)
    (htail : 0 < S.tail) : 0 < S.bLip := by
  unfold BcoDim.StageParams.bLip
  refine mul_pos (div_pos hL0 hG) ?_
  have h1 : 0 ≤ π * S.w := mul_nonneg Real.pi_pos.le hw
  have h2 : 0 < 3 * S.D * S.tail := mul_pos (mul_pos (by norm_num) hD) htail
  linarith

/-- The share `b_F = b_Lip + 3 b_ng` is positive. -/
theorem pos_bF (S : StageParams) (h1 : 0 < S.bLip) (h2 : 0 ≤ S.bng) : 0 < S.bF := by
  unfold BcoDim.StageParams.bF
  linarith

/-- The share `b_S` is positive. -/
theorem pos_bS (S : StageParams) (hD : 0 < S.D) (hL0 : 0 < S.L0) (hG : 0 < S.G) (htail : 0 < S.tail)
    (hng : 0 ≤ S.bng) : 0 < S.bS := by
  unfold BcoDim.StageParams.bS
  have hs : 0 ≤ π / 2 * √(S.dS : ℝ) := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hq : 0 < S.D * S.L0 * (π / 2 * √(S.dS : ℝ) + S.tail) / S.G :=
    div_pos (mul_pos (mul_pos hD hL0) (by linarith)) hG
  linarith

/-! ### The point -/

/-- The positivity and the first orders of the parameters at a point, from the facts of the order Specs and of the
range. -/
theorem pos_of_facts (P : Point) (hI : P.toInputs.Valid) (hG : P.toInputs.InRange P.n P.G)
    (hn : 1000 ≤ P.n) (hℓ : 1 ≤ P.ell) (hL1 : P.ell / 2 ≤ log (2 * P.n / P.h1))
    (hL2 : log (2 * P.n / P.h1) ≤ 2 * P.ell) (hh : 0 < P.h) (hC1h : P.A.C1 * P.h ≤ 1)
    (hN1 : 2 ≤ P.n1) (hD1 : (P.n : ℝ) ≤ P.D1) (hcR : P.A.cR0 ≤ P.cR) (hr : 1 ≤ P.r)
    (hK1 : 8 * √2 * P.r ≤ (P.K : ℝ)) (hK2 : (P.K : ℝ) ≤ 8 * √2 * P.r + 1) (hM : 6 ≤ P.Mb) :
    Point.Pos P := by
  have hnR : (1000 : ℝ) ≤ P.n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < P.n := by linarith
  have hn1R : (1 : ℝ) ≤ P.n := by linarith
  have hG0 : 0 < P.G := hG.G_pos
  have hGle1 : P.G ≤ 1 := hG.G_le_one hI.g_pos.le (by omega)
  have hκ : 1 ≤ P.κ := by
    show 1 ≤ (P.n : ℝ) ^ (P.E.k : ℝ)
    exact Real.one_le_rpow hn1R (by linarith [hI.k_pos])
  have hC1pos : 0 < P.A.C1 := hI.abs.C1_pos
  have hh1 : 0 < P.h1 := by
    show 0 < P.A.C1 * P.h / 2
    exact div_pos (mul_pos hC1pos hh) two_pos
  have hh1le : P.h1 ≤ 1 := by
    show P.A.C1 * P.h / 2 ≤ 1
    linarith
  have hD1pos : 0 < P.D1 := lt_of_lt_of_le hnpos hD1
  have hρo : 0 ≤ P.A.ρo := (div_pos (mul_pos hI.abs.dTest_pos hC1pos) hI.abs.cp_pos).le
  have hDpos : 0 < P.D := by
    show 0 < (1 + P.A.ρo) * P.D1
    exact mul_pos (by linarith) hD1pos
  have hD1D : P.D1 ≤ P.D := by
    show P.D1 ≤ (1 + P.A.ρo) * P.D1
    nlinarith [mul_nonneg hρo hD1pos.le]
  have hLnn : 0 ≤ log (2 * P.n / P.h1) := by linarith
  have hwn : 0 ≤ P.wn := by
    show 0 ≤ P.Cw * log (2 * P.n / P.h1) ^ P.aw
    exact mul_nonneg hI.Cw_nonneg (pow_nonneg hLnn _)
  have hC0 : 25 ≤ P.C0 := by
    show 25 ≤ 25 * P.ell
    linarith
  have hC0pos : 0 < P.C0 := by linarith
  have hcR0 : 0 < P.A.cR0 := hI.abs.cR0_pos
  have hcRpos : 0 < P.cR := lt_of_lt_of_le hcR0 hcR
  have hcRwn : P.A.cR0 * P.wn ≤ P.cR := by
    show P.A.cR0 * P.wn ≤ P.A.cR0 * max 1 P.wn
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hcR0.le
  have hR0pos : 0 < P.R0 := by
    show 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR * P.D / √(P.C0 * P.n)
    exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hnpos _) hcRpos) hDpos)
      (Real.sqrt_pos.2 (mul_pos hC0pos hnpos))
  have hr' : 1 ≤ P.D / P.R0 := hr
  have hR0D : P.R0 ≤ P.D := (one_le_div₀ hR0pos).1 hr'
  have hMpos : (0 : ℝ) < P.Mb := by
    have h6 : (6 : ℝ) ≤ P.Mb := by exact_mod_cast hM
    linarith
  have h8 : 0 < 8 * √2 * P.r :=
    mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))) (by linarith)
  have hKpos : (0 : ℝ) < P.K := lt_of_lt_of_le h8 hK1
  have hCbpos : 0 < P.A.CB := hI.abs.CB_pos
  have hτDen : 0 < P.A.τDen := by
    have h := hI.abs.win_pos
    rw [hI.abs.win_eq] at h
    exact h
  have hτ0 : 0 < P.τ0 := div_pos hG0 hτDen
  have hδ0 : 0 < P.stage.δ' := by
    show 0 < ((P.n : ℝ) ^ 2)⁻¹
    exact inv_pos.2 (pow_pos hnpos 2)
  have hδ1 : P.stage.δ' < 1 := by
    show ((P.n : ℝ) ^ 2)⁻¹ < 1
    exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hL0 : 0 < P.stage.L0 := pos_L0 P.stage hG0 hR0pos hMpos hC0pos hnpos
  have htail : 0 < P.stage.tail := pos_tail P.stage hδ0 hδ1
  have hlo : 0 ≤ P.A.lo := by linarith [hI.abs.lo_ge, hI.abs.one_lt_vTest]
  have hCbmax : 0 ≤ P.A.Cbmax := hI.abs.Cbmax_pos.le
  have hq1 : 0 ≤ P.A.C1 * P.h / P.h1 := div_nonneg (mul_nonneg hC1pos.le hh.le) hh1.le
  have hws : 0 ≤ P.wsharp := by
    unfold Point.wsharp
    have hX : 0 ≤ (2 + 3 * P.A.ρo) * (P.A.C1 * P.h / P.h1 + 1) +
        (P.A.lo * P.A.C1 + P.A.Cbmax) * P.h / P.h1 := by
      refine add_nonneg (mul_nonneg (by linarith) (by linarith)) ?_
      exact div_nonneg (mul_nonneg (add_nonneg (mul_nonneg hlo hC1pos.le) hCbmax) hh.le) hh1.le
    refine add_nonneg (mul_nonneg (mul_nonneg hwn hnpos.le) hX) ?_
    exact div_nonneg (mul_nonneg (by linarith) hD1pos.le) (Real.sqrt_nonneg _)
  have hbng : 0 ≤ P.stage.bng := pos_bng P.stage hG0 hDpos.le hI.abs.c3_pos.le
  have hbLip : 0 < P.stage.bLip := pos_bLip P.stage hG0 hL0 hws hDpos htail
  have hbF : 0 < P.bF := pos_bF P.stage hbLip hbng
  have hbS : 0 < P.stage.bS := pos_bS P.stage hDpos hL0 hG0 htail hbng
  have hAp : 0 < P.Ap := by
    show 0 < P.R0 ^ 2 * P.K * P.bF / (P.A.win * P.A.cW * P.n * P.A.CB)
    exact div_pos (mul_pos (mul_pos (pow_pos hR0pos 2) hKpos) hbF)
      (mul_pos (mul_pos (mul_pos hI.abs.win_pos hI.abs.cW_pos) hnpos) hCbpos)
  have hε : 0 < P.ε := by
    show 0 < P.A.cs * P.A.CB * P.Ap * P.n / P.D ^ 2
    exact div_pos (mul_pos (mul_pos (mul_pos hI.abs.cs_pos hCbpos) hAp) hnpos) (pow_pos hDpos 2)
  have hδt : 0 < P.δt := by
    show 0 < √(2 * P.ε * P.A.cδ * P.G / (P.R0 ^ 2 / (2 * P.G) * P.K)) * P.A.CB * P.h / P.τ0
    have harg : 0 < 2 * P.ε * P.A.cδ * P.G / (P.R0 ^ 2 / (2 * P.G) * P.K) :=
      div_pos (mul_pos (mul_pos (mul_pos two_pos hε) hI.abs.cδ_pos) hG0)
        (mul_pos (div_pos (pow_pos hR0pos 2) (mul_pos two_pos hG0)) hKpos)
    exact div_pos (mul_pos (mul_pos (Real.sqrt_pos.2 harg) hCbpos) hh) hτ0
  have hη : 0 < P.η := by
    show 0 < P.A.cp * P.h / P.D1
    exact div_pos (mul_pos hI.abs.cp_pos hh) hD1pos
  have hΛ : 0 < P.Λ := by
    show 0 < 5 / 2 * √(2 / (P.n : ℝ))
    exact mul_pos (by norm_num) (Real.sqrt_pos.2 (div_pos (by norm_num) hnpos))
  have hCb : 0 < P.Cb := by
    show 0 < max (P.A.cut1 * P.bF * P.A.CB) (P.A.cut2 * P.bF * P.A.CB * (P.A.clip * P.η) / P.δt)
    exact lt_max_of_lt_left (mul_pos (mul_pos hI.abs.cut1_pos hbF) hCbpos)
  have hσh : 0 < P.σh := by
    have e : 2 / P.δc = 128 * (P.n : ℝ) := by
      show 2 / (1 / (64 * (P.n : ℝ))) = 128 * (P.n : ℝ)
      rw [div_div_eq_mul_div]
      ring
    have hlog : 0 < log (2 / P.δc) := by
      rw [e]
      exact Real.log_pos (by linarith)
    show 0 < P.A.cσ / √(log (2 / P.δc))
    exact div_pos hI.abs.cσ_pos (Real.sqrt_pos.2 hlog)
  exact ⟨hn, hG0, hG.2, hGle1, hℓ, hκ, hh, hC1h, hh1, hh1le, hL1, hL2, hN1, hD1, hD1D, hC0, hwn, hcR,
    hcRwn, hR0pos, hR0D, hr, hK1, hK2, hM, hws, hbng, hbLip, hbF, hbS, hAp, hε, hδt, hη, hΛ, hCb, hσh⟩

/-- `PosSpec`: the parameters are positive and of their first orders at every large `n`, uniformly in `G` in the
range, for every valid input. -/
theorem posSpec : PosSpec := by
  intro I hI
  have hH0 : HorizonSpec := Orders.horizonSpec Orders.levelSpec Orders.anchorLogSpec
  have hD0 : DepthSpec := Orders.depthSpec Orders.anchorLogSpec hH0
  have hR0 : RadiusConstSpec := Orders.radiusConstSpec Orders.anchorLogSpec
  have hr0 : RatioSpec := Orders.ratioSpec Orders.anchorLogSpec hR0 hD0
  have hK0 : StagesSpec := Orders.stagesSpec hr0
  have hM0 : RelaxSpec := Orders.relaxSpec hR0 hr0
  obtain ⟨_c, _hc, hDE⟩ := hD0 I hI
  have hL := Orders.levelSpec I hI
  have hA := Orders.anchorLogSpec I hI
  have hH := hH0 I hI
  have hR := hR0 I hI
  have hr := hr0 I hI
  have hK := hK0 I hI
  have hM := hM0 I hI
  have hE := (Inputs.eventually_n_ge (I := I) 1000).and
    (hL.and (hA.and (hH.and (hDE.and (hR.and (hr.and (hK.and hM)))))))
  obtain ⟨N0, hN0⟩ := hE
  refine ⟨N0, fun n hn G hG => ?_⟩
  obtain ⟨h1000, ⟨hh, hC1h⟩, ⟨hℓ, hL1, hL2⟩, ⟨hN1, -⟩, ⟨hD1, -⟩, ⟨hcR, -⟩, ⟨-, hr1⟩, ⟨hK1, hK2⟩,
    ⟨hM6, -⟩⟩ := hN0 n hn G hG
  exact pos_of_facts ⟨I, n, G⟩ hI hG h1000 hℓ hL1 hL2 hh hC1h hN1 hD1 hcR hr1 hK1 hK2 hM6

end BcoDim.Main
