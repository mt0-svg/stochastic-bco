/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Valid.Shares
public import BcoDim.Main.Orders.Level
public import BcoDim.Main.Orders.Depth
public import BcoDim.Main.Orders.Ratio

@[expose] public section

/-!
# The stage's regime (R') at the parameters of the run

`StageRegimeSpec` (BcoDim/Main/Spec/Valid.lean): at every large `n`, uniformly in `G` in the range, the stage `P.stage`
satisfies the regime (R') `StageParams.Regime'`. The core conditions of `Count.RegimeCore` are read off the parameters:
the lag `κ ≤ n^{1/4}` from `k ≤ 1/4`; the floor `C₀ ≥ 25 log(250 √2 R₀/(G √n))` from `R₀ ≤ n^{3/2}/(250 √2)`, the depth
being at most `c n ℓ²` with `ℓ` polylogarithmic; the floors of `M` from `RelaxSpec`; the contraction `16 h L_U ≤ 1`
from `L_U ≤ 4κ/√n` (`n ≤ R₀²`); `T_B = R₀² C₀ κ²/G² ≥ 10`; and `432 C_L² ≤ n`. The shares `b_ng` and `b_Norm` are at
most one at large `n` by `SharesSpec` and the polylogarithmic absorption.

`stage_regime_of` is the pointwise statement; `stageRegime` quantifies it over the range.
-/

open Real

namespace BcoDim.Main

/-- The stage's step `h = B₀ η` is `G/(C₀ κ²)`. -/
theorem stage_h_eq (P : Point) (hG : 0 < P.G) (hC0 : 0 < P.C0) (hκ : 0 < P.κ) (hn : 0 < (P.n : ℝ)) :
    P.stage.h = P.G / (P.C0 * P.κ ^ 2) := by
  have hκo := P.shares_κo
  have hG0 : P.G ≠ 0 := hG.ne'
  have hC0' : P.C0 ≠ 0 := hC0.ne'
  have hκ0 : P.κ ≠ 0 := hκ.ne'
  have hn0 : (P.n : ℝ) ≠ 0 := hn.ne'
  show (P.n : ℝ) * (P.G / (P.C0 * P.stage.κ ^ 2 * P.n)) = _
  rw [hκo]
  field_simp

/-- The relaxation time in batches is `T_B = R₀² C₀ κ²/G²`. -/
theorem stage_TB_eq (P : Point) (hG : 0 < P.G) (hC0 : 0 < P.C0) (hκ : 0 < P.κ) (hn : 0 < (P.n : ℝ)) :
    P.stage.TB = P.R0 ^ 2 * P.C0 * P.κ ^ 2 / P.G ^ 2 := by
  have hκo := P.shares_κo
  have hG0 : P.G ≠ 0 := hG.ne'
  have hC0' : P.C0 ≠ 0 := hC0.ne'
  have hκ0 : P.κ ≠ 0 := hκ.ne'
  have hn0 : (P.n : ℝ) ≠ 0 := hn.ne'
  show (P.R0 ^ 2 / P.G) / (P.G / (P.C0 * P.stage.κ ^ 2 * P.n)) / (P.n : ℝ) = _
  rw [hκo]
  field_simp

/-- The stage's bias `L_U ≤ 4κ/√n` once `n ≤ R₀²` (the bound inside `shares_W2sq_point`). -/
theorem stage_LU_le (P : Point) (hp : Point.Pos P) (hRn : (P.n : ℝ) ≤ P.R0 ^ 2) :
    P.stage.LU ≤ 4 * P.stage.κ / √(P.n : ℝ) := by
  have hκo := P.shares_κo
  have hG := hp.G_pos
  have hG1 := hp.G_le_one
  have hκ := hp.κ_ge
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hR := hp.R0_pos
  have hsn : 0 < √(P.n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsnn : √(P.n : ℝ) ≤ P.n := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hpi : √(2 : ℝ) * √(2 / π) ≤ 6 / 5 := by
    rw [← Real.sqrt_mul (by norm_num), Real.sqrt_le_left (by norm_num)]
    have := Real.pi_gt_three
    rw [show (2 : ℝ) * (2 / π) = 4 / π by ring, div_le_iff₀ (by positivity)]
    nlinarith
  have hR2 : 0 < P.R0 ^ 2 := pow_pos hR 2
  have hGR : P.G / P.R0 ^ 2 ≤ 1 / P.n := by
    rw [div_le_div_iff₀ hR2 (by linarith)]; nlinarith
  show 5 / 2 * √2 * P.stage.κ * √(2 / π) / √(P.n : ℝ) + 1 / (P.R0 ^ 2 / P.G) ≤ _
  rw [hκo, one_div_div]
  have h1 : 5 / 2 * √2 * P.κ * √(2 / π) / √(P.n : ℝ) ≤ 3 * P.κ / √(P.n : ℝ) := by
    apply div_le_div_of_nonneg_right _ hsn.le
    have : 5 / 2 * √2 * P.κ * √(2 / π) = 5 / 2 * P.κ * (√2 * √(2 / π)) := by ring
    rw [this]; nlinarith
  have h2 : P.G / P.R0 ^ 2 ≤ P.κ / √(P.n : ℝ) := by
    refine hGR.trans ?_
    rw [div_le_div_iff₀ (by linarith) hsn]; nlinarith
  have : 3 * P.κ / √(P.n : ℝ) + P.κ / √(P.n : ℝ) = 4 * P.κ / √(P.n : ℝ) := by ring
  linarith

/-- `x^{3/2} = x √x` for `x > 0`. -/
theorem stage_rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]

/-- `R₀ ≤ n^{3/2}/(250 √2)` from the depth `D ≤ (1 + ρ_o) c n ℓ²`, in the form the core needs. -/
theorem stage_R250_of (P : Point) (c : ℝ) (hρo : 0 ≤ 1 + P.A.ρo) (hRD : P.R0 ≤ P.D)
    (hD1 : P.D1 ≤ c * P.n * P.ell ^ 2) (hn : 0 < (P.n : ℝ))
    (ht : 250 * √2 * ((1 + P.A.ρo) * c) * (P.n : ℝ) ^ (1 : ℝ) * P.ell ^ 2 ≤ (P.n : ℝ) ^ (3 / 2 : ℝ)) :
    250 * √2 * P.R0 ≤ (P.n : ℝ) * √(P.n : ℝ) := by
  rw [Real.rpow_one, stage_rpow_three_halves hn] at ht
  have h2 : (0 : ℝ) ≤ 250 * √2 := by positivity
  have hD : P.D = (1 + P.A.ρo) * P.D1 := rfl
  have h1 : P.D ≤ (1 + P.A.ρo) * (c * P.n * P.ell ^ 2) := by
    rw [hD]; exact mul_le_mul_of_nonneg_left hD1 hρo
  calc 250 * √2 * P.R0 ≤ 250 * √2 * P.D := mul_le_mul_of_nonneg_left hRD h2
    _ ≤ 250 * √2 * ((1 + P.A.ρo) * (c * P.n * P.ell ^ 2)) := mul_le_mul_of_nonneg_left h1 h2
    _ = 250 * √2 * ((1 + P.A.ρo) * c) * (P.n : ℝ) * P.ell ^ 2 := by ring
    _ ≤ (P.n : ℝ) * √(P.n : ℝ) := ht

/-- The regime (R') of the stage at a point, from the facts of the range: the positivity of the parameters, the
dimension past `R₀² ≥ n`, the bound `250 √2 R₀ ≤ n √n`, the floor `log(40000 r) ≤ M` and the shares `b_ng`, `b_Norm`
at most one. -/
theorem stage_regime_of (P : Point) (hI : P.toInputs.Valid) (hp : Point.Pos P)
    (hRn : (P.n : ℝ) ≤ P.R0 ^ 2) (hR250 : 250 * √2 * P.R0 ≤ (P.n : ℝ) * √(P.n : ℝ))
    (hMlog : log (40000 * P.r) ≤ P.Mb) (hbng : P.stage.bng ≤ 1) (hbNorm : P.stage.bNorm ≤ 1) :
    P.stage.Regime' := by
  have hn1000 : 1000 ≤ P.n := hp.n_ge
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hn1000
  have hnpos : (0 : ℝ) < P.n := by linarith
  have hn1 : (1 : ℝ) ≤ P.n := by linarith
  have hG : 0 < P.G := hp.G_pos
  have hG1 : P.G ≤ 1 := hp.G_le_one
  have hκ : 1 ≤ P.κ := hp.κ_ge
  have hC0 : 25 ≤ P.C0 := hp.C0_ge
  have hC0pos : 0 < P.C0 := by linarith
  have hR : 0 < P.R0 := hp.R0_pos
  have hκpos : 0 < P.κ := by linarith
  have hsn : 0 < √(P.n : ℝ) := Real.sqrt_pos.2 hnpos
  have hsq2 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have h31 : (31 : ℝ) ≤ √(P.n : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (31 : ℝ) ^ 2 ≤ P.n by nlinarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hκo := P.shares_κo
  have hLU := stage_LU_le P hp hRn
  have hh := stage_h_eq P hG hC0pos hκpos hnpos
  have hTB := stage_TB_eq P hG hC0pos hκpos hnpos
  -- the lag
  have hlag : 1 / P.stage.s ≤ (P.n : ℝ) ^ (1 / 4 : ℝ) := by
    show 1 / (1 / P.κ) ≤ (P.n : ℝ) ^ (1 / 4 : ℝ)
    rw [one_div_one_div]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hI.k_le
  -- the contraction 16 h L_U ≤ 1
  have hLUle : 16 * P.stage.h * P.stage.LU ≤ 1 := by
    have hpos : 0 ≤ 16 * P.stage.h := by
      rw [hh]
      exact mul_nonneg (by norm_num) (div_nonneg hG.le (mul_nonneg hC0pos.le (sq_nonneg _)))
    have hLU' : 16 * P.stage.h * P.stage.LU ≤ 16 * P.stage.h * (4 * P.stage.κ / √(P.n : ℝ)) :=
      mul_le_mul_of_nonneg_left hLU hpos
    have hsn0 : √(P.n : ℝ) ≠ 0 := hsn.ne'
    have hkey : 16 * P.stage.h * (4 * P.stage.κ / √(P.n : ℝ)) ≤ 1 := by
      rw [hh, hκo]
      have e : 16 * (P.G / (P.C0 * P.κ ^ 2)) * (4 * P.κ / √(P.n : ℝ)) =
          64 * P.G / (P.C0 * P.κ * √(P.n : ℝ)) := by
        field_simp
        ring
      rw [e, div_le_one (mul_pos (mul_pos hC0pos hκpos) hsn)]
      have h1 : 25 * 31 ≤ P.C0 * √(P.n : ℝ) := mul_le_mul hC0 h31 (by norm_num) hC0pos.le
      have h2 := mul_le_mul_of_nonneg_left hκ (mul_pos hC0pos hsn).le
      linarith
    exact hLU'.trans hkey
  -- the floor of C₀
  have hC0le : 25 * log (250 * √2 * P.R0 / (P.G * √(P.n : ℝ))) ≤ P.C0 := by
    have hpos : 0 < 250 * √2 * P.R0 / (P.G * √(P.n : ℝ)) :=
      div_pos (mul_pos (mul_pos (by norm_num) hsq2) hR) (mul_pos hG hsn)
    have hle : 250 * √2 * P.R0 / (P.G * √(P.n : ℝ)) ≤ (P.n : ℝ) / P.G := by
      rw [div_le_div_iff₀ (mul_pos hG hsn) hG]
      calc 250 * √2 * P.R0 * P.G ≤ (P.n : ℝ) * √(P.n : ℝ) * P.G :=
            mul_le_mul_of_nonneg_right hR250 hG.le
        _ = (P.n : ℝ) * (P.G * √(P.n : ℝ)) := by ring
    have hlog : log (250 * √2 * P.R0 / (P.G * √(P.n : ℝ))) ≤ P.ell := Real.log_le_log hpos hle
    have hCe : P.C0 = 25 * P.ell := rfl
    rw [hCe]
    linarith
  -- the floor of T_B
  have hTB10 : 10 ≤ P.stage.TB := by
    rw [hTB, le_div_iff₀ (pow_pos hG 2)]
    have hR2 : (1000 : ℝ) ≤ P.R0 ^ 2 := le_trans hn hRn
    have hRC : 1000 * 25 ≤ P.R0 ^ 2 * P.C0 := mul_le_mul hR2 hC0 (by norm_num) (sq_nonneg _)
    have hK2 : 1 ≤ P.κ ^ 2 := one_le_pow₀ hκ
    have hRCK : P.R0 ^ 2 * P.C0 ≤ P.R0 ^ 2 * P.C0 * P.κ ^ 2 :=
      le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hC0pos.le) hK2
    have hG2 : P.G ^ 2 ≤ 1 := by nlinarith
    linarith
  -- 432 C_L² ≤ n
  have hCLn : 432 * √(2 : ℝ) ^ 2 ≤ (P.n : ℝ) := by
    rw [Real.sq_sqrt (by norm_num)]
    linarith
  have core : Count.RegimeCore P.stage.toOctParams := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show 1 ≤ P.n
      omega
    · exact hG
    · exact hG1
    · show 0 < 1 / P.κ
      exact div_pos one_pos hκpos
    · show 1 / P.κ ≤ 1
      rw [div_le_one hκpos]
      exact hκ
    · exact hlag
    · exact hR
    · exact hp.R0_le
    · show 0 < √(2 : ℝ)
      exact hsq2
    · exact ⟨hC0le, hC0⟩
    · exact ⟨hp.Mb_ge, hMlog⟩
    · show 4 ≤ P.n
      omega
    · show (P.n : ℝ) ≤ P.n
      exact le_refl _
    · exact hLUle
    · exact hTB10
    · exact hCLn
  have hδpos : 0 < P.stage.δ' := by
    show 0 < ((P.n : ℝ) ^ 2)⁻¹
    exact inv_pos.2 (pow_pos hnpos 2)
  have hδlt : P.stage.δ' < 1 := by
    show ((P.n : ℝ) ^ 2)⁻¹ < 1
    exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hnorm : 3 + P.stage.bng + P.stage.bNorm ≤ 12 := by linarith
  exact ⟨core, rfl, hI.abs.p_pos, hI.Λq_pos, hδpos, hδlt, hI.abs.c3_pos, hI.abs.dS_pos, hp.wsharp_nonneg,
    hnorm, hI.abs.p_even, hI.Λq_mom⟩

/-- `StageRegimeSpec`: the stage satisfies the regime (R') at every large `n`, uniformly in `G` in the range, for every
valid input. -/
theorem stageRegime (hP : PosSpec) (hS : SharesSpec) : StageRegimeSpec := by
  intro I hI
  have hH0 : HorizonSpec := Orders.horizonSpec Orders.levelSpec Orders.anchorLogSpec
  have hD0 : DepthSpec := Orders.depthSpec Orders.anchorLogSpec hH0
  have hR0 : RadiusConstSpec := Orders.radiusConstSpec Orders.anchorLogSpec
  have hr0 : RatioSpec := Orders.ratioSpec Orders.anchorLogSpec hR0 hD0
  have hM0 : RelaxSpec := Orders.relaxSpec hR0 hr0
  obtain ⟨C, -, hsh⟩ := hS I hI
  obtain ⟨c, -, hDE⟩ := hD0 I hI
  have hρo : 0 ≤ I.A.ρo := (div_pos (mul_pos hI.abs.dTest_pos hI.abs.C1_pos) hI.abs.cp_pos).le
  have hρo1 : 0 ≤ 1 + I.A.ρo := by linarith
  have hk : 0 ≤ (I.aw : ℝ) := Nat.cast_nonneg _
  have hlt1 : (1 : ℝ) + ((2 : ℕ) : ℝ) * I.c1 < 3 / 2 := by
    push_cast
    nlinarith [hI.ρ_pos, hI.ρ_lt, mul_nonneg hk hI.c1_pos.le, hI.c1_pos]
  have hlt2 : -(I.E.ρ : ℝ) + ((2 : ℕ) : ℝ) * I.c1 < 0 := by
    push_cast
    nlinarith [hI.shares, mul_nonneg hk hI.c1_pos.le, hI.c1_pos]
  have t1 := Inputs.eventually_polylog_le (I := I) hI.c1_pos hI.g_pos.le
    (250 * √2 * ((1 + I.A.ρo) * c)) 1 (3 / 2) 2 hlt1
  have t2 := Inputs.eventually_polylog_le (I := I) hI.c1_pos hI.g_pos.le C (-(I.E.ρ : ℝ)) 0 2 hlt2
  obtain ⟨N, hN⟩ := ((((hP I hI).and (eventually_n_le_R0sq hP hI)).and hDE).and (hM0 I hI)).and
    (hsh.and (t1.and t2))
  refine ⟨N, fun n hn G hG => ?_⟩
  obtain ⟨⟨⟨⟨hp, hRn⟩, hDe⟩, -, hMlog, -⟩, hs, ht1, ht2⟩ := hN n hn G hG
  obtain ⟨-, -, hbngC, hbNorm, -⟩ := hs
  have h1000 : 1000 ≤ n := hp.n_ge
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hR250 := stage_R250_of ⟨I, n, G⟩ c hρo1 hp.R0_le hDe.2 hnpos ht1
  have hbng : (⟨I, n, G⟩ : Point).stage.bng ≤ 1 :=
    le_trans hbngC (le_trans ht2 (le_of_eq (Real.rpow_zero _)))
  exact stage_regime_of ⟨I, n, G⟩ hI hp hRn hR250 hMlog hbng hbNorm

end BcoDim.Main
