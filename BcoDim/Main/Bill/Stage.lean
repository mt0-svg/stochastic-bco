/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Bill.Base
public import BcoDim.Main.Top.BillDef

@[expose] public section

/-!
# The stages' and the final stage's rows of the bill

The stage's relaxation time `T = γ/η = C₀ κ² R₀² n/G²` (`γ = R₀²/G`, `η = G/(C₀ κ² n)`, `κ = n^{1/9}`) is at most
`n^{23/9} G^{-2} ℓ^{2a + 4}` (`a = a_w`, from `R₀ ≲ n^{2/3} ℓ^{a + 3/2}`), and so are the final stage's pairs
`finalT = ⌈100 C₀ κ² R₀² n/G²⌉`; a stage plays `T_st = 16 M (⌈T⌉ + n) ≲ n^{23/9} G^{-2} ℓ^{2a + 5}`. The rows: the stages
at a good centre `G K c_G ≲ n^{26/9} ℓ^{2a + 11/2}`, the stage within reach `c_B ≲ n^{29/9} G^{-1} ℓ^{2a + 6}` (it
carries `K²`), the final stage `G·topBF ≲ n^{23/9} ℓ^{2a + 4}`, its bill within reach
`topBFfar = G T (0.07 + 91 r²) ≲ n^{29/9} G^{-1} ℓ^{2a + 5}` and its plays `topNF = 2T ≲ n^{23/9} G^{-2} ℓ^{2a + 4}`.
-/

open Real

namespace BcoDim.Main

namespace Bill

/-- The relaxation time as the product, unconditionally: `T = C₀ κ² R² n/G²`. -/
theorem stage_T_eq (Q : BcoDim.Count.OctParams) : Q.T = Q.C0 * Q.κ ^ 2 * Q.R ^ 2 * Q.n / Q.G ^ 2 := by
  unfold BcoDim.Count.OctParams.T BcoDim.Count.OctParams.γ BcoDim.Count.OctParams.η
  rw [div_div_div_eq]
  ring

theorem stage_kappa_eq (P : Point) : P.stage.toOctParams.κ = P.κ := by
  show 1 / (1 / P.κ) = P.κ
  exact one_div_one_div _

theorem stage_T_point (P : Point) : P.stage.toOctParams.T = P.C0 * P.κ ^ 2 * P.R0 ^ 2 * P.n / P.G ^ 2 := by
  have h1 := stage_T_eq P.stage.toOctParams
  rw [stage_kappa_eq P] at h1
  exact h1

theorem stage_Gpow (P : Point) (hG : 0 < P.G) : P.G ^ (-2 : ℝ) = 1 / P.G ^ 2 := by
  rw [Real.rpow_neg hG.le, Real.rpow_two, one_div]

theorem stage_finalT_eq (Q : BcoDim.Count.OctParams) : BcoDim.Main.finalT Q = ⌈100 * Q.T⌉₊ := by
  unfold BcoDim.Main.finalT
  rw [stage_T_eq]
  congr 1
  ring

theorem stage_plays_eq (P : Point) :
    (BcoDim.Count.stagePlaysN P.stage.toOctParams : ℝ) =
      16 * (P.Mb : ℝ) * ((⌈P.stage.toOctParams.T⌉₊ : ℝ) + (P.n : ℝ)) := by
  show ((4 * (4 * P.Mb * (⌈P.stage.toOctParams.T⌉₊ + P.n)) : ℕ) : ℝ) = _
  push_cast
  ring

theorem stage_K_one (P : Point) (hP : Point.Pos P) : 1 ≤ (P.K : ℝ) := by
  have h2 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h3 : 0 ≤ √2 * (P.r - 1) := mul_nonneg (Real.sqrt_nonneg 2) (by linarith [hP.r_ge])
  nlinarith [hP.K_ge, hP.r_ge]

variable {I : Inputs} (h : Hyp I)
include h

theorem ub_stageT : UB I (fun P => P.stage.toOctParams.T) (23 / 9) (-2) (2 * (I.aw : ℝ) + 4) := by
  have hC := ((((ub_C0 (I := I)).mul ((ub_κ h).pow 2)).mul ((ub_R0 h).pow 2)).mul (UB.n (I := I))).mul
    (UB.Gpow (I := I) (-2))
  refine (hC.of_eq ?_).congr (by ring) (by ring) (by ring)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  rw [stage_T_point P, stage_Gpow P hP.pos.G_pos]
  ring

theorem ub_finalT : UB I (fun P => ((finalPar P).T : ℝ)) (23 / 9) (-2) (2 * (I.aw : ℝ) + 4) := by
  have hc := ((ub_stageT h).const_mul 100 (by norm_num)).natCeil (by norm_num) (by norm_num) (by positivity)
  refine (hc.of_eq ?_).congr (by ring) (by ring) (by ring)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show ((BcoDim.Main.finalT P.stage.toOctParams : ℕ) : ℝ) = _
  rw [stage_finalT_eq]

theorem ub_stagePlays : UB I (fun P => (Count.stagePlaysN P.stage.toOctParams : ℝ)) (23 / 9) (-2)
    (2 * (I.aw : ℝ) + 5) := by
  have hceil := (ub_stageT h).natCeil (by norm_num) (by norm_num) (by positivity)
  have hn : UB I (fun P => (P.n : ℝ)) (23 / 9) (-2) (2 * (I.aw : ℝ) + 4) :=
    (UB.n (I := I)).weaken' (by norm_num) (by norm_num) (by positivity)
  have hp := ((ub_Mb h).mul (hceil.add hn)).const_mul 16 (by norm_num)
  refine (hp.of_eq ?_).congr (by ring) (by ring) (by ring)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  rw [stage_plays_eq P]
  ring

theorem ub_runCG_row : UB I (fun P => P.G * (P.K * runCG P)) (26 / 9) 0 (2 * (I.aw : ℝ) + 11 / 2) := by
  have hS : UB I (fun P => 22 / 5 * P.A.Emax * P.G + P.G / P.C0) 0 1 0 := by
    refine UB.of_le ((UB.G (I := I)).const_mul (22 / 5 * 2 + 1) (by norm_num)) ?_
    obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
    refine facts_mono hF fun P hP => ?_
    have hE : P.A.Emax ≤ 2 := by rw [hP.inp]; exact h.valid.absLim.Emax_le
    have hE0 : 0 < P.A.Emax := by rw [hP.inp]; exact h.valid.abs.Emax_pos
    have hG := hP.pos.G_pos
    have hC0 := hP.pos.C0_ge
    have hq : 0 ≤ P.G / P.C0 := div_nonneg hG.le (by linarith)
    have hq1 : P.G / P.C0 ≤ P.G := div_le_self hG.le (by linarith)
    have hm : 0 ≤ 22 / 5 * P.A.Emax * P.G := mul_nonneg (mul_nonneg (by norm_num) hE0.le) hG.le
    have hm2 : P.A.Emax * P.G ≤ 2 * P.G := mul_le_mul_of_nonneg_right hE hG.le
    exact ⟨by linarith, by linarith⟩
  have hprod := (UB.G (I := I)).mul ((ub_K h).mul ((ub_stagePlays h).mul hS))
  refine (hprod.of_eq ?_).congr (by ring) (by ring) (by ring)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  rfl

theorem ub_runCB : UB I (fun P => runCB P) (29 / 9) (-1) (2 * (I.aw : ℝ) + 6) := by
  have hS2 : UB I (fun P => (41 / 40 + 6 / 5 * (P.K : ℝ) ^ 2 * P.A.Emax) * P.G + P.G / P.C0) (2 / 3) 1 1 := by
    have hK2 : UB I (fun P => (P.K : ℝ) ^ 2 * P.G) (2 / 3) 1 1 :=
      (((ub_K h).pow 2).mul (UB.G (I := I))).congr (by norm_num) (by norm_num) (by norm_num)
    refine UB.of_le (hK2.const_mul (41 / 40 + 6 / 5 * 2 + 1) (by norm_num)) ?_
    obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
    refine facts_mono hF fun P hP => ?_
    have hE : P.A.Emax ≤ 2 := by rw [hP.inp]; exact h.valid.absLim.Emax_le
    have hE0 : 0 < P.A.Emax := by rw [hP.inp]; exact h.valid.abs.Emax_pos
    have hG := hP.pos.G_pos
    have hC0 := hP.pos.C0_ge
    have hK1 := stage_K_one P hP.pos
    have hK2' : 1 ≤ (P.K : ℝ) ^ 2 := one_le_pow₀ hK1
    have hZ : 0 ≤ (P.K : ℝ) ^ 2 * P.G := mul_nonneg (sq_nonneg _) hG.le
    have hGK : P.G ≤ (P.K : ℝ) ^ 2 * P.G := le_mul_of_one_le_left hG.le hK2'
    have hq1 : P.G / P.C0 ≤ P.G := div_le_self hG.le (by linarith)
    have hq : 0 ≤ P.G / P.C0 := div_nonneg hG.le (by linarith)
    have hEZ : P.A.Emax * ((P.K : ℝ) ^ 2 * P.G) ≤ 2 * ((P.K : ℝ) ^ 2 * P.G) :=
      mul_le_mul_of_nonneg_right hE hZ
    have hEZ0 : 0 ≤ P.A.Emax * ((P.K : ℝ) ^ 2 * P.G) := mul_nonneg hE0.le hZ
    exact ⟨by nlinarith, by nlinarith⟩
  have hprod := (ub_stagePlays h).mul hS2
  refine (hprod.of_eq ?_).congr (by ring) (by ring) (by ring)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  rfl

theorem ub_topBF_row : UB I (fun P => P.G * topBF P) (23 / 9) 0 (2 * (I.aw : ℝ) + 4) := by
  have hX := ((ub_finalT h).mul ((UB.G (I := I)).mul (UB.G (I := I)))).const_mul 0.64 (by norm_num)
  refine (hX.of_eq ?_).congr (by ring) (by ring) (by ring)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  unfold topBF
  ring

theorem ub_topBFfar : UB I (fun P => topBFfar P) (29 / 9) (-1) (2 * (I.aw : ℝ) + 5) := by
  have hr : UB I (fun P => 0.07 + 91 * P.r ^ 2) (2 / 3) 0 1 := by
    have hr2 : UB I (fun P => P.r ^ 2) (2 / 3) 0 1 :=
      ((ub_r h).pow 2).congr (by norm_num) (by norm_num) (by norm_num)
    refine UB.of_le (hr2.const_mul (91 + 0.07) (by norm_num)) ?_
    obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
    refine facts_mono hF fun P hP => ?_
    have h1 := hP.pos.r_ge
    have h2 : 1 ≤ P.r ^ 2 := one_le_pow₀ h1
    exact ⟨by positivity, by nlinarith⟩
  have hX := ((UB.G (I := I)).mul (ub_finalT h)).mul hr
  refine (hX.of_eq ?_).congr (by ring) (by ring) (by ring)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  unfold topBFfar BcoDim.Main.Point.r
  ring

theorem ub_topNF : UB I (fun P => (topNF P : ℝ)) (23 / 9) (-2) (2 * (I.aw : ℝ) + 4) := by
  refine ((ub_finalT h).const_mul 2 (by norm_num)).of_eq ?_
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  unfold topNF
  push_cast
  ring

end Bill

end BcoDim.Main
