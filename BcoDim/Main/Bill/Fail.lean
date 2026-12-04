/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Bill.Base
public import BcoDim.Main.Top.BillDef
public import BcoDim.Exit.Basic

@[expose] public section

/-!
# The failures that weight the bill, and the exit's term

The run's failure `runFail = K p_st + 2δ + K p_v + δ_T` is at most `n^{-2/3} ℓ^{2a}` (`a = a_w`): `K p_st ≤ pstBudget/r²`
from the stages' budget `K r² p_st ≤ pstBudget`, `r ≳ n^{1/3} ℓ^{1/2 - a}`, `2δ = 1/(32 n)`, `K p_v = n^{-5}`,
`δ_T = n^{-5}`. The origin's failure is `δ_o = G/n²`. The exit's comparisons `exitM G = ⌈4 log(28800/G²)⌉` are at
most a constant times `ℓ`.
-/

open Real

namespace BcoDim.Main

namespace Bill

/-- `K ≥ 1` at a point with the positive first orders. -/
theorem fail_K_one (P : Point) (hP : Point.Pos P) : (1 : ℝ) ≤ (P.K : ℝ) := by
  have h2 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h3 : 0 ≤ √2 * (P.r - 1) := mul_nonneg (Real.sqrt_nonneg 2) (by linarith [hP.r_ge])
  nlinarith [hP.K_ge, hP.r_ge]

/-- `x^{-5}` as the inverse of `x^5`. -/
theorem fail_rpow_neg_five {x : ℝ} (hx : 0 < x) : x ^ (-5 : ℝ) = (x ^ 5)⁻¹ := by
  rw [Real.rpow_neg hx.le]
  norm_cast

/-- The run's failure at a point: `K p_v = n^{-5}` since `K ≥ 1`, `2 δ_c = 1/(32 n)` is kept as `2 (1/(64 n))`. -/
theorem fail_runFail_eq (P : Point) (hP : Point.Pos P) :
    runFail P = (P.K : ℝ) * P.stage.pst + 2 * (1 / (64 * (P.n : ℝ))) + (P.n : ℝ) ^ (-5 : ℝ) +
      (P.n : ℝ) ^ (-5 : ℝ) := by
  have hK : (1 : ℝ) ≤ (P.K : ℝ) := fail_K_one P hP
  have hK0 : (P.K : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn : (0 : ℝ) < P.n := by
    have : (1000 : ℝ) ≤ P.n := by exact_mod_cast hP.n_ge
    linarith
  unfold runFail
  show (P.K : ℝ) * P.stage.pst + 2 * (1 / (64 * (P.n : ℝ))) + (P.K : ℝ) * (((P.n : ℝ) ^ 5)⁻¹ / P.K) +
    ((P.n : ℝ) ^ 5)⁻¹ = _
  have e : (P.K : ℝ) * (((P.n : ℝ) ^ 5)⁻¹ / P.K) = ((P.n : ℝ) ^ 5)⁻¹ := by
    field_simp
  rw [e, fail_rpow_neg_five hn]

variable {I : Inputs} (h : Hyp I)
include h

theorem ub_runFail : UB I (fun P => runFail P) (-2 / 3) 0 (2 * (I.aw : ℝ)) := by
  have hA := h.valid.abs
  have hpb : 0 < I.A.pstBudget := hA.pstBudget_pos
  -- `1/r²` is at most `n^{-2/3} ℓ^{2a - 1}`, from `r ≳ n^{1/3} ℓ^{1/2 - a}`
  have hinv : UB I (fun P => 1 / P.r ^ 2) (-2 / 3) 0 (2 * (I.aw : ℝ) - 1) :=
    (UB.inv ((lb_r h).pow 2)).congr (by norm_num) (by norm_num) (by push_cast; ring)
  have hR : UB I (fun P => I.A.pstBudget * (1 / P.r ^ 2)) (-2 / 3) 0 (2 * (I.aw : ℝ)) :=
    (hinv.const_mul I.A.pstBudget hpb.le).weaken le_rfl (by linarith)
  -- the stages' failure `K p_st ≤ pstBudget / r²`
  have hKst : UB I (fun P => (P.K : ℝ) * P.stage.pst) (-2 / 3) 0 (2 * (I.aw : ℝ)) := by
    refine UB.of_le hR ?_
    obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
    refine facts_mono hF fun P hP => ⟨mul_nonneg (Nat.cast_nonneg _) hP.valid.count.pst_nonneg, ?_⟩
    have hr : 0 < P.r := by linarith [hP.pos.r_ge]
    have hb : P.A.pstBudget = I.A.pstBudget := by rw [← hP.inp]
    have hs := hP.valid.stageFail
    rw [hb] at hs
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith [hs, show (P.K : ℝ) * P.stage.pst * P.r ^ 2 = P.K * P.r ^ 2 * P.stage.pst by ring]
  -- `2 δ_c = 2/(64 n)`
  have hB : UB I (fun P => 2 * (1 / (64 * (P.n : ℝ)))) (-2 / 3) 0 (2 * (I.aw : ℝ)) := by
    have h1 : UB I (fun P => 1 / (64 * (P.n : ℝ))) (-1) 0 0 :=
      (UB.inv ((LB.n (I := I)).const_mul 64 (by norm_num))).congr (by norm_num) (by norm_num) (by norm_num)
    exact (h1.const_mul 2 (by norm_num)).weaken' (by norm_num) le_rfl (by positivity)
  -- `K p_v = n^{-5}` and `δ_T = n^{-5}`
  have hC : UB I (fun P => (P.n : ℝ) ^ (-5 : ℝ)) (-2 / 3) 0 (2 * (I.aw : ℝ)) :=
    (UB.npow (I := I) (-5)).weaken' (by norm_num) le_rfl (by positivity)
  have hsum := ((hKst.add hB).add hC).add hC
  refine hsum.of_eq ?_
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  exact facts_mono hF fun P hP => fail_runFail_eq P hP.pos

omit h in
theorem ub_δo : UB I (fun P => P.δo) (-2) 1 0 :=
  (((UB.G (I := I)).div ((LB.n (I := I)).pow 2)).congr (by norm_num) (by norm_num) (by norm_num)).of_eq
    ⟨0, fun _ _ _ _ _ => rfl⟩

omit h in
theorem ub_exitM : UB I (fun P => (Exit.exitM P.G : ℝ)) 0 0 1 := by
  have hX : UB I (fun P => (28800 : ℝ) / P.G ^ 2) 0 (-2) 0 := by
    refine ((UB.Gpow (I := I) (-2)).const_mul 28800 (by norm_num)).of_eq ⟨0, fun _ _ G _ hB => ?_⟩
    have hG : 0 < G := hB.G_pos
    show (28800 : ℝ) / G ^ 2 = 28800 * G ^ (-2 : ℝ)
    rw [Real.rpow_neg hG.le, Real.rpow_two]
    ring
  have hX0 : I.Eventually fun P => Base P → 0 < (28800 : ℝ) / P.G ^ 2 :=
    ⟨0, fun _ _ _ _ hB => div_pos (by norm_num) (pow_pos hB.G_pos 2)⟩
  exact UB.natCeil_log hX hX0 4 (by norm_num)

end Bill

end BcoDim.Main
