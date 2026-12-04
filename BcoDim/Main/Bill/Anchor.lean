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
# The first link's row of the bill

The anchor's horizon `n₁ = ⌈C_hor n³ L⁸/h₁²⌉`, `L = log(2n/h₁) ∈ [ℓ/2, 2ℓ]`, `h₁ = C₁ h/2 ≍ n^{1/9} G`: it lies
between `c n^{25/9} G^{-2} ℓ⁸` and `C n^{25/9} G^{-2} ℓ⁸`. The first link's bill
`topBL = (1 + C_w log²(2/δ₁)/(h₁² n₁))(h₁ n₁/2 + 12)` has its first factor bounded (`h₁² n₁ ≥ C_hor n³ L⁸`) and
`h₁ n₁ ≤ C_hor n³ L⁸/h₁ + h₁`, so `G·topBL ≲ n^{26/9} ℓ⁸`; its failure `topP1 = C_w/n₁ + (G/n)² ≲ n^{-2} G²`.
-/

open Real

namespace BcoDim.Main

namespace Bill

variable {I : Inputs} (h : Hyp I)
include h

theorem ub_h1 : UB I (fun P => P.h1) (1 / 9) 1 0 := by
  have hA := h.valid.abs
  refine ((ub_h h).const_mul (I.A.C1 / 2) (by have := hA.C1_pos; positivity)).of_eq ?_
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show P.A.C1 * P.h / 2 = _
  rw [hP.inp]; ring

theorem lb_h1 : LB I (fun P => P.h1) (1 / 9) 1 0 := by
  have hA := h.valid.abs
  refine ((lb_h h).const_mul (I.A.C1 / 2) (by have := hA.C1_pos; positivity)).of_eq ?_
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show P.A.C1 * P.h / 2 = _
  rw [hP.inp]; ring

omit h in
/-- The anchor's horizon, unfolded. -/
theorem anchor_n1_def (P : Point) :
    P.n1 = ⌈P.Chor * (P.n : ℝ) ^ 3 * log (2 * P.n / P.h1) ^ 8 / P.h1 ^ 2⌉₊ := rfl

/-- `log(2n/h₁)` is at most `2ℓ`. -/
theorem anchor_L_ub : UB I (fun P => log (2 * P.n / P.h1)) 0 0 1 := by
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine ((UB.ell (I := I)).const_mul 2 (by norm_num)).of_le (facts_mono hF fun P hP => ?_)
  have := hP.pos.L_ge
  have := hP.pos.L_le
  have := hP.pos.ell_ge
  constructor <;> linarith

/-- `log(2n/h₁)` is at least `ℓ/2`. -/
theorem anchor_L_lb : LB I (fun P => log (2 * P.n / P.h1)) 0 0 1 := by
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine ((LB.ell (I := I)).const_mul (1 / 2) (by norm_num)).of_le (facts_mono hF fun P hP => ?_)
  have := hP.pos.L_ge
  linarith

/-- The inside of the anchor's horizon, `C_hor n³ L⁸/h₁²`, at the upper order. -/
theorem anchor_X_ub :
    UB I (fun P => I.Chor * (P.n : ℝ) ^ 3 * log (2 * P.n / P.h1) ^ 8 / P.h1 ^ 2) (25 / 9) (-2) 8 := by
  have hC := h.valid.Chor_pos.le
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  have h0 : UB I (fun P => I.Chor * ((P.n : ℝ) ^ 3 * log (2 * P.n / P.h1) ^ 8) / P.h1 ^ 2) (25 / 9) (-2) 8 :=
    (((((UB.n (I := I)).pow 3).mul ((anchor_L_ub h).pow 8)).const_mul I.Chor hC).div ((lb_h1 h).pow 2)).congr
      (by norm_num) (by norm_num) (by norm_num)
  exact h0.of_eq (facts_mono hF fun P _ => by ring)

/-- The inside of the anchor's horizon, `C_hor n³ L⁸/h₁²`, at the lower order. -/
theorem anchor_X_lb :
    LB I (fun P => I.Chor * (P.n : ℝ) ^ 3 * log (2 * P.n / P.h1) ^ 8 / P.h1 ^ 2) (25 / 9) (-2) 8 := by
  have hC := h.valid.Chor_pos
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  have h0 : LB I (fun P => I.Chor * ((P.n : ℝ) ^ 3 * log (2 * P.n / P.h1) ^ 8) / P.h1 ^ 2) (25 / 9) (-2) 8 :=
    (((((LB.n (I := I)).pow 3).mul ((anchor_L_lb h).pow 8)).const_mul I.Chor hC).div ((ub_h1 h).pow 2)
      (facts_mono hF fun P hP => pow_pos hP.pos.h1_pos 2)).congr (by norm_num) (by norm_num) (by norm_num)
  exact h0.of_eq (facts_mono hF fun P _ => by ring)

theorem ub_n1 : UB I (fun P => (P.n1 : ℝ)) (25 / 9) (-2) 8 := by
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  exact (UB.natCeil (anchor_X_ub h) (by norm_num) (by norm_num) (by norm_num)).of_eq
    (facts_mono hF fun P hP => by rw [anchor_n1_def, hP.inp])

theorem lb_n1 : LB I (fun P => (P.n1 : ℝ)) (25 / 9) (-2) 8 := by
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine (anchor_X_lb h).of_le (facts_mono hF fun P hP => ?_)
  rw [anchor_n1_def, hP.inp]
  exact Nat.le_ceil _

omit h in
/-- `log(2/δ₁) = log 2 + 2ℓ`, since `2/δ₁ = 2 (n/G)²`. -/
theorem anchor_log_delta (P : Point) (hB : Base P) : log (2 / topδ1 P) = log 2 + 2 * P.ell := by
  have hn := hB.n_pos
  have hG := hB.G_pos
  show log (2 / (P.G / P.n) ^ 2) = log 2 + 2 * log (P.n / P.G)
  have e : 2 / ((P.G : ℝ) / P.n) ^ 2 = 2 * ((P.n : ℝ) / P.G) ^ 2 := by
    field_simp
  rw [e, log_mul (by norm_num) (pow_pos (div_pos hn hG) 2).ne', log_pow]
  push_cast
  ring

omit h in
/-- `0 ≤ log(2/δ₁) ≤ 3ℓ`. -/
theorem anchor_log_bd (P : Point) (hB : Base P) : 0 ≤ log (2 / topδ1 P) ∧ log (2 / topδ1 P) ≤ 3 * P.ell := by
  rw [anchor_log_delta P hB]
  have h2 := Real.log_two_lt_d9
  have h0 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have := hB.ell_ge
  constructor <;> linarith

/-- `C_w log²(2/δ₁)` is at most a constant times `ℓ²`. -/
theorem anchor_Cwlog_ub : UB I (fun P => P.Cw * log (2 / topδ1 P) ^ 2) 0 0 2 := by
  have hCw := h.valid.Cw_nonneg
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  have h9 : UB I (fun P => 9 * I.Cw * P.ell ^ 2) 0 0 2 :=
    (((UB.ell (I := I)).pow 2).const_mul (9 * I.Cw) (mul_nonneg (by norm_num) hCw)).congr
      (by norm_num) (by norm_num) (by norm_num)
  refine h9.of_le (facts_mono hF fun P hP => ?_)
  have hc : P.Cw = I.Cw := by rw [hP.inp]
  have hl := anchor_log_bd P hP.base
  have hsq : log (2 / topδ1 P) ^ 2 ≤ (3 * P.ell) ^ 2 := pow_le_pow_left₀ hl.1 hl.2 2
  rw [hc]
  exact ⟨mul_nonneg hCw (sq_nonneg _), by nlinarith⟩

theorem ub_topBL_row : UB I (fun P => P.G * topBL P) (26 / 9) 0 8 := by
  have hCw := h.valid.Cw_nonneg
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  -- the first factor `1 + C_w log²(2/δ₁)/(h₁² n₁)` is bounded
  have hF0 : UB I (fun P => P.Cw * log (2 / topδ1 P) ^ 2 / (P.h1 ^ 2 * P.n1)) (-3) 0 (-6) := by
    have hY : LB I (fun P => P.h1 ^ 2 * P.n1) 3 0 8 :=
      (((lb_h1 h).pow 2).mul (lb_n1 h)).congr (by norm_num) (by norm_num) (by norm_num)
    exact (((anchor_Cwlog_ub h).div hY)).congr (by norm_num) (by norm_num) (by norm_num)
  have hF1 : UB I (fun P => 1 + P.Cw * log (2 / topδ1 P) ^ 2 / (P.h1 ^ 2 * P.n1)) 0 0 0 :=
    (UB.const (I := I) 1 zero_le_one).add (hF0.weaken' (by norm_num) (by norm_num) (by norm_num))
  -- link 1's bill `h₁ n₁/2 + 12`, times `G`
  have hA : UB I (fun P => P.G * P.h1 * P.n1) (26 / 9) 0 8 :=
    (((UB.G (I := I)).mul (ub_h1 h)).mul (ub_n1 h)).congr (by norm_num) (by norm_num) (by norm_num)
  have hB12 : UB I (fun P => 12 * P.G) (26 / 9) 0 8 :=
    ((UB.G (I := I)).const_mul 12 (by norm_num)).weaken' (by norm_num) (by norm_num) (by norm_num)
  have hR : UB I (fun P => P.G * (P.h1 * P.n1 / 2 + 12)) (26 / 9) 0 8 := by
    refine (hA.add hB12).of_le (facts_mono hF fun P hP => ?_)
    have hG := hP.base.G_pos
    have hh := hP.pos.h1_pos
    have hn : (0 : ℝ) ≤ P.n1 := Nat.cast_nonneg _
    have hp : 0 ≤ P.G * P.h1 * P.n1 := mul_nonneg (mul_nonneg hG.le hh.le) hn
    have hk : P.G * (P.h1 * P.n1 / 2 + 12) = (1 / 2) * (P.G * P.h1 * P.n1) + 12 * P.G := by ring
    constructor <;> linarith [hk]
  have hT : UB I (fun P => (1 + P.Cw * log (2 / topδ1 P) ^ 2 / (P.h1 ^ 2 * P.n1)) *
      (P.G * (P.h1 * P.n1 / 2 + 12))) (26 / 9) 0 8 :=
    (hF1.mul hR).congr (by norm_num) (by norm_num) (by norm_num)
  exact hT.of_eq (facts_mono hF fun P _ => by unfold topBL; ring)

theorem ub_topP1 : UB I (fun P => topP1 P) (-2) 2 0 := by
  have hCw := h.valid.Cw_nonneg
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  have hq1 : UB I (fun P => I.Cw / (P.n1 : ℝ)) (-25 / 9) 2 (-8) :=
    ((UB.const (I := I) I.Cw hCw).div (lb_n1 h)).congr (by norm_num) (by norm_num) (by norm_num)
  have hq2 : UB I (fun P => P.G ^ 2 / (P.n : ℝ) ^ 2) (-2) 2 0 :=
    (((UB.G (I := I)).pow 2).div ((LB.n (I := I)).pow 2)).congr (by norm_num) (by norm_num) (by norm_num)
  have hs : UB I (fun P => I.Cw / (P.n1 : ℝ) + P.G ^ 2 / (P.n : ℝ) ^ 2) (-2) 2 0 :=
    hq1.add' hq2 (a'' := -2) (b'' := 2) (j'' := 0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  refine hs.of_eq (facts_mono hF fun P hP => ?_)
  have hc : P.Cw = I.Cw := by rw [hP.inp]
  show P.Cw / (P.n1 : ℝ) + (P.G / P.n) ^ 2 = _
  rw [hc, div_pow]

end Bill

end BcoDim.Main
