/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Bill.Base
public import BcoDim.Solve.HypBill

@[expose] public section

/-!
# The solves' rows of the bill

The orders of the peel's and the solve's parameters (`a = a_w`), through the identities `λ'/κ_f = C_B h/τ₀`,
`λ'²/κ_f = A' n C_B² h/τ₀²` and `λ'²/(κ_f ε) = C_B h D²/(c_s τ₀²)`:

* `A' ≍ n^{1/2}` up to `ℓ^{2a + 11/2}` above and `ℓ^{-2a - 3/2}` below, `ε ≳ n^{-1/2} ℓ^{-2a - 11/2}`,
  `c_max ≲ n^{-1} G`, the slope `λ'²/κ_f ≲ n^{29/18} G^{-1} ℓ^{2a + 11/2}`;
* the levels `levGood ≲ n^{1/9} G ℓ⁸` (on the good event) and `levAdm ≲ n^{5/18} G ℓ^{2a + 13/2}` (an admissible input),
  the discarded parts `d_good ≲ n^{-2/3} G ℓ^{a + 11/4}` and `d_bad ≲ n^{-5/9} G^{1/2} ℓ^{a + 11/4}`, the radius `ρ_v`;
* the target `t_ς = σ̂² G²/(R₀² K) ≍ n^{-5/3} G²`, the levels `2^{L_sv} ≲ n^{1/3} ℓ^{a + 9/2}`, `L_sv ≲ ℓ`, the
  oracle's bound `G₂ ≲ n^{7/18}`, the batch `N₀ ≲ n^{22/9} G^{-2} ℓ^{2a + 13/2}`, the vote `m_sv ≲ ℓ`.

The rows: `G K c_Vg ≲ n^{26/9} ℓ^{4a + 16}` (the levels' term and term B at `n^{26/9}`, term A at `n^{49/18}`), the
sign term's coefficient `G c_Vz (2G/γ_a) ≲ n^{49/18} ℓ^{4a + 14}`, the solve at an admissible input
`c_Vb ≲ n^{49/18} G^{-1} ℓ^{4a + 14}`, and the solves' plays `K · 2 N₀ (m_sv + 2^{L_sv}) ≲ n^{28/9} G^{-2} ℓ^{3a + 23/2}`.
-/

open Real

namespace BcoDim.Main

namespace Bill

variable {I : Inputs} (h : Hyp I)
include h

/-! ### The peel's parameters -/

/-- `A' = R₀² K b_F/(win c_W n C_B)`. -/
theorem ub_Ap : UB I (fun P => P.Ap) (1 / 2) 0 (2 * I.aw + 11 / 2) := by
  have hA := h.valid.abs
  have := hA.win_pos
  have := hA.cW_pos
  have := hA.CB_pos
  refine ((((((ub_R0 h).pow 2).mul (ub_K h)).mul (ub_bF h)).div
    (LB.n.const_mul (I.A.win * I.A.cW * I.A.CB) (by positivity))).of_eq ?_).congr
    (by norm_num) (by norm_num) (by push_cast; ring)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show P.R0 ^ 2 * P.K * P.bF / (P.A.win * P.A.cW * P.n * P.A.CB) = _
  rw [hP.inp]; ring

theorem lb_Ap : LB I (fun P => P.Ap) (1 / 2) 0 (-2 * I.aw - 3 / 2) := by
  have hA := h.valid.abs
  have := hA.win_pos
  have := hA.cW_pos
  have := hA.CB_pos
  refine ((((((lb_R0 h).pow 2).mul (lb_K h)).mul (lb_bF h)).div
    (UB.n.const_mul (I.A.win * I.A.cW * I.A.CB) (by positivity))
    (((LB.n (I := I)).const_mul (I.A.win * I.A.cW * I.A.CB) (by positivity)).pos)).of_eq ?_).congr
    (by norm_num) (by norm_num) (by push_cast; ring)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show P.R0 ^ 2 * P.K * P.bF / (P.A.win * P.A.cW * P.n * P.A.CB) = _
  rw [hP.inp]; ring

/-- The slope `λ'²/κ_f = A' n C_B² h/τ₀²`. -/
theorem slope_eq : I.Eventually fun P => Base P →
    P.count.lam ^ 2 / P.count.κf = P.Ap * P.n * I.A.CB ^ 2 * P.h / P.τ0 ^ 2 := by
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  have hn := hP.base.n_pos
  have := hP.pos.Ap_pos
  have := hP.pos.h_pos
  have hτ : 0 < P.τ0 := hP.valid.peel.τ0_pos
  show (P.Ap * P.n * P.A.CB / P.τ0) ^ 2 / (P.Ap * P.n / P.h) = _
  rw [hP.inp]
  field_simp

theorem ub_slope : UB I (fun P => P.count.lam ^ 2 / P.count.κf) (29 / 18) (-1) (2 * I.aw + 11 / 2) := by
  have hA := h.valid.abs
  have := hA.CB_pos
  refine (((((ub_Ap h).mul UB.n).mul (ub_h h)).const_mul (I.A.CB ^ 2) (by positivity)).div
    ((lb_τ0 h).pow 2)).of_eq ?_ |>.congr (by norm_num) (by norm_num) (by push_cast; ring)
  refine (slope_eq h).mono fun P h1 hB => ?_
  rw [h1 hB]; ring

/-- `λ' = A' n C_B/τ₀`. -/
theorem ub_lam : UB I (fun P => P.count.lam) (3 / 2) (-1) (2 * I.aw + 11 / 2) := by
  have hA := h.valid.abs
  have := hA.CB_pos
  refine ((((ub_Ap h).mul UB.n).const_mul I.A.CB (by positivity)).div (lb_τ0 h)).of_eq ?_ |>.congr
    (by norm_num) (by norm_num) (by ring)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show P.Ap * P.n * P.A.CB / P.τ0 = _
  rw [hP.inp]; ring

theorem lb_lam : LB I (fun P => P.count.lam) (3 / 2) (-1) (-2 * I.aw - 3 / 2) := by
  have hA := h.valid.abs
  have := hA.CB_pos
  refine ((((lb_Ap h).mul LB.n).const_mul I.A.CB (by positivity)).div (ub_τ0 h) (lb_τ0 h).pos).of_eq ?_ |>.congr
    (by norm_num) (by norm_num) (by ring)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show P.Ap * P.n * P.A.CB / P.τ0 = _
  rw [hP.inp]; ring

/-- `κ_f = A' n/h`. -/
theorem ub_κf : UB I (fun P => P.count.κf) (25 / 18) (-1) (2 * I.aw + 11 / 2) :=
  (((ub_Ap h).mul UB.n).div (lb_h h)).of_eq ⟨0, fun _ _ _ _ _ => rfl⟩ |>.congr (by norm_num) (by norm_num) (by ring)

theorem lb_κf : LB I (fun P => P.count.κf) (25 / 18) (-1) (-2 * I.aw - 3 / 2) :=
  (((lb_Ap h).mul LB.n).div (ub_h h) (lb_h h).pos).of_eq ⟨0, fun _ _ _ _ _ => rfl⟩ |>.congr
    (by norm_num) (by norm_num) (by ring)

/-- `ε = c_s C_B A' n/D²`. -/
theorem lb_ε : LB I (fun P => P.count.ε) (-1 / 2) 0 (-2 * I.aw - 11 / 2) := by
  have hA := h.valid.abs
  have := hA.CB_pos
  have := hA.cs_pos
  refine ((((lb_Ap h).mul LB.n).const_mul (I.A.cs * I.A.CB) (by positivity)).div ((ub_D h).pow 2)
    ((lb_D h).pow 2).pos).of_eq ?_ |>.congr (by norm_num) (by norm_num) (by push_cast; ring)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show P.A.cs * P.A.CB * P.Ap * P.n / P.D ^ 2 = _
  rw [hP.inp]; ring

/-- `η = c' h/D₁`. -/
theorem solve_ub_η : UB I (fun P => P.η) (-8 / 9) 1 0 := by
  have hA := h.valid.abs
  have := hA.cp_pos
  refine (((ub_h h).const_mul I.A.cp (by positivity)).div (lb_D1 h)).of_eq ?_ |>.congr
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show P.A.cp * P.h / P.D1 = _
  rw [hP.inp]

/-- `c_max = (τ₀/(C_B h)) clip η`. -/
theorem ub_cmax : UB I (fun P => P.count.cmax) (-1) 1 0 := by
  have hA := h.valid.abs
  have := hA.CB_pos
  have := hA.two_le_clip
  refine (((ub_τ0 h).div ((lb_h h).const_mul I.A.CB (by positivity))).mul
    ((solve_ub_η h).const_mul I.A.clip (by linarith))).of_eq ?_ |>.congr (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show P.τ0 / (P.A.CB * P.h) * (P.A.clip * P.η) = _
  rw [hP.inp]

/-- `a_max = abortS G/R₀`. -/
theorem ub_amax : UB I (fun P => P.count.amax) (-2 / 3) 1 (1 / 2) := by
  have hA := h.valid.abs
  have := hA.abortS_pos
  refine ((UB.G.const_mul I.A.abortS (by positivity)).div (lb_R0 h)).of_eq ?_ |>.congr
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show P.A.abortS * P.G / P.R0 = _
  rw [hP.inp]

/-- `1 - ρ ≥ 1/2`. -/
theorem lb_one_sub_ρ : LB I (fun P => 1 - P.count.ρ) 0 0 0 := by
  refine (LB.const (I := I) (1 / 2) (by norm_num)).of_le ?_
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  have := hP.valid.peel.ρ_le
  show 1 / 2 ≤ 1 - P.peel.ρ
  linarith

/-- `R = 2D`. -/
theorem lb_peelR : LB I (fun P => P.count.R) 1 0 0 :=
  ((lb_D h).const_mul 2 (by norm_num)).of_eq ⟨0, fun _ _ _ _ _ => rfl⟩

/-- The factor `c_max + 2 b_F G/R + b_S G/D`. -/
theorem ub_levX : UB I (fun P => P.count.cmax + (2 * P.count.bF * P.count.G / P.count.R +
    P.count.bS * P.count.G / P.count.D)) (-1) 1 2 := by
  have q2 := ((((ub_bF h).mul UB.G).const_mul 2 (by norm_num)).div (lb_peelR h))
  have q3 := (((ub_bS h).mul UB.G).div (lb_D h))
  refine ((ub_cmax h).add' (q2.add' q3 (a'' := -1) (b'' := 1) (j'' := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).of_eq ⟨0, fun _ _ _ _ _ => by simp only [mul_assoc]; rfl⟩

/-- The level on the good event, `lo C₁ h + (λ'²/(κ_f (1 - ρ)))(2 b_F G/λ' + (c_max + 2 b_F G/R + b_S G/D)²/(2ε))`. -/
theorem ub_levGood : UB I (fun P => Solve.levGood P.count) (1 / 9) 1 (8 * I.aw + 22) := by
  have hA := h.valid.abs
  have hlo : 0 ≤ I.A.lo := by have := hA.lo_ge; have := hA.one_lt_vTest; linarith
  have ha : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
  have p1 := (ub_h h).const_mul (I.A.lo * I.A.C1) (mul_nonneg hlo hA.C1_pos.le)
  have p2 := ((ub_lam h).pow 2).div ((lb_κf h).mul (lb_one_sub_ρ h))
  have p3 := (((ub_bF h).mul UB.G).const_mul 2 (by norm_num)).div (lb_lam h)
  have p4 := ((ub_levX h).pow 2).div ((lb_ε h).const_mul 2 (by norm_num))
  have p34 := p3.add' p4 (a'' := -3 / 2) (b'' := 2) (j'' := 2 * I.aw + 19 / 2) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by push_cast; linarith)
  have p234 := p2.mul p34
  refine (p1.add' p234 (a'' := 1 / 9) (b'' := 1) (j'' := 8 * I.aw + 22) (by norm_num) (by norm_num) (by linarith)
    (by norm_num) (by norm_num) (by push_cast; linarith)).of_eq ?_
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  have e1 : P.count.lo = I.A.lo := by rw [← hP.inp]; rfl
  have e2 : P.count.C1 = I.A.C1 := by rw [← hP.inp]; rfl
  have e3 : P.count.h = P.h := rfl
  have e4 : P.count.bF = P.bF := rfl
  have e5 : P.count.G = P.G := rfl
  unfold Solve.levGood
  simp only [e1, e2, e3, e4, e5]
  ring

/-- `lo C₁ h`. -/
theorem ub_loC1h : UB I (fun P => P.count.lo * (P.count.C1 * P.count.h)) (1 / 9) 1 0 := by
  have hA := h.valid.abs
  have hlo : 0 ≤ I.A.lo := by have := hA.lo_ge; have := hA.one_lt_vTest; linarith
  refine ((ub_h h).const_mul (I.A.lo * I.A.C1) (mul_nonneg hlo hA.C1_pos.le)).of_eq ?_
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  have e1 : P.count.lo = I.A.lo := by rw [← hP.inp]; rfl
  have e2 : P.count.C1 = I.A.C1 := by rw [← hP.inp]; rfl
  rw [e1, e2]
  show I.A.lo * (I.A.C1 * P.h) = I.A.lo * I.A.C1 * P.h
  ring

/-- The level of an admissible input, `lo C₁ h + (λ'²/κ_f)(a_max²/2 + c_max²/(2ε))`. -/
theorem ub_levAdm : UB I (fun P => Solve.levAdm P.count) (5 / 18) 1 (8 * I.aw + 18) := by
  have ha : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
  have q := ((ub_lam h).pow 2).div (lb_κf h)
  have r1 := ((ub_amax h).pow 2).div (LB.const (I := I) 2 (by norm_num))
  have r2 := ((ub_cmax h).pow 2).div ((lb_ε h).const_mul 2 (by norm_num))
  have r := r1.add' r2 (a'' := -4 / 3) (b'' := 2) (j'' := 2 * I.aw + 11 / 2) (by norm_num) (by norm_num)
    (by push_cast; linarith) (by norm_num) (by norm_num) (by push_cast; linarith)
  refine ((ub_loC1h h).add' (q.mul r) (a'' := 5 / 18) (b'' := 1) (j'' := 8 * I.aw + 18) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by push_cast; linarith)).of_eq ⟨0, fun _ _ _ _ _ => ?_⟩
  unfold Solve.levAdm
  ring

/-- The discarded part on the good event,
`d_good = (a_max² + c_max²/ε + 2 (κ_f/λ'²) lo C₁ h)^{1/2}`. -/
theorem ub_dGood : UB I (fun P => Solve.dGood P.count) (-2 / 3) 1 (3 * I.aw + 17 / 4) := by
  have ha : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
  have s1 := (ub_amax h).pow 2
  have s2 := ((ub_cmax h).pow 2).div (lb_ε h)
  have s3 := (((ub_κf h).div ((lb_lam h).pow 2)).const_mul 2 (by norm_num)).mul (ub_loC1h h)
  have s := (s1.add' s2 (a'' := -4 / 3) (b'' := 2) (j'' := 6 * I.aw + 17 / 2) (by norm_num) (by norm_num)
    (by push_cast; linarith) (by norm_num) (by norm_num) (by push_cast; linarith)).add'
    s3 (a'' := -4 / 3) (b'' := 2) (j'' := 6 * I.aw + 17 / 2) (by norm_num) (by norm_num) (by linarith)
    (by norm_num) (by norm_num) (by push_cast; linarith)
  refine (s.sqrt.congr (by norm_num) (by norm_num) (by ring)).of_eq ⟨0, fun _ _ _ _ _ => ?_⟩
  unfold Solve.dGood
  congr 1

/-- The level of a bad origin, `ℓ_bad = C₁ h + Λ ρ_o D₁ ≲ n^{1/2} ℓ²`. -/
theorem ub_ellBad : UB I (fun P => P.ellBad) (1 / 2) 0 2 := by
  have hA := h.valid.abs
  have hρ := solve_rho_nonneg I.A hA
  have t1 := ((ub_h h).const_mul I.A.C1 hA.C1_pos.le).weaken' (a' := 1 / 2) (b' := 0) (j' := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have t2 := (((ub_Λ h).const_mul I.A.ρo hρ).mul (ub_D1 h)).congr (a' := 1 / 2) (b' := 0) (j' := 2)
    (by norm_num) (by norm_num) (by norm_num)
  refine (t1.add t2).of_eq ?_
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show P.A.C1 * P.h + P.Λ * P.A.ρo * P.D1 = _
  rw [hP.inp]; ring

/-- The discarded part on every path,
`d_bad = (a_max² + c_max²/ε + 2 ℓ_bad κ_f/λ'²)^{1/2} ≲ n^{-5/9} G^{1/2} ℓ^{3a + 21/4}`. -/
theorem ub_dbad : UB I (fun P => P.dbad) (-5 / 9) (1 / 2) (3 * I.aw + 21 / 4) := by
  have ha : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
  have s1 := ((ub_amax h).pow 2).weakenG (b' := 1) (by norm_num)
  have s2 := (((ub_cmax h).pow 2).div (lb_ε h)).weakenG (b' := 1) (by norm_num)
  have s3 := (((ub_ellBad h).const_mul 2 (by norm_num)).mul (ub_κf h)).div ((lb_lam h).pow 2)
  have s := (s1.add' s2 (a'' := -10 / 9) (b'' := 1) (j'' := 6 * I.aw + 21 / 2) (by norm_num) (by norm_num)
    (by push_cast; linarith) (by norm_num) (by norm_num) (by push_cast; linarith)).add'
    s3 (a'' := -10 / 9) (b'' := 1) (j'' := 6 * I.aw + 21 / 2) (by norm_num) (by norm_num) (by linarith)
    (by norm_num) (by norm_num) (by push_cast; linarith)
  refine (s.sqrt.congr (by norm_num) (by norm_num) (by ring)).of_eq ⟨0, fun _ _ _ _ _ => ?_⟩
  show √(_) = √(_)
  congr 1

/-- The radius of the solve's solution, `ρ_v = a_max + d_bad`. -/
theorem ub_ρv : UB I (fun P => P.solve.ρv) (-5 / 9) (1 / 2) (3 * I.aw + 21 / 4) := by
  have ha : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
  have s1 := (ub_amax h).weakenG (b' := 1 / 2) (by norm_num)
  exact (s1.add' (ub_dbad h) (a'' := -5 / 9) (b'' := 1 / 2) (j'' := 3 * I.aw + 21 / 4) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by norm_num)).of_eq ⟨0, fun _ _ _ _ _ => rfl⟩

end Bill

end BcoDim.Main
