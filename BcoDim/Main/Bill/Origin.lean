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
# The origin's row of the bill

The orders of the origin's parameters, `a = a_w`: `η ≍ n^{-8/9} G` (up to `ℓ^{-2}` below), `m₁, S, J ≲ ℓ`, the descent's
horizon `T⋆ ≲ n^{25/9} G^{-2} ℓ⁷` (from `T⋆ ≤ 2A log(2A + 1) + 2B + 2` when `A log(1 + T) + B ≤ T` defines it),
`N_g ≲ n^{41/18} G^{-2} ℓ⁴`, `N_v ≲ G^{-2}`; the origin's bill `G·topBO ≲ n^{26/9} ℓ⁹` and its plays
`topNO ≲ n^{25/9} G^{-2} ℓ⁹`.
-/

open Real

namespace BcoDim.Main

namespace Bill

/-- `m₁` as the natural ceiling of `(1/log(16/3)) log(2n²/G)`. -/
theorem origin_m1_eq (P : Point) :
    P.m1 = ⌈1 / log (16 / 3) * log (2 * (P.n : ℝ) ^ 2 / P.G)⌉₊ := by
  show ⌈log (2 / (P.G / (P.n : ℝ) ^ 2)) / log (16 / 3)⌉₊ = _
  congr 1
  rw [div_div_eq_mul_div]
  ring

/-- At a point of the range, `m₁ ≥ 1`. -/
theorem origin_m1_pos (P : Point) (hB : Base P) : 1 ≤ P.m1 := by
  have hn : (1 : ℝ) ≤ (P.n : ℝ) ^ 2 := one_le_pow₀ hB.one_le_n
  have hδ : P.δo ≤ 1 := by
    show P.G / (P.n : ℝ) ^ 2 ≤ 1
    rw [div_le_one (pow_pos hB.n_pos 2)]
    linarith [hB.G_le_one]
  have hδ0 : 0 < P.δo := div_pos hB.G_pos (pow_pos hB.n_pos 2)
  have hx : 0 < Real.log (2 / P.δo) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hL : 0 < Real.log (16 / 3 : ℝ) := Real.log_pos (by norm_num)
  have : 0 < P.m1 := Nat.ceil_pos.mpr (div_pos hx hL)
  exact this

/-- The descent's horizon: for `A, B ≥ 0` the natural `T₀ = ⌈2A log(2A+1) + 2B + 1⌉₊` satisfies
`A log(1 + T₀) + B ≤ T₀` and `T₀ ≤ 2A log(2A+1) + 2B + 2`. -/
theorem origin_horizon_le (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ T : ℕ, A * log (1 + T) + B ≤ T ∧ (T : ℝ) ≤ 2 * A * log (2 * A + 1) + 2 * B + 2 := by
  have hc : 0 < 2 * A + 1 := by linarith
  have hlog0 : 0 ≤ log (2 * A + 1) := Real.log_nonneg (by linarith)
  have hx0 : 0 ≤ 2 * A * log (2 * A + 1) + 2 * B + 1 := by
    have : 0 ≤ 2 * A * log (2 * A + 1) := mul_nonneg (by linarith) hlog0
    linarith
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌈2 * A * log (2 * A + 1) + 2 * B + 1⌉₊ := ⟨_, rfl⟩
  have hTx : 2 * A * log (2 * A + 1) + 2 * B + 1 ≤ (T : ℝ) := by rw [hT]; exact Nat.le_ceil _
  have hTx' : (T : ℝ) < 2 * A * log (2 * A + 1) + 2 * B + 1 + 1 := by
    rw [hT]; exact Nat.ceil_lt_add_one hx0
  refine ⟨T, ?_, by linarith⟩
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hy : 0 < 1 + (T : ℝ) := by linarith
  have hl : log (1 + (T : ℝ)) ≤ log (2 * A + 1) + (1 + (T : ℝ)) / (2 * A + 1) - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy hc)
    rw [Real.log_div hy.ne' hc.ne'] at h1
    linarith
  have hfrac : A * ((1 + (T : ℝ)) / (2 * A + 1)) ≤ (1 + (T : ℝ)) / 2 := by
    have h2 : A / (2 * A + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ hc]; linarith
    have e : A * ((1 + (T : ℝ)) / (2 * A + 1)) = A / (2 * A + 1) * (1 + (T : ℝ)) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right h2 hy.le
    linarith
  have hmul := mul_le_mul_of_nonneg_left hl hA
  nlinarith

theorem origin_δo_pos (P : Point) (hB : Base P) : 0 < P.δo :=
  div_pos hB.G_pos (pow_pos hB.n_pos 2)

/-- The argument of the natural logarithm in `J`: `4 m₁/δ_o > 0`. -/
theorem origin_J_arg_pos (P : Point) (hB : Base P) : 0 < 4 * (P.m1 : ℝ) / P.δo := by
  have h1 : (1 : ℝ) ≤ P.m1 := by exact_mod_cast origin_m1_pos P hB
  exact div_pos (by linarith) (origin_δo_pos P hB)

/-- The descent's horizon `T⋆` (the sInf of its set) is at most `2A log(2A+1) + 2B + 2` for the coefficients
`A = 2304 S² (4 n v₂/η²)` and `B = 23168 S² (β C₁ h/η²) + 2560`. -/
theorem origin_Tst_bound (P : Point)
    (hA0 : 0 ≤ 2304 * (P.SD : ℝ) ^ 2 * (4 * (P.n : ℝ) * P.v2 / P.η ^ 2))
    (hB0 : 0 ≤ 23168 * (P.SD : ℝ) ^ 2 * (P.βD * (P.A.C1 * P.h) / P.η ^ 2) + 2560) :
    (P.Tst : ℝ) ≤ 2 * (2304 * (P.SD : ℝ) ^ 2 * (4 * (P.n : ℝ) * P.v2 / P.η ^ 2)) *
        log (2 * (2304 * (P.SD : ℝ) ^ 2 * (4 * (P.n : ℝ) * P.v2 / P.η ^ 2)) + 1) +
      2 * (23168 * (P.SD : ℝ) ^ 2 * (P.βD * (P.A.C1 * P.h) / P.η ^ 2) + 2560) + 2 := by
  obtain ⟨T₀, h1, h2⟩ := origin_horizon_le _ _ hA0 hB0
  have hmem : T₀ ∈ {T : ℕ | 2304 * (P.SD : ℝ) ^ 2 * (4 * (P.n : ℝ) * P.v2 / P.η ^ 2) * log (1 + T) +
      23168 * (P.SD : ℝ) ^ 2 * (P.βD * (P.A.C1 * P.h) / P.η ^ 2) + 2560 ≤ T} := by
    simp only [Set.mem_ofPred_eq]
    linarith
  have hle : P.Tst ≤ T₀ := Nat.sInf_le hmem
  have hle' : (P.Tst : ℝ) ≤ T₀ := by exact_mod_cast hle
  linarith

variable {I : Inputs} (h : Hyp I)
include h

theorem ub_η : UB I (fun P => P.η) (-8 / 9) 1 0 := by
  have hA := h.valid.abs
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine ((((ub_h h).const_mul I.A.cp hA.cp_pos.le).div (lb_D1 h)).congr (by norm_num) (by norm_num)
    (by norm_num)).of_eq ?_
  refine facts_mono hF fun P hP => ?_
  show P.A.cp * P.h / P.D1 = I.A.cp * P.h / P.D1
  rw [hP.inp]

theorem lb_η : LB I (fun P => P.η) (-8 / 9) 1 (-2) := by
  have hA := h.valid.abs
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine ((((lb_h h).const_mul I.A.cp hA.cp_pos).div (ub_D1 h) (lb_D1 h).pos).congr (by norm_num) (by norm_num)
    (by norm_num)).of_eq ?_
  refine facts_mono hF fun P hP => ?_
  show P.A.cp * P.h / P.D1 = I.A.cp * P.h / P.D1
  rw [hP.inp]

omit h in
/-- `(P.n)^2` as an upper bound. -/
theorem origin_ub_nsq : UB I (fun P => (P.n : ℝ) ^ 2) 2 0 0 :=
  ((UB.n (I := I)).pow 2).congr (by norm_num) (by norm_num) (by norm_num)

omit h in
/-- `δ_o = G/n²` as a lower bound. -/
theorem origin_lb_δo : LB I (fun P => P.δo) (-2) 1 0 := by
  have hY0 : I.Eventually fun P => Base P → 0 < (P.n : ℝ) ^ 2 :=
    ⟨0, fun _ _ _ _ hB => by have := hB.n_pos; positivity⟩
  exact (((LB.G (I := I)).div (origin_ub_nsq (I := I)) hY0).congr (by norm_num) (by norm_num) (by norm_num)).of_eq
    ⟨0, fun _ _ _ _ _ => rfl⟩

omit h in
theorem ub_m1 : UB I (fun P => (P.m1 : ℝ)) 0 0 1 := by
  have hX : UB I (fun P => 2 * (P.n : ℝ) ^ 2 / P.G) 2 (-1) 0 :=
    (((origin_ub_nsq (I := I)).const_mul 2 (by norm_num)).div (LB.G (I := I))).congr (by norm_num) (by norm_num)
      (by norm_num)
  have hX0 : I.Eventually fun P => Base P → 0 < 2 * (P.n : ℝ) ^ 2 / P.G := by
    refine ⟨0, fun _ _ _ _ hB => ?_⟩
    have := hB.n_pos
    have := hB.G_pos
    positivity
  refine (hX.natCeil_log hX0 (1 / log (16 / 3)) (by
    have : 0 < log (16 / 3 : ℝ) := Real.log_pos (by norm_num)
    positivity)).of_eq ⟨0, fun _ _ _ _ _ => ?_⟩
  rw [origin_m1_eq]

theorem origin_ub_dMean : UB I (fun P => P.A.dMean) 0 0 0 := by
  have hA := h.valid.abs
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine (UB.const (I := I) I.A.dMean (by linarith [hA.dMean_ge])).of_eq ?_
  refine facts_mono hF fun P hP => ?_
  show P.A.dMean = I.A.dMean
  rw [hP.inp]

theorem origin_ub_C1h : UB I (fun P => P.A.C1 * P.h) (1 / 9) 1 0 := by
  have hA := h.valid.abs
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine ((ub_h h).const_mul I.A.C1 hA.C1_pos.le).of_eq ?_
  refine facts_mono hF fun P hP => ?_
  show P.A.C1 * P.h = I.A.C1 * P.h
  rw [hP.inp]

/-- `β = 2 Λ (2/π)^{1/2}` at most `2 √(2/π)` times `Λ`. -/
theorem origin_ub_βD : UB I (fun P => P.βD) (-1 / 2) 0 0 :=
  ((ub_Λ h).const_mul (2 * √(2 / π)) (by positivity)).of_eq ⟨0, fun _ _ _ _ _ => by unfold Point.βD; ring⟩

theorem origin_lb_η2 : LB I (fun P => P.η ^ 2) (-16 / 9) 2 (-4) :=
  ((lb_η h).pow 2).congr (by norm_num) (by norm_num) (by norm_num)

/-- `λ_D = η²/(8 C₁ h)` as a lower bound. -/
theorem origin_lb_lamD : LB I (fun P => P.lamD) (-17 / 9) 1 (-4) := by
  have hA := h.valid.abs
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  have hY0 : I.Eventually fun P => Base P → 0 < 8 * I.A.C1 * P.h :=
    (lb_h h).pos.mono fun P hP hB => mul_pos (by linarith [hA.C1_pos]) (hP hB)
  refine ((((origin_lb_η2 h).div ((ub_h h).const_mul (8 * I.A.C1) (by linarith [hA.C1_pos])) hY0).congr
    (by norm_num) (by norm_num) (by norm_num))).of_eq ?_
  refine facts_mono hF fun P hP => ?_
  show P.η ^ 2 / (8 * (P.A.C1 * P.h)) = P.η ^ 2 / (8 * I.A.C1 * P.h)
  rw [hP.inp]
  ring

/-- `β/λ_D` as an upper bound. -/
theorem origin_ub_bl : UB I (fun P => P.βD / P.lamD) (25 / 18) (-1) 4 :=
  ((origin_ub_βD h).div (origin_lb_lamD h)).congr (by norm_num) (by norm_num) (by norm_num)

theorem origin_pos_bl : I.Eventually fun P => Base P → 0 < P.βD / P.lamD := by
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  have hβ : I.Eventually fun P => Base P → 0 < P.βD := facts_mono hF fun P hP => by
    have := hP.pos.Λ_pos
    unfold Point.βD
    exact mul_pos (mul_pos two_pos this) (Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos))
  exact ((origin_lb_lamD h).pos.and hβ).mono fun P ⟨h1, h2⟩ hB => div_pos (h2 hB) (h1 hB)

theorem ub_SD : UB I (fun P => (P.SD : ℝ)) 0 0 1 := by
  have hK : UB I (fun P => (⌈(1 / log 2) * log (P.βD / P.lamD)⌉₊ : ℝ)) 0 0 1 :=
    (origin_ub_bl h).natCeil_log (origin_pos_bl h) (1 / log 2) (div_nonneg zero_le_one (Real.log_pos one_lt_two).le)
  have hK1 : UB I (fun P => 1 + (⌈(1 / log 2) * log (P.βD / P.lamD)⌉₊ : ℝ)) 0 0 1 :=
    (UB.const (I := I) 1 zero_le_one).add' hK (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hle : ∀ P : Point, (P.SD : ℝ) ≤ 1 + (⌈(1 / log 2) * log (P.βD / P.lamD)⌉₊ : ℝ) := by
    intro P
    have e : Real.logb 2 (P.βD / P.lamD) = 1 / log 2 * log (P.βD / P.lamD) := by
      unfold Real.logb; ring
    have hnat : P.SD ≤ 1 + ⌈(1 / log 2) * log (P.βD / P.lamD)⌉₊ := by
      show max 1 ⌈Real.logb 2 (P.βD / P.lamD)⌉₊ ≤ _
      rw [e]
      exact max_le (by omega) (by omega)
    exact_mod_cast hnat
  exact hK1.of_le ⟨0, fun _ _ _ _ _ => ⟨Nat.cast_nonneg _, hle _⟩⟩

/-- `S + 1` as an upper bound. -/
theorem origin_ub_SD1 : UB I (fun P => (P.SD : ℝ) + 1) 0 0 1 :=
  (ub_SD h).add' (UB.const (I := I) 1 zero_le_one) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `v₂ = 2 + (5/2) Λ²` is bounded. -/
theorem origin_ub_v2 : UB I (fun P => P.v2) 0 0 0 := by
  have hΛ2 : UB I (fun P => P.Λ ^ 2) (-1) 0 0 :=
    ((ub_Λ h).pow 2).congr (by norm_num) (by norm_num) (by norm_num)
  have hv : UB I (fun P => 2 + 5 / 2 * P.Λ ^ 2) 0 0 0 :=
    (UB.const (I := I) 2 (by norm_num)).add' (hΛ2.const_mul (5 / 2) (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact hv.of_eq ⟨0, fun _ _ _ _ _ => rfl⟩

theorem origin_ub_c0 : UB I (fun P => P.c0) 0 0 0 :=
  ((origin_ub_v2 h).const_mul 4 (by norm_num)).of_eq ⟨0, fun _ _ _ _ _ => rfl⟩

theorem origin_lb_C1h : LB I (fun P => P.A.C1 * P.h) (1 / 9) 1 0 := by
  have hA := h.valid.abs
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine ((lb_h h).const_mul I.A.C1 hA.C1_pos).of_eq ?_
  refine facts_mono hF fun P hP => ?_
  show P.A.C1 * P.h = I.A.C1 * P.h
  rw [hP.inp]

theorem origin_lb_C1h2 : LB I (fun P => (P.A.C1 * P.h) ^ 2) (2 / 9) 2 0 :=
  ((origin_lb_C1h h).pow 2).congr (by norm_num) (by norm_num) (by norm_num)

theorem ub_Tst : UB I (fun P => (P.Tst : ℝ)) (25 / 9) (-2) 7 := by
  have hSD2 : UB I (fun P => (P.SD : ℝ) ^ 2) 0 0 2 :=
    ((ub_SD h).pow 2).congr (by norm_num) (by norm_num) (by norm_num)
  have hn4v2 : UB I (fun P => 4 * (P.n : ℝ) * P.v2) 1 0 0 :=
    (((UB.n (I := I)).const_mul 4 (by norm_num)).mul (origin_ub_v2 h)).congr (by norm_num) (by norm_num) (by norm_num)
  have hq : UB I (fun P => 4 * (P.n : ℝ) * P.v2 / P.η ^ 2) (25 / 9) (-2) 4 :=
    (hn4v2.div (origin_lb_η2 h)).congr (by norm_num) (by norm_num) (by norm_num)
  have hAA : UB I (fun P => 2304 * (P.SD : ℝ) ^ 2 * (4 * (P.n : ℝ) * P.v2 / P.η ^ 2)) (25 / 9) (-2) 6 :=
    ((hSD2.const_mul 2304 (by norm_num)).mul hq).congr (by norm_num) (by norm_num) (by norm_num)
  have hβC : UB I (fun P => P.βD * (P.A.C1 * P.h)) (-7 / 18) 1 0 :=
    ((origin_ub_βD h).mul (origin_ub_C1h h)).congr (by norm_num) (by norm_num) (by norm_num)
  have hBq : UB I (fun P => P.βD * (P.A.C1 * P.h) / P.η ^ 2) (25 / 18) (-1) 4 :=
    (hβC.div (origin_lb_η2 h)).congr (by norm_num) (by norm_num) (by norm_num)
  have hB1 : UB I (fun P => 23168 * (P.SD : ℝ) ^ 2 * (P.βD * (P.A.C1 * P.h) / P.η ^ 2)) (25 / 18) (-1) 6 :=
    ((hSD2.const_mul 23168 (by norm_num)).mul hBq).congr (by norm_num) (by norm_num) (by norm_num)
  have hB : UB I (fun P => 23168 * (P.SD : ℝ) ^ 2 * (P.βD * (P.A.C1 * P.h) / P.η ^ 2) + 2560)
      (25 / 18) (-1) 6 :=
    hB1.add' (UB.const (I := I) 2560 (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hA0 := hAA.nonneg
  have hB0 := hB.nonneg
  have hlog1 : UB I (fun P => 2 * (2304 * (P.SD : ℝ) ^ 2 * (4 * (P.n : ℝ) * P.v2 / P.η ^ 2)) + 1)
      (25 / 9) (-2) 6 :=
    (hAA.const_mul 2 (by norm_num)).add' (UB.const (I := I) 1 zero_le_one) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlogU : UB I (fun P => log (2 * (2304 * (P.SD : ℝ) ^ 2 * (4 * (P.n : ℝ) * P.v2 / P.η ^ 2)) + 1)) 0 0 1 :=
    hlog1.log (hA0.mono fun P hP hB' => by linarith [hP hB'])
  have hT1 : UB I (fun P => 2 * (2304 * (P.SD : ℝ) ^ 2 * (4 * (P.n : ℝ) * P.v2 / P.η ^ 2)) *
      log (2 * (2304 * (P.SD : ℝ) ^ 2 * (4 * (P.n : ℝ) * P.v2 / P.η ^ 2)) + 1)) (25 / 9) (-2) 7 :=
    ((hAA.const_mul 2 (by norm_num)).mul hlogU).congr (by norm_num) (by norm_num) (by norm_num)
  have hT2 : UB I (fun P => 2 * (23168 * (P.SD : ℝ) ^ 2 * (P.βD * (P.A.C1 * P.h) / P.η ^ 2) + 2560))
      (25 / 9) (-2) 7 :=
    (hB.const_mul 2 (by norm_num)).weaken' (by norm_num) (by norm_num) (by norm_num)
  have hT3 : UB I (fun _ : Point => (2 : ℝ)) (25 / 9) (-2) 7 :=
    (UB.const (I := I) 2 (by norm_num)).weaken' (by norm_num) (by norm_num) (by norm_num)
  have hZ := (hT1.add hT2).add hT3
  exact hZ.of_le ((hA0.and hB0).mono fun P ⟨h1, h2⟩ hB' =>
    ⟨Nat.cast_nonneg _, origin_Tst_bound P (h1 hB') (h2 hB')⟩)

omit h in
theorem ub_originJ : UB I (fun P => (P.origin.J : ℝ)) 0 0 1 := by
  have hX : UB I (fun P => 4 * (P.m1 : ℝ) / P.δo) 2 (-1) 1 :=
    (((ub_m1 (I := I)).const_mul 4 (by norm_num)).div (origin_lb_δo (I := I))).congr (by norm_num) (by norm_num) (by norm_num)
  have hX0 : I.Eventually fun P => Base P → 0 < 4 * (P.m1 : ℝ) / P.δo :=
    ⟨0, fun _ _ _ _ hB' => origin_J_arg_pos _ hB'⟩
  exact (hX.natCeil_log hX0 8 (by norm_num)).of_eq ⟨0, fun _ _ _ _ _ => rfl⟩

theorem ub_Ng : UB I (fun P => (P.origin.Ng : ℝ)) (41 / 18) (-2) 4 := by
  have hX : UB I (fun P => P.c0 * √(P.n : ℝ) / P.η ^ 2) (41 / 18) (-2) 4 :=
    (((origin_ub_c0 h).mul (UB.n (I := I)).sqrt).div (origin_lb_η2 h)).congr (by norm_num) (by norm_num) (by norm_num)
  exact (hX.natCeil (by norm_num) (by norm_num) (by norm_num)).of_eq ⟨0, fun _ _ _ _ _ => rfl⟩

theorem ub_Nv : UB I (fun P => (P.origin.Nv : ℝ)) 0 (-2) 0 := by
  have hA := h.valid.abs
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  have hY : UB I (fun P => P.A.vN / (P.A.C1 * P.h) ^ 2) (-2 / 9) (-2) 0 := by
    refine (((UB.const (I := I) I.A.vN hA.vN_pos.le).div (origin_lb_C1h2 h)).congr (by norm_num) (by norm_num)
      (by norm_num)).of_eq ?_
    refine facts_mono hF fun P hP => ?_
    show P.A.vN / (P.A.C1 * P.h) ^ 2 = I.A.vN / (P.A.C1 * P.h) ^ 2
    rw [hP.inp]
  have hY' : UB I (fun P => P.A.vN / (P.A.C1 * P.h) ^ 2) 0 (-2) 0 := hY.weaken (by norm_num) (by norm_num)
  exact (hY'.natCeil (by norm_num) (by norm_num) (by norm_num)).of_eq ⟨0, fun _ _ _ _ _ => rfl⟩

theorem ub_topBO : UB I (fun P => P.G * topBO P) (26 / 9) 0 9 := by
  have hGmC : UB I (fun P => P.G * (P.m1 : ℝ) * (P.A.C1 * P.h)) (1 / 9) 2 1 :=
    (((UB.G (I := I)).mul (ub_m1 (I := I))).mul (origin_ub_C1h h)).congr (by norm_num) (by norm_num) (by norm_num)
  have hX1 : UB I (fun P => 2 * P.A.dMean * ((P.SD : ℝ) + 1) * (P.Tst : ℝ)) (25 / 9) (-2) 8 :=
    ((((origin_ub_dMean h).const_mul 2 (by norm_num)).mul (origin_ub_SD1 h)).mul (ub_Tst h)).congr (by norm_num)
      (by norm_num) (by norm_num)
  have hX2 : UB I (fun P => 4 * (P.origin.J : ℝ) * (P.origin.Ng : ℝ) * P.A.dMean) (41 / 18) (-2) 5 :=
    ((((ub_originJ (I := I)).const_mul 4 (by norm_num)).mul (ub_Ng h)).mul (origin_ub_dMean h)).congr (by norm_num)
      (by norm_num) (by norm_num)
  have hX3 : UB I (fun P => (P.origin.J : ℝ) * (P.origin.Nv : ℝ) * (P.A.dMean + 1)) 0 (-2) 1 :=
    (((ub_originJ (I := I)).mul (ub_Nv h)).mul ((origin_ub_dMean h).add (UB.const (I := I) 1 zero_le_one))).congr
      (by norm_num) (by norm_num) (by norm_num)
  have Q1 := (hGmC.mul hX1).congr (a' := 26 / 9) (b' := 0) (j' := 9) (by norm_num) (by norm_num) (by norm_num)
  have Q2 := (hGmC.mul hX2).weaken' (a' := 26 / 9) (b' := 0) (j' := 9) (by norm_num) (by norm_num)
    (by norm_num)
  have Q3 := (hGmC.mul hX3).weaken' (a' := 26 / 9) (b' := 0) (j' := 9) (by norm_num) (by norm_num)
    (by norm_num)
  exact ((Q1.add Q2).add Q3).of_eq ⟨0, fun _ _ _ _ _ => by simp only [topBO, Point.origin]; ring⟩

theorem ub_topNO : UB I (fun P => (topNO P : ℝ)) (25 / 9) (-2) 9 := by
  have Y1 : UB I (fun P => (P.m1 : ℝ) * (2 * ((P.SD : ℝ) + 1) * (P.Tst : ℝ))) (25 / 9) (-2) 9 :=
    ((ub_m1 (I := I)).mul (((origin_ub_SD1 h).const_mul 2 (by norm_num)).mul (ub_Tst h))).congr (by norm_num)
      (by norm_num) (by norm_num)
  have Y2 : UB I (fun P => (P.m1 : ℝ) * (4 * (P.origin.J : ℝ) * (P.origin.Ng : ℝ))) (41 / 18) (-2) 6 :=
    ((ub_m1 (I := I)).mul (((ub_originJ (I := I)).const_mul 4 (by norm_num)).mul (ub_Ng h))).congr (by norm_num)
      (by norm_num) (by norm_num)
  have Y3 : UB I (fun P => (P.m1 : ℝ) * (2 * (P.origin.J : ℝ) * (P.origin.Nv : ℝ))) 0 (-2) 2 :=
    ((ub_m1 (I := I)).mul (((ub_originJ (I := I)).const_mul 2 (by norm_num)).mul (ub_Nv h))).congr (by norm_num)
      (by norm_num) (by norm_num)
  have Z2 := Y2.weaken' (a' := 25 / 9) (b' := -2) (j' := 9) (by norm_num) (by norm_num) (by norm_num)
  have Z3 := Y3.weaken' (a' := 25 / 9) (b' := -2) (j' := 9) (by norm_num) (by norm_num) (by norm_num)
  exact ((Y1.add Z2).add Z3).of_eq ⟨0, fun _ _ _ _ _ => by
    simp only [topNO, Point.origin]
    push_cast
    ring⟩

end Bill

end BcoDim.Main
