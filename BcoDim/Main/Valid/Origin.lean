/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Spec.Valid

@[expose] public section

/-!
# The origin's inequalities at the parameters of the run

`originValid` is the origin's part of `ParamsValidSpec`: at every large `n`, uniformly in `G` in the range, the
parameters of the origin satisfy `OriginParams.Valid`. The fields come from the positivity of the parameters
(`Point.Pos`), the absolute constants (`Abs.Valid`), the ceilings that define the sample sizes and the counts, and
the two thresholds on `n` (the variance of the value test and the comparison `λ_D ≤ β`).
-/

open Real

namespace BcoDim.Main

/-- `log x ≤ 2 √x` for `x ≥ 0`. -/
theorem origin_log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : log x ≤ 2 * √x := by
  have h := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at h
  have e : √x / (1 / 2) = 2 * √x := by ring
  linarith

/-- For `a, b ≥ 0` some natural `T` satisfies `a log(1 + T) + b ≤ T`: the descent's horizon exists. -/
theorem origin_exists_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ T : ℕ, a * log (1 + T) + b ≤ T := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, (4 * a + b + 1) ^ 2 ≤ (T : ℝ) := ⟨_, Nat.le_ceil _⟩
  refine ⟨T, ?_⟩
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  obtain ⟨u, hu0, hu2⟩ : ∃ u : ℝ, 0 ≤ u ∧ u ^ 2 = (T : ℝ) :=
    ⟨√(T : ℝ), Real.sqrt_nonneg _, Real.sq_sqrt hT0⟩
  have huM : 4 * a + b + 1 ≤ u := by nlinarith [sq_nonneg (4 * a + b + 1 - u)]
  have hu1 : 1 ≤ u := by linarith
  have hlog : log (1 + (T : ℝ)) ≤ 4 * u := by
    have h1 := origin_log_le_two_sqrt (show (0 : ℝ) ≤ 1 + T by linarith)
    have h2 : √(1 + (T : ℝ)) ≤ 2 * u := by
      calc √(1 + (T : ℝ)) ≤ √((2 * u) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * u := Real.sqrt_sq (by linarith)
    linarith
  have h3 : a * log (1 + (T : ℝ)) ≤ a * (4 * u) := mul_le_mul_of_nonneg_left hlog ha
  nlinarith [mul_le_mul_of_nonneg_right huM hu0, mul_nonneg hb (sub_nonneg.2 hu1)]

/-- The medians' failure: `2 m e^{-J/8} ≤ δ/2` for `J = ⌈8 log(4m/δ)⌉₊` and `m ≥ 1`. -/
theorem origin_J_fail (m δ : ℝ) (hm : 1 ≤ m) (hδ : 0 < δ) :
    2 * m * exp (-(⌈8 * log (4 * m / δ)⌉₊ : ℝ) / 8) ≤ δ / 2 := by
  have hm0 : 0 < m := by linarith
  have hm0' : m ≠ 0 := hm0.ne'
  have hδ' : δ ≠ 0 := hδ.ne'
  have hy : 0 < 4 * m / δ := div_pos (by linarith) hδ
  have hJ : 8 * log (4 * m / δ) ≤ (⌈8 * log (4 * m / δ)⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : exp (-(⌈8 * log (4 * m / δ)⌉₊ : ℝ) / 8) ≤ exp (-log (4 * m / δ)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log hy] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * m)
  calc 2 * m * exp (-(⌈8 * log (4 * m / δ)⌉₊ : ℝ) / 8) ≤ 2 * m * (4 * m / δ)⁻¹ := h2
    _ = δ / 2 := by rw [inv_div]; field_simp; norm_num

/-- The origin's inequalities at a point of the range, from the positivity of its parameters and the two thresholds
on `n`. -/
theorem origin_valid_of (P : Point) (hA : P.toInputs.Valid) (hpos : P.Pos)
    (hV : 25 / (4 * (P.A.vVar - 2)) ≤ (P.n : ℝ)) (hL : P.A.cp ^ 2 / (20 * P.A.C1 ^ 2) ≤ (P.n : ℝ)) :
    P.origin.Valid := by
  have hAv : P.A.Valid := hA.abs
  have hC1 : 0 < P.A.C1 := hAv.C1_pos
  have hcp : 0 < P.A.cp := hAv.cp_pos
  have hv2lt : 2 < P.A.vVar := hAv.two_lt_vVar
  have hn1000 : (1000 : ℝ) ≤ P.n := by exact_mod_cast hpos.n_ge
  have hn0 : (0 : ℝ) < P.n := by linarith
  have hG : 0 < P.G := hpos.G_pos
  have hG1 : P.G ≤ 1 := hpos.G_le_one
  have hh : 0 < P.h := hpos.h_pos
  have hη : 0 < P.η := hpos.η_pos
  have hΛ : 0 < P.Λ := hpos.Λ_pos
  have hC1h : P.A.C1 * P.h ≤ 1 := hpos.C1h_le
  have hD1n : (P.n : ℝ) ≤ P.D1 := hpos.D1_ge
  have hD1 : 0 < P.D1 := by linarith
  -- the failure of the origin
  have hδ0 : 0 < P.δo := div_pos hG (pow_pos hn0 2)
  have hδ1 : P.δo < 1 := by
    show P.G / (P.n : ℝ) ^ 2 < 1
    rw [div_lt_one (pow_pos hn0 2)]
    nlinarith
  -- the candidates and the medians
  have hLg : 0 < Real.log (16 / 3) := Real.log_pos (by norm_num)
  have hx : 0 < Real.log (2 / P.δo) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hm1pos : 0 < P.m1 := Nat.ceil_pos.mpr (div_pos hx hLg)
  have hm1ge : (1 : ℝ) ≤ P.m1 := by
    have h : 1 ≤ P.m1 := hm1pos
    exact_mod_cast h
  have hm1_ge : Real.log (2 / P.δo) ≤ (P.m1 : ℝ) * Real.log (16 / 3) := by
    have h := Nat.le_ceil (Real.log (2 / P.δo) / Real.log (16 / 3))
    rw [div_le_iff₀ hLg] at h
    exact h
  have m1_fail : (3 / 16 : ℝ) ^ P.m1 ≤ P.δo / 2 := by
    have h1 : Real.log (2 / P.δo) ≤ Real.log ((16 / 3 : ℝ) ^ P.m1) := by
      rw [Real.log_pow]
      exact hm1_ge
    have h2 : 2 / P.δo ≤ (16 / 3 : ℝ) ^ P.m1 :=
      (Real.log_le_log_iff (div_pos two_pos hδ0) (pow_pos (by norm_num) _)).mp h1
    have h3 : (3 / 16 : ℝ) ^ P.m1 = ((16 / 3 : ℝ) ^ P.m1)⁻¹ := by
      rw [← inv_pow]
      norm_num
    rw [h3]
    calc ((16 / 3 : ℝ) ^ P.m1)⁻¹ ≤ (2 / P.δo)⁻¹ := inv_anti₀ (div_pos two_pos hδ0) h2
      _ = P.δo / 2 := inv_div _ _
  have J_fail : 2 * (P.m1 : ℝ) * exp (-(⌈8 * log (4 * (P.m1 : ℝ) / P.δo)⌉₊ : ℝ) / 8) ≤ P.δo / 2 :=
    origin_J_fail _ _ hm1ge hδ0
  -- the variance of the value test
  have hΛsq : P.Λ ^ 2 = 25 / 2 / (P.n : ℝ) := by
    show (5 / 2 * √(2 / (P.n : ℝ))) ^ 2 = 25 / 2 / (P.n : ℝ)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have vVar_ge : 2 + P.Λ ^ 2 / 2 ≤ P.A.vVar := by
    have h4 : 25 ≤ (P.n : ℝ) * (4 * (P.A.vVar - 2)) := (div_le_iff₀ (by linarith)).mp hV
    have h5 : 25 / 2 / (P.n : ℝ) / 2 ≤ P.A.vVar - 2 := by
      rw [div_div, div_le_iff₀ (by linarith)]
      nlinarith
    rw [hΛsq]
    linarith
  -- the descent's scales and horizon
  have hlamD : 0 < P.lamD := div_pos (pow_pos hη 2) (mul_pos (by norm_num) (mul_pos hC1 hh))
  have hβ : 0 < P.βD :=
    mul_pos (mul_pos two_pos hΛ) (Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos))
  have hlamD_le : P.lamD ≤ P.βD := by
    have hD1ne : P.D1 ≠ 0 := hD1.ne'
    have hηD : P.η * P.D1 = P.A.cp * P.h := by
      show P.A.cp * P.h / P.D1 * P.D1 = P.A.cp * P.h
      exact div_mul_cancel₀ _ hD1ne
    have hηn : P.η * (P.n : ℝ) ≤ P.A.cp * P.h := by
      calc P.η * (P.n : ℝ) ≤ P.η * P.D1 := mul_le_mul_of_nonneg_left hD1n hη.le
        _ = P.A.cp * P.h := hηD
    have hA1 : (P.η * (P.n : ℝ)) ^ 2 ≤ (P.A.cp * P.h) ^ 2 := by
      nlinarith [mul_nonneg hη.le hn0.le]
    have hB : P.A.cp ^ 2 * P.h ≤ 20 * P.A.C1 * (P.n : ℝ) := by
      have hL' : P.A.cp ^ 2 ≤ (P.n : ℝ) * (20 * P.A.C1 ^ 2) :=
        (div_le_iff₀ (mul_pos (by norm_num) (pow_pos hC1 2))).mp hL
      have h6 := mul_le_mul_of_nonneg_left hC1h (sq_nonneg P.A.cp)
      refine le_of_mul_le_mul_right ?_ hC1
      nlinarith
    have hC : P.η ^ 2 * (2 * (P.n : ℝ)) ≤ 5 * (8 * (P.A.C1 * P.h)) := by
      refine le_of_mul_le_mul_right ?_ hn0
      nlinarith [hA1, mul_le_mul_of_nonneg_right hB (by linarith : (0 : ℝ) ≤ 2 * P.h)]
    have hmain : P.lamD ≤ 5 / (2 * (P.n : ℝ)) := by
      show P.η ^ 2 / (8 * (P.A.C1 * P.h)) ≤ 5 / (2 * (P.n : ℝ))
      rw [div_le_div_iff₀ (mul_pos (by norm_num) (mul_pos hC1 hh)) (by linarith)]
      linarith [hC]
    have hβlow : 5 / (2 * (P.n : ℝ)) ≤ P.βD := by
      have hs1 : 1 / (P.n : ℝ) ≤ √(2 / (P.n : ℝ)) := by
        calc 1 / (P.n : ℝ) = √((1 / (P.n : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ √(2 / (P.n : ℝ)) := Real.sqrt_le_sqrt (by
              rw [div_pow, one_pow, div_le_div_iff₀ (pow_pos hn0 2) hn0]
              nlinarith)
      have hs2 : (1 / 2 : ℝ) ≤ √(2 / π) := by
        calc (1 / 2 : ℝ) = √((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ √(2 / π) := Real.sqrt_le_sqrt (by
              rw [div_pow, one_pow, div_le_div_iff₀ (by norm_num) Real.pi_pos]
              nlinarith [Real.pi_le_four])
      have hβeq : P.βD = 5 * √(2 / (P.n : ℝ)) * √(2 / π) := by
        show 2 * (5 / 2 * √(2 / (P.n : ℝ))) * √(2 / π) = _
        ring
      rw [hβeq]
      calc 5 / (2 * (P.n : ℝ)) = 5 * (1 / (P.n : ℝ)) * (1 / 2) := by ring
        _ ≤ 5 * √(2 / (P.n : ℝ)) * √(2 / π) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by norm_num)) hs2 (by norm_num) (by positivity)
    exact hmain.trans hβlow
  have hS : P.βD / P.lamD ≤ 2 ^ P.SD := by
    have hx' : 0 < P.βD / P.lamD := div_pos hβ hlamD
    have h1 : Real.logb 2 (P.βD / P.lamD) ≤ (P.SD : ℝ) := by
      have h2 : ⌈Real.logb 2 (P.βD / P.lamD)⌉₊ ≤ P.SD := le_max_right _ _
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h2)
    have h3 := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hx').mp h1
    rw [Real.rpow_natCast] at h3
    exact h3
  have hv2 : 0 ≤ P.v2 := by
    show 0 ≤ 2 + 5 / 2 * P.Λ ^ 2
    positivity
  have hTst : 2304 * (P.SD : ℝ) ^ 2 * (4 * (P.n : ℝ) * P.v2 / P.η ^ 2) * log (1 + (P.Tst : ℝ))
      + 23168 * (P.SD : ℝ) ^ 2 * (P.βD * (P.A.C1 * P.h) / P.η ^ 2) + 2560 ≤ (P.Tst : ℝ) := by
    have ha : 0 ≤ 2304 * (P.SD : ℝ) ^ 2 * (4 * (P.n : ℝ) * P.v2 / P.η ^ 2) :=
      mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by positivity) hv2) (sq_nonneg _))
    have hb : 0 ≤ 23168 * (P.SD : ℝ) ^ 2 * (P.βD * (P.A.C1 * P.h) / P.η ^ 2) + 2560 :=
      add_nonneg (mul_nonneg (by positivity)
        (div_nonneg (mul_nonneg hβ.le (mul_nonneg hC1.le hh.le)) (sq_nonneg _))) (by norm_num)
    have hne : Set.Nonempty {T : ℕ | 2304 * (P.SD : ℝ) ^ 2 * (4 * (P.n : ℝ) * P.v2 / P.η ^ 2) * log (1 + (T : ℝ))
        + 23168 * (P.SD : ℝ) ^ 2 * (P.βD * (P.A.C1 * P.h) / P.η ^ 2) + 2560 ≤ (T : ℝ)} := by
      obtain ⟨T0, hT0⟩ := origin_exists_ge _ _ ha hb
      exact ⟨T0, by show _ ≤ _; linarith⟩
    exact Nat.sInf_mem hne
  have σ2h : (P.n : ℝ) * P.c0 ≤ 4 * P.n * P.v2 := le_of_eq (by unfold Point.c0; ring)
  exact
    ⟨by have := hpos.n_ge; show 1 ≤ P.n; omega, hG, hC1, hh, hη, hΛ.le, hδ0, hδ1, hC1h, m1_fail, J_fail,
      vVar_ge,
      le_of_eq rfl, le_of_eq rfl, Nat.le_ceil _, Nat.le_ceil _, ⟨hS, le_max_left _ _⟩, rfl, hlamD_le,
      le_of_eq rfl, σ2h, hTst⟩

/-- The origin's inequalities hold at every large `n`, uniformly in `G` in the range, for every valid input. -/
theorem originValid (hP : PosSpec) : OriginValidSpec := by
  intro I hI
  obtain ⟨n0, hn0⟩ := (hP I hI).and (Inputs.eventually_n_ge (I := I)
    ⌈max (25 / (4 * (I.A.vVar - 2))) (I.A.cp ^ 2 / (20 * I.A.C1 ^ 2))⌉₊)
  refine ⟨n0, fun n hn G hG => ?_⟩
  obtain ⟨hpos, hN⟩ := hn0 n hn G hG
  have hmax : max (25 / (4 * (I.A.vVar - 2))) (I.A.cp ^ 2 / (20 * I.A.C1 ^ 2)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
  exact origin_valid_of ⟨I, n, G⟩ hI hpos (le_trans (le_max_left _ _) hmax)
    (le_trans (le_max_right _ _) hmax)

end BcoDim.Main
