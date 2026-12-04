/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Valid.Shares

@[expose] public section

/-!
# The stages' failure budget at the parameters of the run

`StageFailSpec` (BcoDim/Main/Spec/Valid.lean): at every large `n`, uniformly in `G` in the range, `K r² p_st` is at most
the budget `pstBudget`. The failure `p_st = item3Fail + 3 δ' + noiseFail` of a stage is read off the parameters.
Here `item3Fail = (√75 Λ_q/(c₃ κ))^p`, the term `δ' = n⁻²` is explicit, and `noiseFail ≤ 7 n G²/(4 R₀² C₀ κ²)`.
With `r ≤ (5/c_R0) ℓ n^{1/2}/n^ρ`, `K ≤ (8√2 + 1) r` and `G ≤ n^{-g}`, each of the three terms of `K r² p_st` is a
constant times `ℓ^j n^α` with `α + j c₁ < 0` (from the moment, the threshold and the noise of the inputs). Each term is
therefore at most a third of the budget eventually.
-/

open Real

namespace BcoDim.Main

/-- `(N^a)^m = N^(a m)` for `N ≥ 0`. -/
theorem fail_pow_rpow (N a : ℝ) (hN : 0 ≤ N) (m : ℕ) : (N ^ a) ^ m = N ^ (a * m) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN]

/-- The exponent identity behind the item-3 and the `δ'` terms: `N^{3/2 - 3ρ - e} (N^ρ)³ N^e = (√N)³`. -/
theorem fail_id_three (N ρ e : ℝ) (hN : 0 < N) :
    N ^ (3 / 2 - 3 * ρ - e) * ((N ^ ρ) ^ 3 * N ^ e) = (√N) ^ 3 := by
  rw [fail_pow_rpow N ρ hN.le 3, Real.sqrt_eq_rpow, fail_pow_rpow N (1 / 2) hN.le 3,
    ← Real.rpow_add hN, ← Real.rpow_add hN]
  congr 1
  push_cast
  ring

/-- The exponent identity behind the noise term:
`N^{3/2 - 5ρ - 2g - 2k} (N^ρ)⁵ N (N^k)² = (√N)⁵ N^{-2g}`. -/
theorem fail_id_five (N ρ g k : ℝ) (hN : 0 < N) :
    N ^ (3 / 2 - 5 * ρ - 2 * g - 2 * k) * ((N ^ ρ) ^ 5 * N ^ (1 : ℝ) * (N ^ k) ^ 2) =
      (√N) ^ 5 * N ^ (-(2 * g)) := by
  rw [fail_pow_rpow N ρ hN.le 5, fail_pow_rpow N k hN.le 2, Real.sqrt_eq_rpow,
    fail_pow_rpow N (1 / 2) hN.le 5, ← Real.rpow_add hN, ← Real.rpow_add hN, ← Real.rpow_add hN,
    ← Real.rpow_add hN]
  congr 1
  push_cast
  ring

/-- `n^β ≤ c` at every large `n`, for `β < 0`. -/
theorem fail_rpow_small (β c : ℝ) (hβ : β < 0) (hc : 0 < c) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → (n : ℝ) ^ β ≤ c := by
  obtain ⟨n0, hn0⟩ := BcoDim.Asymp.eventually_le_rpow (1 / c) (neg_pos.2 hβ)
  refine ⟨n0, fun n hn => ?_⟩
  have hx : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h : (n : ℝ) ^ β = ((n : ℝ) ^ (-β))⁻¹ := by
    rw [← Real.rpow_neg hx, neg_neg]
  rw [h]
  have ht : 1 / c ≤ (n : ℝ) ^ (-β) := hn0 n hn
  have hpos : 0 < 1 / c := one_div_pos.2 hc
  calc ((n : ℝ) ^ (-β))⁻¹ ≤ (1 / c)⁻¹ := inv_anti₀ hpos ht
    _ = c := by rw [one_div, inv_inv]

/-- `n^β ≤ c` eventually, for the inputs. -/
theorem fail_eventually_rpow_le (I : Inputs) (β c : ℝ) (hβ : β < 0) (hc : 0 < c) :
    I.Eventually fun P => (P.n : ℝ) ^ β ≤ c := by
  obtain ⟨n0, hn0⟩ := fail_rpow_small β c hβ hc
  exact ⟨n0, fun n hn _ _ => hn0 n hn⟩

/-- `r n^ρ c_R = (C₀ n)^{1/2}` at a point with `D > 0`. -/
theorem fail_r_mul (P : Point) (hC0 : 0 < P.C0) (hD : 0 < P.D) (hn : 0 < (P.n : ℝ)) (hcR : 0 < P.cR) :
    P.r * ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR) = √(P.C0 * P.n) := by
  have hρ : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) := Real.rpow_pos_of_pos hn _
  have hs : 0 < √(P.C0 * P.n) := Real.sqrt_pos.2 (mul_pos hC0 hn)
  have hR : P.R0 = (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR * P.D / √(P.C0 * P.n) := rfl
  have hne : (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR * P.D ≠ 0 := (mul_pos (mul_pos hρ hcR) hD).ne'
  have hs' : √(P.C0 * P.n) ≠ 0 := hs.ne'
  show P.D / P.R0 * _ = _
  rw [hR]
  field_simp

/-- The ratio `r` is at most `5 ℓ n^{1/2}/(n^ρ c_R0)`. -/
theorem fail_r_le (P : Point) (hp : Point.Pos P) (hc0 : 0 < P.A.cR0) :
    P.r ≤ 5 * P.ell * √(P.n : ℝ) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.A.cR0) := by
  have hn1 : 1000 ≤ P.n := hp.n_ge
  have hn : (0 : ℝ) < P.n := by exact_mod_cast (show 0 < P.n by omega)
  have hD : 0 < P.D := lt_of_lt_of_le hp.R0_pos hp.R0_le
  have hcR : P.A.cR0 ≤ P.cR := hp.cR_ge
  have hcRpos : 0 < P.cR := lt_of_lt_of_le hc0 hcR
  have hC0e : P.C0 = 25 * P.ell := rfl
  have hC0 : 0 < P.C0 := by linarith [hp.C0_ge]
  have hℓ : 1 ≤ P.ell := hp.ell_ge
  have hρ : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) := Real.rpow_pos_of_pos hn _
  have hr0 : 0 ≤ P.r := by linarith [hp.r_ge]
  have hmul := fail_r_mul P hC0 hD hn hcRpos
  have hsq : √(P.n : ℝ) ^ 2 = P.n := Real.sq_sqrt hn.le
  have hℓ0 : 0 ≤ P.ell := by linarith
  have hs0 : 0 ≤ 5 * P.ell * √(P.n : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hℓ0) (Real.sqrt_nonneg _)
  have hs : √(P.C0 * P.n) ≤ 5 * P.ell * √(P.n : ℝ) := by
    rw [Real.sqrt_le_left hs0]
    have e : (5 * P.ell * √(P.n : ℝ)) ^ 2 = 25 * P.ell ^ 2 * P.n := by
      rw [mul_pow, mul_pow, hsq]
      ring
    rw [e, hC0e]
    have hℓℓ : P.ell ≤ P.ell ^ 2 := by nlinarith
    have hN : (0 : ℝ) ≤ P.n := hn.le
    nlinarith [mul_le_mul_of_nonneg_right hℓℓ hN]
  have h1 : P.r * ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.A.cR0) ≤
      P.r * ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcR hρ.le) hr0
  rw [le_div_iff₀ (mul_pos hρ hc0)]
  linarith

/-- `K r² ≤ (8√2 + 1) r³`: the stages' count is at most `8√2 r + 1 ≤ (8√2 + 1) r` as `r ≥ 1`. -/
theorem fail_Kr2_le (P : Point) (hp : Point.Pos P) :
    (P.K : ℝ) * P.r ^ 2 ≤ (8 * √2 + 1) * P.r ^ 3 := by
  have h1 : (P.K : ℝ) ≤ 8 * √2 * P.r + 1 := hp.K_le
  have hr : 1 ≤ P.r := hp.r_ge
  have hK : (P.K : ℝ) ≤ (8 * √2 + 1) * P.r := by nlinarith
  calc (P.K : ℝ) * P.r ^ 2 ≤ (8 * √2 + 1) * P.r * P.r ^ 2 :=
        mul_le_mul_of_nonneg_right hK (sq_nonneg _)
    _ = (8 * √2 + 1) * P.r ^ 3 := by ring

/-- The root of the second moment of item 3: `m₃ = √75 (2R₀²/(C₀ n))^{1/2} / κ`. -/
theorem fail_m3_eq (P : Point) (hp : Point.Pos P) :
    P.stage.m3 = √75 * √(2 * P.R0 ^ 2 / (P.C0 * P.n)) / P.κ := by
  have hκo := P.shares_κo
  have hn : (0 : ℝ) < P.n := by exact_mod_cast (show 0 < P.n by have := hp.n_ge; omega)
  have hC0 : 0 < P.C0 := by linarith [hp.C0_ge]
  have hR : 0 < P.R0 := hp.R0_pos
  have hG : 0 < P.G := hp.G_pos
  have hκ : 0 < P.κ := by linarith [hp.κ_ge]
  have hX : 0 < 2 * P.R0 ^ 2 / (P.C0 * P.n) :=
    div_pos (mul_pos two_pos (pow_pos hR 2)) (mul_pos hC0 hn)
  have hG' : P.G ≠ 0 := hG.ne'
  have hκ' : P.κ ≠ 0 := hκ.ne'
  have hX' : 2 * P.R0 ^ 2 / (P.C0 * P.n) ≠ 0 := hX.ne'
  have hC0' : P.C0 ≠ 0 := hC0.ne'
  have hn' : (P.n : ℝ) ≠ 0 := hn.ne'
  have e : 75 * P.stage.CL ^ 2 * P.stage.η * P.stage.γ = (√75 * √(2 * P.R0 ^ 2 / (P.C0 * P.n)) / P.κ) ^ 2 := by
    show 75 * (√2) ^ 2 * (P.G / (P.C0 * P.stage.κ ^ 2 * (P.n : ℝ))) * (P.R0 ^ 2 / P.G) = _
    rw [hκo, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 75), Real.sq_sqrt hX.le,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  unfold StageParams.m3
  rw [e, Real.sqrt_sq (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hκ.le)]

/-- The threshold identity: `b₃ γ G/D = c₃ (2R₀²/(C₀n))^{1/2}`. -/
theorem fail_b3_mul (P : Point) (hp : Point.Pos P) :
    P.stage.b3 * (P.stage.γ * P.stage.G / P.stage.D) = P.A.c3 * √(2 * P.R0 ^ 2 / (P.C0 * P.n)) := by
  have hn : (0 : ℝ) < P.n := by exact_mod_cast (show 0 < P.n by have := hp.n_ge; omega)
  have hC0 : 0 < P.C0 := by linarith [hp.C0_ge]
  have hR : 0 < P.R0 := hp.R0_pos
  have hG : 0 < P.G := hp.G_pos
  have hD : 0 < P.D := lt_of_lt_of_le hR hp.R0_le
  have hG' : P.G ≠ 0 := hG.ne'
  have hR' : P.R0 ≠ 0 := hR.ne'
  have hD' : P.D ≠ 0 := hD.ne'
  have hC0' : P.C0 ≠ 0 := hC0.ne'
  have hn' : (P.n : ℝ) ≠ 0 := hn.ne'
  show P.A.c3 * (P.D / (P.R0 ^ 2 / P.G * P.G) * √(2 * P.R0 ^ 2 / (P.C0 * (P.n : ℝ)))) *
    (P.R0 ^ 2 / P.G * P.G / P.D) = _
  have hγ : P.R0 ^ 2 / P.G * P.G ≠ 0 := by positivity
  field_simp

/-- The item-3 failure at the run's parameters: `(Λ_q √75/(c₃ κ))^p`. -/
theorem fail_item3Fail_eq (P : Point) (hp : Point.Pos P) (hc3 : 0 < P.A.c3) :
    P.stage.item3Fail = (P.Λq * √75 / P.A.c3 / P.κ) ^ P.A.p := by
  have hn : (0 : ℝ) < P.n := by exact_mod_cast (show 0 < P.n by have := hp.n_ge; omega)
  have hC0 : 0 < P.C0 := by linarith [hp.C0_ge]
  have hR : 0 < P.R0 := hp.R0_pos
  have hX : 0 < 2 * P.R0 ^ 2 / (P.C0 * P.n) :=
    div_pos (mul_pos two_pos (pow_pos hR 2)) (mul_pos hC0 hn)
  have hsX : 0 < √(2 * P.R0 ^ 2 / (P.C0 * P.n)) := Real.sqrt_pos.2 hX
  have hm := fail_m3_eq P hp
  have hb := fail_b3_mul P hp
  have hsX' : √(2 * P.R0 ^ 2 / (P.C0 * P.n)) ≠ 0 := hsX.ne'
  have hκ : 0 < P.κ := by linarith [hp.κ_ge]
  have hκ' : P.κ ≠ 0 := hκ.ne'
  have hc3' : P.A.c3 ≠ 0 := hc3.ne'
  unfold StageParams.item3Fail
  rw [hm, hb]
  show (P.Λq * (√75 * √(2 * P.R0 ^ 2 / (P.C0 * P.n)) / P.κ) /
    (P.A.c3 * √(2 * P.R0 ^ 2 / (P.C0 * P.n)))) ^ P.A.p = _
  congr 1
  field_simp

/-- The item-3 term of `K r² p_st`: `K r² item3Fail ≤ (8√2+1) 125 c_R0^{-3} (Λ_q √75/c₃)^p ℓ³ n^{3/2 - 3ρ - kp}`. -/
theorem fail_item3_le (P : Point) (hp : Point.Pos P) (hc0 : 0 < P.A.cR0) (hc3 : 0 < P.A.c3) (hΛ : 0 ≤ P.Λq) :
    (P.K : ℝ) * P.r ^ 2 * P.stage.item3Fail ≤
      (8 * √2 + 1) * 125 / P.A.cR0 ^ 3 * (P.Λq * √75 / P.A.c3) ^ P.A.p *
        Real.log ((P.n : ℝ) / P.G) ^ 3 * (P.n : ℝ) ^ ((3 / 2 : ℝ) - 3 * (P.E.ρ : ℝ) - (P.E.k : ℝ) * (P.A.p : ℝ)) := by
  rw [show Real.log ((P.n : ℝ) / P.G) = P.ell from rfl]
  have hn : (0 : ℝ) < P.n := by exact_mod_cast (show 0 < P.n by have := hp.n_ge; omega)
  have hκ : 0 < P.κ := by linarith [hp.κ_ge]
  have hρ : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) := Real.rpow_pos_of_pos hn _
  have hfnn : 0 ≤ (P.Λq * √75 / P.A.c3 / P.κ) ^ P.A.p :=
    pow_nonneg (div_nonneg (div_nonneg (mul_nonneg hΛ (Real.sqrt_nonneg _)) hc3.le) hκ.le) _
  have hK := fail_Kr2_le P hp
  have hr := fail_r_le P hp hc0
  have hr0 : 0 ≤ P.r := by linarith [hp.r_ge]
  have hY3 : P.r ^ 3 ≤ (5 * P.ell * √(P.n : ℝ) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.A.cR0)) ^ 3 :=
    pow_le_pow_left₀ hr0 hr 3
  rw [fail_item3Fail_eq P hp hc3]
  have step1 : (P.K : ℝ) * P.r ^ 2 * (P.Λq * √75 / P.A.c3 / P.κ) ^ P.A.p ≤
      (8 * √2 + 1) * P.r ^ 3 * (P.Λq * √75 / P.A.c3 / P.κ) ^ P.A.p :=
    mul_le_mul_of_nonneg_right hK hfnn
  have step2 : (8 * √2 + 1) * P.r ^ 3 * (P.Λq * √75 / P.A.c3 / P.κ) ^ P.A.p ≤
      (8 * √2 + 1) * (5 * P.ell * √(P.n : ℝ) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.A.cR0)) ^ 3 *
        (P.Λq * √75 / P.A.c3 / P.κ) ^ P.A.p := by
    apply mul_le_mul_of_nonneg_right _ hfnn
    exact mul_le_mul_of_nonneg_left hY3 (by positivity)
  refine step1.trans (step2.trans (le_of_eq ?_))
  have hκp : P.κ ^ P.A.p = (P.n : ℝ) ^ ((P.E.k : ℝ) * (P.A.p : ℝ)) := by
    show ((P.n : ℝ) ^ (P.E.k : ℝ)) ^ P.A.p = _
    rw [fail_pow_rpow _ _ hn.le]
  have hid := fail_id_three (P.n : ℝ) (P.E.ρ : ℝ) ((P.E.k : ℝ) * (P.A.p : ℝ)) hn
  rw [← hκp] at hid
  have hX : (P.n : ℝ) ^ ((3 / 2 : ℝ) - 3 * (P.E.ρ : ℝ) - (P.E.k : ℝ) * (P.A.p : ℝ)) =
      (√(P.n : ℝ)) ^ 3 / (((P.n : ℝ) ^ (P.E.ρ : ℝ)) ^ 3 * P.κ ^ P.A.p) := by
    rw [eq_div_iff (mul_pos (pow_pos hρ 3) (pow_pos hκ _)).ne']
    exact hid
  rw [hX, div_pow (P.Λq * √75 / P.A.c3) P.κ P.A.p]
  have hc0' : P.A.cR0 ≠ 0 := hc0.ne'
  have hρ' : (P.n : ℝ) ^ (P.E.ρ : ℝ) ≠ 0 := hρ.ne'
  have hκ' : P.κ ≠ 0 := hκ.ne'
  have hc3' : P.A.c3 ≠ 0 := hc3.ne'
  have hκp' : P.κ ^ P.A.p ≠ 0 := pow_ne_zero _ hκ'
  field_simp
  ring

/-- The `δ'` term of `K r² p_st`. -/
theorem fail_delta_le (P : Point) (hp : Point.Pos P) (hc0 : 0 < P.A.cR0) :
    (P.K : ℝ) * P.r ^ 2 * (3 * P.stage.δ') ≤
      (8 * √2 + 1) * 125 / P.A.cR0 ^ 3 * 3 * Real.log ((P.n : ℝ) / P.G) ^ 3 *
        (P.n : ℝ) ^ ((3 / 2 : ℝ) - 3 * (P.E.ρ : ℝ) - 2) := by
  rw [show Real.log ((P.n : ℝ) / P.G) = P.ell from rfl]
  have hn : (0 : ℝ) < P.n := by exact_mod_cast (show 0 < P.n by have := hp.n_ge; omega)
  have hρ : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) := Real.rpow_pos_of_pos hn _
  have hK := fail_Kr2_le P hp
  have hr := fail_r_le P hp hc0
  have hr0 : 0 ≤ P.r := by linarith [hp.r_ge]
  have hY3 : P.r ^ 3 ≤ (5 * P.ell * √(P.n : ℝ) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.A.cR0)) ^ 3 :=
    pow_le_pow_left₀ hr0 hr 3
  have hδ : P.stage.δ' = ((P.n : ℝ) ^ 2)⁻¹ := rfl
  have hδ0 : 0 ≤ 3 * P.stage.δ' := by rw [hδ]; positivity
  have hid := fail_id_three (P.n : ℝ) (P.E.ρ : ℝ) 2 hn
  rw [Real.rpow_two] at hid
  have hX : (P.n : ℝ) ^ ((3 / 2 : ℝ) - 3 * (P.E.ρ : ℝ) - 2) =
      (√(P.n : ℝ)) ^ 3 / (((P.n : ℝ) ^ (P.E.ρ : ℝ)) ^ 3 * (P.n : ℝ) ^ 2) := by
    rw [eq_div_iff (mul_pos (pow_pos hρ 3) (pow_pos hn 2)).ne']
    exact hid
  have step1 : (P.K : ℝ) * P.r ^ 2 * (3 * P.stage.δ') ≤ (8 * √2 + 1) * P.r ^ 3 * (3 * P.stage.δ') :=
    mul_le_mul_of_nonneg_right hK hδ0
  have step2 : (8 * √2 + 1) * P.r ^ 3 * (3 * P.stage.δ') ≤
      (8 * √2 + 1) * (5 * P.ell * √(P.n : ℝ) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.A.cR0)) ^ 3 *
        (3 * P.stage.δ') := by
    apply mul_le_mul_of_nonneg_right _ hδ0
    exact mul_le_mul_of_nonneg_left hY3 (by positivity)
  refine step1.trans (step2.trans (le_of_eq ?_))
  rw [hδ, hX]
  have hc0' : P.A.cR0 ≠ 0 := hc0.ne'
  have hρ' : (P.n : ℝ) ^ (P.E.ρ : ℝ) ≠ 0 := hρ.ne'
  have hn' : (P.n : ℝ) ≠ 0 := hn.ne'
  field_simp
  ring

/-- The burn-in of the calibrated stage is at least `12 R₀² C₀ κ²/G²` steps. -/
theorem fail_burn_ge (P : Point) (hp : Point.Pos P) :
    12 * (P.R0 ^ 2 * P.C0 * P.κ ^ 2 / P.G ^ 2) ≤ (P.stage.burn : ℝ) := by
  have hκo := P.shares_κo
  have hn : (0 : ℝ) < P.n := by exact_mod_cast (show 0 < P.n by have := hp.n_ge; omega)
  have hG : 0 < P.G := hp.G_pos
  have hR : 0 < P.R0 := hp.R0_pos
  have hC0 : 0 < P.C0 := by linarith [hp.C0_ge]
  have hκ : 0 < P.κ := by linarith [hp.κ_ge]
  have hG' : P.G ≠ 0 := hG.ne'
  have hn' : (P.n : ℝ) ≠ 0 := hn.ne'
  have hT : 2 * P.stage.T / (P.n : ℝ) = 2 * (P.R0 ^ 2 * P.C0 * P.κ ^ 2 / P.G ^ 2) := by
    show 2 * ((P.R0 ^ 2 / P.G) / (P.G / (P.C0 * P.stage.κ ^ 2 * (P.n : ℝ)))) / (P.n : ℝ) = _
    rw [hκo]
    field_simp
  have hceil : 2 * P.stage.T / (P.n : ℝ) ≤ (⌈2 * P.stage.T / (P.stage.B0 : ℝ)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hburn : (P.stage.burn : ℝ) = (P.Mb : ℝ) * (⌈2 * P.stage.T / (P.stage.B0 : ℝ)⌉₊ : ℝ) := by
    unfold StageParams.burn
    push_cast
    rfl
  have hM : (6 : ℝ) ≤ (P.Mb : ℝ) := by exact_mod_cast hp.Mb_ge
  have h0 : 0 ≤ 2 * P.stage.T / (P.n : ℝ) := by
    rw [hT]
    positivity
  have key := mul_le_mul hM hceil h0 (by linarith)
  rw [hT] at key
  rw [hburn]
  linarith

/-- The noise term of the calibrated stage: `noiseFail ≤ 7 n G²/(4 R₀² C₀ κ²)`. -/
theorem fail_noiseFail_le (P : Point) (hp : Point.Pos P) :
    P.stage.noiseFail ≤ 7 * (P.n : ℝ) * P.G ^ 2 / (4 * P.R0 ^ 2 * P.C0 * P.κ ^ 2) := by
  have hn : (0 : ℝ) < P.n := by exact_mod_cast (show 0 < P.n by have := hp.n_ge; omega)
  have hN1000 : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hG : 0 < P.G := hp.G_pos
  have hR : 0 < P.R0 := hp.R0_pos
  have hC0 : 0 < P.C0 := by linarith [hp.C0_ge]
  have hκ : 0 < P.κ := by linarith [hp.κ_ge]
  have hb := fail_burn_ge P hp
  have hW : 0 < P.R0 ^ 2 * P.C0 * P.κ ^ 2 / P.G ^ 2 := by positivity
  have hbpos : 0 < (P.stage.burn : ℝ) := lt_of_lt_of_le (by linarith) hb
  have h180 : (180 : ℝ) ≤ P.n * P.n := by nlinarith
  have hB : (P.stage.B0 : ℝ) = (P.n : ℝ) := rfl
  unfold StageParams.noiseFail
  rw [hB]
  have h1 : 180 / ((P.n : ℝ) * P.stage.burn) ≤ (P.n : ℝ) / P.stage.burn := by
    rw [div_le_div_iff₀ (mul_pos hn hbpos) hbpos]
    nlinarith [mul_nonneg (sub_nonneg.2 h180) hbpos.le]
  have h2 : (P.n : ℝ) / P.stage.burn + 20 * (P.n : ℝ) / P.stage.burn =
      21 * (P.n : ℝ) / P.stage.burn := by ring
  have h3 : 21 * (P.n : ℝ) / P.stage.burn ≤
      21 * (P.n : ℝ) / (12 * (P.R0 ^ 2 * P.C0 * P.κ ^ 2 / P.G ^ 2)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hb
  have h4 : 21 * (P.n : ℝ) / (12 * (P.R0 ^ 2 * P.C0 * P.κ ^ 2 / P.G ^ 2)) =
      7 * (P.n : ℝ) * P.G ^ 2 / (4 * P.R0 ^ 2 * P.C0 * P.κ ^ 2) := by
    field_simp
    ring
  linarith [h1, h2, h3, h4]

/-- The noise term, first form: `K r² noiseFail ≤ (8√2+1) 7 r⁵ G²/(100 n κ²)`. -/
theorem fail_noise_mid (P : Point) (hp : Point.Pos P) :
    (P.K : ℝ) * P.r ^ 2 * P.stage.noiseFail ≤
      (8 * √2 + 1) * 7 * P.r ^ 5 * P.G ^ 2 / (100 * (P.n : ℝ) * P.κ ^ 2) := by
  have hn : (0 : ℝ) < P.n := by exact_mod_cast (show 0 < P.n by have := hp.n_ge; omega)
  have hG : 0 < P.G := hp.G_pos
  have hR : 0 < P.R0 := hp.R0_pos
  have hC0 : 0 < P.C0 := by linarith [hp.C0_ge]
  have hκ : 0 < P.κ := by linarith [hp.κ_ge]
  have hrR : P.r * P.R0 = P.D := div_mul_cancel₀ P.D hR.ne'
  have hND : (P.n : ℝ) ≤ P.D := le_trans hp.D1_ge hp.D1_le_D
  have hr0 : 0 ≤ P.r := by linarith [hp.r_ge]
  have hK := fail_Kr2_le P hp
  have hnf := fail_noiseFail_le P hp
  have hsq : (P.n : ℝ) ^ 2 ≤ P.r ^ 2 * P.R0 ^ 2 := by
    have e : (P.r * P.R0) ^ 2 = P.r ^ 2 * P.R0 ^ 2 := by ring
    rw [← e, hrR]
    nlinarith
  have key2 : 25 * (P.n : ℝ) ^ 2 ≤ P.r ^ 2 * P.R0 ^ 2 * P.C0 := by
    have hC := hp.C0_ge
    have hq : 0 ≤ P.r ^ 2 * P.R0 ^ 2 := by positivity
    nlinarith
  have hGk : 0 ≤ P.G ^ 2 * P.κ ^ 2 := by positivity
  have hden1 : 0 < 4 * P.R0 ^ 2 * P.C0 * P.κ ^ 2 := by positivity
  have hden2 : 0 < 100 * (P.n : ℝ) * P.κ ^ 2 :=
    mul_pos (mul_pos (by norm_num) hn) (pow_pos hκ 2)
  have hX : 7 * (P.n : ℝ) * P.G ^ 2 / (4 * P.R0 ^ 2 * P.C0 * P.κ ^ 2) ≤
      7 * P.r ^ 2 * P.G ^ 2 / (100 * (P.n : ℝ) * P.κ ^ 2) := by
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith [mul_le_mul_of_nonneg_left key2 hGk]
  calc (P.K : ℝ) * P.r ^ 2 * P.stage.noiseFail
      ≤ (P.K : ℝ) * P.r ^ 2 * (7 * (P.n : ℝ) * P.G ^ 2 / (4 * P.R0 ^ 2 * P.C0 * P.κ ^ 2)) :=
        mul_le_mul_of_nonneg_left hnf (by positivity)
    _ ≤ (8 * √2 + 1) * P.r ^ 3 * (7 * (P.n : ℝ) * P.G ^ 2 / (4 * P.R0 ^ 2 * P.C0 * P.κ ^ 2)) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
    _ ≤ (8 * √2 + 1) * P.r ^ 3 * (7 * P.r ^ 2 * P.G ^ 2 / (100 * (P.n : ℝ) * P.κ ^ 2)) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = (8 * √2 + 1) * 7 * P.r ^ 5 * P.G ^ 2 / (100 * (P.n : ℝ) * P.κ ^ 2) := by ring

/-- The noise term of `K r² p_st`: `≤ (8√2+1) 7 3125/(100 c_R0⁵) ℓ⁵ n^{3/2 - 5ρ - 2g - 2k}`. -/
theorem fail_noise_le (P : Point) (hp : Point.Pos P) (hc0 : 0 < P.A.cR0) :
    (P.K : ℝ) * P.r ^ 2 * P.stage.noiseFail ≤
      (8 * √2 + 1) * 7 * 3125 / (100 * P.A.cR0 ^ 5) * Real.log ((P.n : ℝ) / P.G) ^ 5 *
        (P.n : ℝ) ^ ((3 / 2 : ℝ) - 5 * (P.E.ρ : ℝ) - 2 * (P.E.g : ℝ) - 2 * (P.E.k : ℝ)) := by
  rw [show Real.log ((P.n : ℝ) / P.G) = P.ell from rfl]
  have hn : (0 : ℝ) < P.n := by exact_mod_cast (show 0 < P.n by have := hp.n_ge; omega)
  have hG : 0 < P.G := hp.G_pos
  have hG0 : 0 ≤ P.G := hG.le
  have hρ : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) := Real.rpow_pos_of_pos hn _
  have hk : 0 < (P.n : ℝ) ^ (P.E.k : ℝ) := Real.rpow_pos_of_pos hn _
  have hmid := fail_noise_mid P hp
  have hr := fail_r_le P hp hc0
  have hr0 : 0 ≤ P.r := by linarith [hp.r_ge]
  have hr5 : P.r ^ 5 ≤ (5 * P.ell * √(P.n : ℝ) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.A.cR0)) ^ 5 :=
    pow_le_pow_left₀ hr0 hr 5
  have hGG : P.G ^ 2 ≤ (P.n : ℝ) ^ (-(2 * (P.E.g : ℝ))) := by
    calc P.G ^ 2 ≤ ((P.n : ℝ) ^ (-(P.E.g : ℝ))) ^ 2 := pow_le_pow_left₀ hG0 hp.G_le 2
      _ = (P.n : ℝ) ^ (-(P.E.g : ℝ) * ((2 : ℕ) : ℝ)) := fail_pow_rpow _ _ hn.le 2
      _ = (P.n : ℝ) ^ (-(2 * (P.E.g : ℝ))) := by congr 1; push_cast; ring
  have hid := fail_id_five (P.n : ℝ) (P.E.ρ : ℝ) (P.E.g : ℝ) (P.E.k : ℝ) hn
  simp only [Real.rpow_one] at hid
  have hX5 : (P.n : ℝ) ^ ((3 / 2 : ℝ) - 5 * (P.E.ρ : ℝ) - 2 * (P.E.g : ℝ) - 2 * (P.E.k : ℝ)) =
      (√(P.n : ℝ)) ^ 5 * (P.n : ℝ) ^ (-(2 * (P.E.g : ℝ))) /
        (((P.n : ℝ) ^ (P.E.ρ : ℝ)) ^ 5 * (P.n : ℝ) * ((P.n : ℝ) ^ (P.E.k : ℝ)) ^ 2) := by
    rw [eq_div_iff (mul_pos (mul_pos (pow_pos hρ 5) hn) (pow_pos hk 2)).ne']
    exact hid
  have hℓ0 : 0 ≤ P.ell := by linarith [hp.ell_ge]
  have hY0 : 0 ≤ 5 * P.ell * √(P.n : ℝ) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.A.cR0) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hℓ0) (Real.sqrt_nonneg _)) (mul_pos hρ hc0).le
  have hchain : (8 * √2 + 1) * 7 * P.r ^ 5 * P.G ^ 2 / (100 * (P.n : ℝ) * P.κ ^ 2) ≤
      (8 * √2 + 1) * 7 * (5 * P.ell * √(P.n : ℝ) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.A.cR0)) ^ 5 *
        (P.n : ℝ) ^ (-(2 * (P.E.g : ℝ))) / (100 * (P.n : ℝ) * P.κ ^ 2) := by
    gcongr
  have hκdef : P.κ = (P.n : ℝ) ^ (P.E.k : ℝ) := rfl
  have hc0' : P.A.cR0 ≠ 0 := hc0.ne'
  have hρ' : (P.n : ℝ) ^ (P.E.ρ : ℝ) ≠ 0 := hρ.ne'
  have hn' : (P.n : ℝ) ≠ 0 := hn.ne'
  have hk' : (P.n : ℝ) ^ (P.E.k : ℝ) ≠ 0 := hk.ne'
  calc (P.K : ℝ) * P.r ^ 2 * P.stage.noiseFail ≤ _ := hmid
    _ ≤ _ := hchain
    _ = (8 * √2 + 1) * 7 * 3125 / (100 * P.A.cR0 ^ 5) * P.ell ^ 5 *
        (P.n : ℝ) ^ ((3 / 2 : ℝ) - 5 * (P.E.ρ : ℝ) - 2 * (P.E.g : ℝ) - 2 * (P.E.k : ℝ)) := by
      rw [hκdef, hX5]
      field_simp
      ring

/-- `StageFailSpec`: at every large `n`, uniformly in `G` in the range, `K r² p_st` is at most the budget `pstBudget`,
for every valid input. -/
theorem stageFail (hP : PosSpec) : StageFailSpec := by
  intro I hI
  have hc1 : 0 < I.c1 := hI.c1_pos
  have hg : 0 ≤ (I.E.g : ℝ) := hI.g_pos.le
  have hk : (0 : ℝ) ≤ (I.aw : ℝ) := Nat.cast_nonneg _
  have hkaw : 0 ≤ (I.aw : ℝ) * I.c1 := mul_nonneg hk hc1.le
  have hρ : 0 < (I.E.ρ : ℝ) := hI.ρ_pos
  have hBud : 0 < I.A.pstBudget / 3 := by have := hI.abs.pstBudget_pos; linarith
  have hc0 : 0 < I.A.cR0 := hI.abs.cR0_pos
  have hc3 : 0 < I.A.c3 := hI.abs.c3_pos
  have hΛ : 0 ≤ I.Λq := hI.Λq_pos.le
  -- the three exponents lie strictly below zero after the room `c₁ j` of the polylogarithm
  have x1 : (3 / 2 : ℝ) - 3 * (I.E.ρ : ℝ) - (I.E.k : ℝ) * (I.A.p : ℝ) + ((3 : ℕ) : ℝ) * I.c1 < 0 := by
    push_cast
    nlinarith [hI.moment]
  have x2 : (3 / 2 : ℝ) - 3 * (I.E.ρ : ℝ) - 2 + ((3 : ℕ) : ℝ) * I.c1 < 0 := by
    push_cast
    nlinarith [hI.shares]
  have x3 : (3 / 2 : ℝ) - 5 * (I.E.ρ : ℝ) - 2 * (I.E.g : ℝ) - 2 * (I.E.k : ℝ) + ((5 : ℕ) : ℝ) * I.c1 < 0 := by
    push_cast
    nlinarith [hI.noise]
  obtain ⟨β1, hβ1⟩ : ∃ β : ℝ,
      β = ((3 / 2 : ℝ) - 3 * (I.E.ρ : ℝ) - (I.E.k : ℝ) * (I.A.p : ℝ) + ((3 : ℕ) : ℝ) * I.c1) / 2 :=
    ⟨_, rfl⟩
  obtain ⟨β2, hβ2⟩ : ∃ β : ℝ, β = ((3 / 2 : ℝ) - 3 * (I.E.ρ : ℝ) - 2 + ((3 : ℕ) : ℝ) * I.c1) / 2 :=
    ⟨_, rfl⟩
  obtain ⟨β3, hβ3⟩ : ∃ β : ℝ,
      β = ((3 / 2 : ℝ) - 5 * (I.E.ρ : ℝ) - 2 * (I.E.g : ℝ) - 2 * (I.E.k : ℝ) + ((5 : ℕ) : ℝ) * I.c1) / 2 :=
    ⟨_, rfl⟩
  have t1 := Inputs.eventually_polylog_le (I := I) hc1 hg
    ((8 * √2 + 1) * 125 / I.A.cR0 ^ 3 * (I.Λq * √75 / I.A.c3) ^ I.A.p)
    ((3 / 2 : ℝ) - 3 * (I.E.ρ : ℝ) - (I.E.k : ℝ) * (I.A.p : ℝ)) β1 3 (by rw [hβ1]; linarith)
  have t2 := Inputs.eventually_polylog_le (I := I) hc1 hg ((8 * √2 + 1) * 125 / I.A.cR0 ^ 3 * 3)
    ((3 / 2 : ℝ) - 3 * (I.E.ρ : ℝ) - 2) β2 3 (by rw [hβ2]; linarith)
  have t3 := Inputs.eventually_polylog_le (I := I) hc1 hg ((8 * √2 + 1) * 7 * 3125 / (100 * I.A.cR0 ^ 5))
    ((3 / 2 : ℝ) - 5 * (I.E.ρ : ℝ) - 2 * (I.E.g : ℝ) - 2 * (I.E.k : ℝ)) β3 5 (by rw [hβ3]; linarith)
  have s1 := fail_eventually_rpow_le I β1 (I.A.pstBudget / 3) (by rw [hβ1]; linarith) hBud
  have s2 := fail_eventually_rpow_le I β2 (I.A.pstBudget / 3) (by rw [hβ2]; linarith) hBud
  have s3 := fail_eventually_rpow_le I β3 (I.A.pstBudget / 3) (by rw [hβ3]; linarith) hBud
  obtain ⟨N0, hN⟩ := (hP I hI).and (t1.and (s1.and (t2.and (s2.and (t3.and s3)))))
  refine ⟨N0, fun n hn G hG => ?_⟩
  obtain ⟨hpP, h1, s1', h2, s2', h3, s3'⟩ := hN n hn G hG
  have h1' : (8 * √2 + 1) * 125 / I.A.cR0 ^ 3 * (I.Λq * √75 / I.A.c3) ^ I.A.p * (n : ℝ) ^
      ((3 / 2 : ℝ) - 3 * (I.E.ρ : ℝ) - (I.E.k : ℝ) * (I.A.p : ℝ)) * Real.log ((n : ℝ) / G) ^ 3 ≤
      (n : ℝ) ^ β1 := h1
  have h2' : (8 * √2 + 1) * 125 / I.A.cR0 ^ 3 * 3 * (n : ℝ) ^
      ((3 / 2 : ℝ) - 3 * (I.E.ρ : ℝ) - 2) * Real.log ((n : ℝ) / G) ^ 3 ≤ (n : ℝ) ^ β2 := h2
  have h3' : (8 * √2 + 1) * 7 * 3125 / (100 * I.A.cR0 ^ 5) * (n : ℝ) ^
      ((3 / 2 : ℝ) - 5 * (I.E.ρ : ℝ) - 2 * (I.E.g : ℝ) - 2 * (I.E.k : ℝ)) *
      Real.log ((n : ℝ) / G) ^ 5 ≤ (n : ℝ) ^ β3 := h3
  have s1'' : (n : ℝ) ^ β1 ≤ I.A.pstBudget / 3 := s1'
  have s2'' : (n : ℝ) ^ β2 ≤ I.A.pstBudget / 3 := s2'
  have s3'' : (n : ℝ) ^ β3 ≤ I.A.pstBudget / 3 := s3'
  have A1 : ((⟨I, n, G⟩ : Point).K : ℝ) * (⟨I, n, G⟩ : Point).r ^ 2 *
      (⟨I, n, G⟩ : Point).stage.item3Fail ≤
      (8 * √2 + 1) * 125 / I.A.cR0 ^ 3 * (I.Λq * √75 / I.A.c3) ^ I.A.p * Real.log ((n : ℝ) / G) ^ 3 *
        (n : ℝ) ^ ((3 / 2 : ℝ) - 3 * (I.E.ρ : ℝ) - (I.E.k : ℝ) * (I.A.p : ℝ)) :=
    fail_item3_le ⟨I, n, G⟩ hpP hc0 hc3 hΛ
  have A2 : ((⟨I, n, G⟩ : Point).K : ℝ) * (⟨I, n, G⟩ : Point).r ^ 2 *
      (3 * (⟨I, n, G⟩ : Point).stage.δ') ≤
      (8 * √2 + 1) * 125 / I.A.cR0 ^ 3 * 3 * Real.log ((n : ℝ) / G) ^ 3 *
        (n : ℝ) ^ ((3 / 2 : ℝ) - 3 * (I.E.ρ : ℝ) - 2) :=
    fail_delta_le ⟨I, n, G⟩ hpP hc0
  have A3 : ((⟨I, n, G⟩ : Point).K : ℝ) * (⟨I, n, G⟩ : Point).r ^ 2 *
      (⟨I, n, G⟩ : Point).stage.noiseFail ≤
      (8 * √2 + 1) * 7 * 3125 / (100 * I.A.cR0 ^ 5) * Real.log ((n : ℝ) / G) ^ 5 *
        (n : ℝ) ^ ((3 / 2 : ℝ) - 5 * (I.E.ρ : ℝ) - 2 * (I.E.g : ℝ) - 2 * (I.E.k : ℝ)) :=
    fail_noise_le ⟨I, n, G⟩ hpP hc0
  have hdec : ((⟨I, n, G⟩ : Point).K : ℝ) * (⟨I, n, G⟩ : Point).r ^ 2 *
      (⟨I, n, G⟩ : Point).stage.pst =
      ((⟨I, n, G⟩ : Point).K : ℝ) * (⟨I, n, G⟩ : Point).r ^ 2 *
        (⟨I, n, G⟩ : Point).stage.item3Fail +
      ((⟨I, n, G⟩ : Point).K : ℝ) * (⟨I, n, G⟩ : Point).r ^ 2 * (3 * (⟨I, n, G⟩ : Point).stage.δ') +
      ((⟨I, n, G⟩ : Point).K : ℝ) * (⟨I, n, G⟩ : Point).r ^ 2 *
        (⟨I, n, G⟩ : Point).stage.noiseFail := by
    unfold StageParams.pst
    ring
  show ((⟨I, n, G⟩ : Point).K : ℝ) * (⟨I, n, G⟩ : Point).r ^ 2 * (⟨I, n, G⟩ : Point).stage.pst ≤
    I.A.pstBudget
  linarith [hdec, A1, A2, A3, h1', h2', h3', s1'', s2'', s3'']

end BcoDim.Main
