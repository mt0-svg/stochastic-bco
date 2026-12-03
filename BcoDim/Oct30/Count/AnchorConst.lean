/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Top.RegAnchor

@[expose] public section

/-!
# The anchor's constants: an upper bound on `η n / F_max`

`LGConst.HorizonOK` bounds `F_max/(η n₁)` from above (`5 F_max/η ≤ h n₁`). Lemma 4.8 of the paper needs the
other direction, to bound the `ρ_v` of link 1 at the point `v = 0` (`f2_linkRho_zero`), which link 1 asks at most
`9.9` and the depth `1.01 D⋆` at most `1/100`. From the definitions of Anchor/Defs.lean (`D_max ≥ C_D`, `F_max ≥ C_F d²`
since `L_P ≥ 1`, `anchorPar_LP_bounds`):

* `eta_n_div_Fmax_le`: `η n/F_max ≤ (c_η/(C_D C_F)) (n/d³)^{1/2}` for `d ≥ 1`, `n ≥ 2`;
* `eta_horizon_div_Fmax_le`: at the horizon `n₁ = ⌈C_hor d³ log⁸(2d/h)/h²⌉`,
  `η n₁/F_max ≤ (c_η/(C_D C_F)) (C_hor^{1/2} log⁴(2d/h)/h + 1)`;
* a bound on `ρ₀`: `ρ₀ ≤ (2/5) (Δ/c_E) (c_η/(C_D C_F)) (C_hor^{1/2} log⁴(2d/h)/h + 1)` when
  `e(m₁) - f(x°) ≤ Δ`.

The condition `ρ₀ ≤ 1/100` itself is a condition of the regime of the assembly.
-/

open Real Metric

namespace BcoDim.Oct30.Count

open Anchor Alone

variable {k : LGConst} {d : ℕ}

/-- `η n/F_max ≤ (c_η/(C_D C_F)) (n/d³)^{1/2}` at the anchor's parameters, for `d ≥ 1` and `n ≥ 2`. -/
theorem eta_n_div_Fmax_le (hk : k.Valid) (hd : 1 ≤ d) {n : ℕ} (hn : 2 ≤ n) :
    (anchorPar k d n).eta * n / (anchorPar k d n).Fmax ≤ k.ceta / (k.CD * k.CF) * √((n : ℝ) / d ^ 3) := by
  set p := anchorPar k d n with hp
  obtain ⟨hL1, -⟩ := anchorPar_LP_bounds hk hd hn
  have hce := hk.pos.1
  have hCF : 0 < k.CF := by linarith [hk.pos.2.2]
  have hCD : 0 < k.CD := by linarith [hk.R2]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsL : 1 ≤ √p.LP := Real.one_le_sqrt.2 hL1
  have hDm : k.CD ≤ p.Dmax := by
    show k.CD ≤ k.CD * (1 + √(d : ℝ) / d) * √p.LP
    have h1 : 1 ≤ 1 + √(d : ℝ) / d := le_add_of_nonneg_right (by positivity)
    have h2 : k.CD * 1 ≤ k.CD * (1 + √(d : ℝ) / d) := mul_le_mul_of_nonneg_left h1 hCD.le
    have h3 : k.CD * (1 + √(d : ℝ) / d) * 1 ≤ k.CD * (1 + √(d : ℝ) / d) * √p.LP :=
      mul_le_mul_of_nonneg_left hsL (by positivity)
    linarith
  have hDpos : 0 < p.Dmax := hCD.trans_le hDm
  have hmin0 : 0 ≤ min (√((d : ℝ) / n)) (1 / (d * √p.LP)) := le_min (Real.sqrt_nonneg _) (by positivity)
  have heta : p.eta ≤ k.ceta / k.CD * √((d : ℝ) / n) := by
    show k.ceta / p.Dmax * min (√((d : ℝ) / n)) (1 / (d * √p.LP)) ≤ _
    calc k.ceta / p.Dmax * min (√((d : ℝ) / n)) (1 / (d * √p.LP)) ≤ k.ceta / p.Dmax * √((d : ℝ) / n) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ k.ceta / k.CD * √((d : ℝ) / n) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hce.le hCD hDm) (Real.sqrt_nonneg _)
  have heta0 : 0 ≤ p.eta := by
    show 0 ≤ k.ceta / p.Dmax * min (√((d : ℝ) / n)) (1 / (d * √p.LP))
    exact mul_nonneg (by positivity) hmin0
  have hF : k.CF * (d : ℝ) ^ 2 ≤ p.Fmax := by
    show k.CF * (d : ℝ) ^ 2 ≤ k.CF * (d : ℝ) ^ 2 * p.LP ^ 3
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1)
  have hF0 : 0 < k.CF * (d : ℝ) ^ 2 := by positivity
  have key : √((n : ℝ) / d ^ 3) = √((d : ℝ) / n) * (n / d ^ 2) := by
    have e : (n : ℝ) / d ^ 3 = (d / n) * (n / d ^ 2) ^ 2 := by
      field_simp
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  calc p.eta * n / p.Fmax ≤ p.eta * n / (k.CF * (d : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg heta0 hn0.le) hF0 hF
    _ ≤ k.ceta / k.CD * √((d : ℝ) / n) * n / (k.CF * (d : ℝ) ^ 2) := by
        gcongr
    _ = k.ceta / (k.CD * k.CF) * √((n : ℝ) / d ^ 3) := by
        rw [key]
        field_simp

/-- At the anchor's horizon `n₁ = ⌈C_hor d³ log⁸(2d/h)/h²⌉`, for `0 < h ≤ 1`:
`η n₁/F_max ≤ (c_η/(C_D C_F)) (C_hor^{1/2} log⁴(2d/h)/h + 1)`. -/
theorem eta_horizon_div_Fmax_le (hk : k.Valid) (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hn : 2 ≤ anchorHorizon k d h) :
    (anchorPar k d (anchorHorizon k d h)).eta * anchorHorizon k d h /
        (anchorPar k d (anchorHorizon k d h)).Fmax ≤
      k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * d / h) ^ 4 / h + 1) := by
  have hce := hk.pos.1
  have hCF : 0 < k.CF := by linarith [hk.pos.2.2]
  have hCD : 0 < k.CD := by linarith [hk.R2]
  refine (eta_n_div_Fmax_le hk hd hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set L := log (2 * (d : ℝ) / h) with hLdef
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hh]; linarith)
  have hq : 0 < (d : ℝ) ^ 3 * L ^ 8 / h ^ 2 := by positivity
  have e : k.Chor * (d : ℝ) ^ 3 * L ^ 8 / h ^ 2 = k.Chor * ((d : ℝ) ^ 3 * L ^ 8 / h ^ 2) := by ring
  have hdef : anchorHorizon k d h = ⌈k.Chor * (d : ℝ) ^ 3 * L ^ 8 / h ^ 2⌉₊ := rfl
  have hC : 0 ≤ k.Chor := by
    by_contra hneg
    rw [not_le] at hneg
    have hx : k.Chor * (d : ℝ) ^ 3 * L ^ 8 / h ^ 2 ≤ 0 := by
      rw [e]
      exact (mul_neg_of_neg_of_pos hneg hq).le
    have h0 := Nat.ceil_eq_zero.2 hx
    rw [hdef, h0] at hn
    exact absurd hn (by norm_num)
  have hx0 : 0 ≤ k.Chor * (d : ℝ) ^ 3 * L ^ 8 / h ^ 2 := by rw [e]; positivity
  have h1 : (anchorHorizon k d h : ℝ) ≤ k.Chor * (d : ℝ) ^ 3 * L ^ 8 / h ^ 2 + 1 := by
    rw [hdef]
    exact (Nat.ceil_lt_add_one hx0).le
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
  have h2 : (anchorHorizon k d h : ℝ) / d ^ 3 ≤ k.Chor * L ^ 8 / h ^ 2 + 1 := by
    rw [div_le_iff₀ (by positivity)]
    have e2 : k.Chor * (d : ℝ) ^ 3 * L ^ 8 / h ^ 2 = k.Chor * L ^ 8 / h ^ 2 * (d : ℝ) ^ 3 := by ring
    rw [add_mul, one_mul]
    linarith
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, h2.trans ?_⟩
  have hs : √k.Chor ^ 2 = k.Chor := Real.sq_sqrt hC
  have e3 : (√k.Chor * L ^ 4 / h + 1) ^ 2 = √k.Chor ^ 2 * L ^ 8 / h ^ 2 + 2 * (√k.Chor * L ^ 4 / h) + 1 := by
    field_simp
    ring
  rw [e3, hs]
  have : 0 ≤ 2 * (√k.Chor * L ^ 4 / h) := by positivity
  linarith

