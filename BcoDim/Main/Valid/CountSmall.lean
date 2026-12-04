/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Valid.CountId
public import BcoDim.Main.Valid.SharesBound

@[expose] public section

/-!
# The count's vanishing quantities at the run's parameters

`Point.CntSmall t` (BcoDim/Main/Valid/CountId.lean) holds at every large `n`, uniformly in `G` in the range, for every
valid input and every `t ∈ (0, 1]`. The stage's shares vanish at the rate `n^{-ρ}` up to logarithms, the ratio `r = D/R₀`
grows like `n^{1/2}` over `n^{ρ}` up to logarithms, and the logarithm `λ_δ = log(128 n)` is at most `6ℓ`, so each quantity of
`CntSmall` is a power of `n` times a power of `ℓ`, which the polylogarithmic absorption of BcoDim/Main/Asymp.lean
sends below the stated bound.

The generic inequalities come first, then the pointwise facts at a point, then the wrapper `eventually_cntSmall`.
-/

open Real

namespace BcoDim.Main

/-- The reciprocal of `b` is at most `c/x` when `x ≤ c b` and `x, b > 0`. -/
theorem small_inv_of {b x c : ℝ} (hb : 0 < b) (hx : 0 < x) (h : x ≤ c * b) : 1 / b ≤ c / x := by
  rw [div_le_div_iff₀ hb hx]
  linarith

/-- The span's ratio `(b_F + b_S)²/b_F ≤ 4 C³ x M L⁴`, from `b_F, b_S ≤ C x L²`, `x ≤ C M b_Lip ≤ C M b_F`. -/
theorem small_sp_alg {bF bS bLip x C L M : ℝ} (hx : 0 < x) (hC : 0 < C) (hM : 0 ≤ M) (hbLip : 0 < bLip)
    (hbF : bF ≤ C * x * L ^ 2) (hbS : bS ≤ C * x * L ^ 2) (hbS0 : 0 ≤ bS) (hlip : x ≤ C * M * bLip)
    (hLF : bLip ≤ bF) : (bF + bS) ^ 2 / bF ≤ 4 * C ^ 3 * x * (M * L ^ 4) := by
  have hbFpos : 0 < bF := lt_of_lt_of_le hbLip hLF
  have hsum0 : 0 ≤ bF + bS := by linarith
  have hsum : bF + bS ≤ 2 * C * x * L ^ 2 := by linarith
  have h1 : (bF + bS) ^ 2 ≤ (2 * C * x * L ^ 2) ^ 2 := pow_le_pow_left₀ hsum0 hsum 2
  have h2 : x ≤ C * M * bF := hlip.trans (mul_le_mul_of_nonneg_left hLF (mul_nonneg hC.le hM))
  have h3 : 4 * C ^ 2 * L ^ 4 * x * x ≤ 4 * C ^ 2 * L ^ 4 * x * (C * M * bF) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [div_le_iff₀ hbFpos]
  nlinarith [h1, h3]

/-- The reciprocal of the ratio `r = D/R₀`: `1/r ≤ A₁ n^ρ ℓ^{a_w}/√n` with `A₁ = c_R0 (1 + C_w 2^{a_w})/5`. -/
theorem small_inv_r_le (P : Point) (hp : P.Pos) (hA0 : 0 ≤ P.A.cR0) (hCw : 0 ≤ P.Cw)
    (hr : P.r = √(P.C0 * P.n) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR))
    (hc : P.cR ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw * P.ell ^ P.aw)) :
    1 / P.r ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / 5 * (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.ell ^ P.aw / √(P.n : ℝ) := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hnpos : (0 : ℝ) < P.n := by linarith
  have hsn : 0 < √(P.n : ℝ) := Real.sqrt_pos.2 hnpos
  have hℓ : 1 ≤ P.ell := hp.ell_ge
  have hℓa : 1 ≤ P.ell ^ P.aw := one_le_pow₀ hℓ
  have hX : 0 ≤ P.Cw * 2 ^ P.aw := mul_nonneg hCw (by positivity)
  have h1 : 1 + P.Cw * 2 ^ P.aw * P.ell ^ P.aw ≤ (1 + P.Cw * 2 ^ P.aw) * P.ell ^ P.aw := by
    nlinarith
  have hT : P.cR ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) * P.ell ^ P.aw := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hA0]
  have hT0 : 0 ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) * P.ell ^ P.aw :=
    mul_nonneg (mul_nonneg hA0 (by linarith)) (by linarith)
  have hC0 : 25 ≤ P.C0 := hp.C0_ge
  have hsq : 5 * √(P.n : ℝ) ≤ √(P.C0 * P.n) := by
    have h2 : (5 * √(P.n : ℝ)) ^ 2 ≤ P.C0 * P.n := by
      rw [mul_pow, Real.sq_sqrt hnpos.le]
      nlinarith
    exact (Real.le_sqrt (by positivity) (mul_nonneg (by linarith) hnpos.le)).2 h2
  have hpow : 0 ≤ (P.n : ℝ) ^ (P.E.ρ : ℝ) := Real.rpow_nonneg hnpos.le _
  have hA : P.cR * (5 * √(P.n : ℝ)) ≤ (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) * P.ell ^ P.aw) * √(P.C0 * P.n) := by
    calc P.cR * (5 * √(P.n : ℝ)) ≤ (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) * P.ell ^ P.aw) * (5 * √(P.n : ℝ)) :=
          mul_le_mul_of_nonneg_right hT (by linarith)
      _ ≤ (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) * P.ell ^ P.aw) * √(P.C0 * P.n) :=
          mul_le_mul_of_nonneg_left hsq hT0
  have key : (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR / √(P.C0 * P.n) ≤
      (P.n : ℝ) ^ (P.E.ρ : ℝ) * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) * P.ell ^ P.aw) / (5 * √(P.n : ℝ)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := mul_le_mul_of_nonneg_left hA hpow
    linarith
  rw [hr, one_div_div]
  refine key.trans (le_of_eq ?_)
  ring

/-- `log(128 n)` lies in `[1, 6ℓ]`. -/
theorem small_lam_bounds (P : Point) (hp : P.Pos) :
    1 ≤ log (128 * (P.n : ℝ)) ∧ log (128 * (P.n : ℝ)) ≤ 6 * P.ell := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hnpos : (0 : ℝ) < P.n := by linarith
  have hl128 : log (128 : ℝ) = 7 * log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
    norm_num
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have hsplit : log (128 * (P.n : ℝ)) = log 128 + log (P.n : ℝ) :=
    Real.log_mul (by norm_num) hnpos.ne'
  have hlogn : 0 ≤ log (P.n : ℝ) := Real.log_nonneg (by linarith)
  have hle : log (P.n : ℝ) ≤ P.ell := P.shares_log_le hp
  have hℓ : 1 ≤ P.ell := hp.ell_ge
  constructor
  · rw [hsplit, hl128]
    linarith
  · rw [hsplit, hl128]
    linarith

/-- `2/δ_c = 128 n`, so `λ_δ = log(128 n)`. -/
theorem small_lam_eq (P : Point) : log (2 / P.δc) = log (128 * (P.n : ℝ)) := by
  congr 1
  unfold Point.δc
  rw [div_div_eq_mul_div]
  ring

/-- The Gaussian tail `√(4 log n)` is at most `√n` for `n ≥ 1000`. -/
theorem small_tail_le (P : Point) (hp : P.Pos) : P.stage.tail ≤ √(P.n : ℝ) := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hnpos : (0 : ℝ) < P.n := by linarith
  have hs2 : (√(P.n : ℝ)) ^ 2 = P.n := Real.sq_sqrt hnpos.le
  have hs0 : 0 ≤ √(P.n : ℝ) := Real.sqrt_nonneg _
  have h8 : 8 ≤ √(P.n : ℝ) := by nlinarith
  have hlog : log (P.n : ℝ) ≤ 2 * √(P.n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hnpos)
    rw [Real.log_sqrt hnpos.le] at h
    linarith
  rw [P.shares_tail_eq]
  apply Real.sqrt_le_sqrt
  nlinarith
/-- The base facts: `R₀/D ≤ t`, `1/K ≤ t²`, `K R₀/D ≤ 8√2 + t`, from `r = D/R₀ ≥ 1`, `s² ≥ 1` and `s²/r ≤ t²/M₀`. -/
theorem small_base_part (r R D K s M0 t : ℝ) (hDr : D = r * R) (hR : 0 < R) (hr1 : 1 ≤ r)
    (hs1 : 1 ≤ s ^ 2) (hK1 : 8 * √2 * r ≤ K) (hK2 : K ≤ 8 * √2 * r + 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hM1 : 1 ≤ M0) (hy : s ^ 2 / r ≤ t ^ 2 / M0) :
    R / D ≤ t ∧ 1 / K ≤ t ^ 2 ∧ K * R / D ≤ 8 * √2 + t := by
  subst hDr
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2n : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs2b : 1 ≤ √2 := by nlinarith only [hsq2, hs2n]
  have hr0 : 0 < r := by linarith
  have hrK : r ≤ 8 * √2 * r := by
    have := mul_le_mul_of_nonneg_right hs2b hr0.le
    linarith
  have hKr : r ≤ K := hrK.trans hK1
  have hM0 : 0 < M0 := by linarith
  have hyM : s ^ 2 / r * M0 ≤ t ^ 2 := (le_div_iff₀ hM0).1 hy
  have hy0 : 0 ≤ s ^ 2 / r := by positivity
  have hyt : s ^ 2 / r ≤ t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hM1 hy0
    linarith
  have hinv : 1 / r ≤ s ^ 2 / r := div_le_div_of_nonneg_right hs1 hr0.le
  have hsqt : t ^ 2 ≤ t := pow_le_of_le_one ht.le ht1 two_ne_zero
  have hinvt : 1 / r ≤ t := by linarith
  have hRD : R / (r * R) = 1 / r := by
    rw [div_eq_div_iff (mul_ne_zero hr0.ne' hR.ne') hr0.ne']
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hRD]
    exact hinvt
  · exact (one_div_le_one_div_of_le hr0 hKr).trans (hinv.trans hyt)
  · have eK : K * R / (r * R) = K / r := by
      rw [div_eq_div_iff (mul_ne_zero hr0.ne' hR.ne') hr0.ne']
      ring
    rw [eK]
    have h1 : K / r ≤ (8 * √2 * r + 1) / r := div_le_div_of_nonneg_right hK2 hr0.le
    have e8 : (8 * √2 * r + 1) / r = 8 * √2 + 1 / r := by
      rw [add_div, mul_div_assoc, div_self hr0.ne', mul_one]
    linarith [hinvt]

/-- The omega bound: `K B² R₀²/(σ̂² D²) ≤ t` from `K ≤ 13 r`, `σ̂ √λ = c_σ` and `13 B²/c_σ² ≤ M₀`. -/
theorem small_omg_part (r R D cσ B K σ s M0 t : ℝ) (hDr : D = r * R) (hR : 0 < R) (hr1 : 1 ≤ r)
    (hcσ : 0 < cσ) (hB : 0 < B) (hs0 : 0 < s) (hσs : σ * s = cσ) (hK2 : K ≤ 8 * √2 * r + 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hM0 : 1 ≤ M0) (hM4 : 13 * B ^ 2 / cσ ^ 2 ≤ M0)
    (hy : s ^ 2 / r ≤ t ^ 2 / M0) :
    1 + K * B ^ 2 * R ^ 2 / (σ ^ 2 * D ^ 2) ≤ 1 + t := by
  subst hDr
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2n : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs2a : √2 ≤ 3 / 2 := by nlinarith only [hsq2, hs2n]
  have hr0 : 0 < r := by linarith
  have hK13 : K ≤ 13 * r := by
    have := mul_le_mul_of_nonneg_right hs2a hr0.le
    linarith
  have hσ0 : σ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hσs
    linarith
  have hM0' : 0 < M0 := by linarith
  have hyM : s ^ 2 / r * M0 ≤ t ^ 2 := (le_div_iff₀ hM0').1 hy
  have hy0 : 0 ≤ s ^ 2 / r := by positivity
  have hsqt : t ^ 2 ≤ t := pow_le_of_le_one ht.le ht1 two_ne_zero
  have eω : K * B ^ 2 * R ^ 2 / (σ ^ 2 * (r * R) ^ 2) = K * B ^ 2 * s ^ 2 / (cσ ^ 2 * r ^ 2) := by
    have hd1 : σ ^ 2 * (r * R) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hσ0) (pow_ne_zero 2 (mul_ne_zero hr0.ne' hR.ne'))
    have hd2 : cσ ^ 2 * r ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hcσ.ne') (pow_ne_zero 2 hr0.ne')
    rw [div_eq_div_iff hd1 hd2, ← hσs]
    ring
  have hω1 : K * B ^ 2 * s ^ 2 / (cσ ^ 2 * r ^ 2) ≤ 13 * B ^ 2 / cσ ^ 2 * (s ^ 2 / r) := by
    calc K * B ^ 2 * s ^ 2 / (cσ ^ 2 * r ^ 2) = K * (B ^ 2 * s ^ 2) / (cσ ^ 2 * r ^ 2) := by ring
      _ ≤ 13 * r * (B ^ 2 * s ^ 2) / (cσ ^ 2 * r ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK13 (by positivity))
            (by positivity)
      _ = 13 * B ^ 2 / cσ ^ 2 * (s ^ 2 / r) := by
          rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
          ring
  have hω2 : 13 * B ^ 2 / cσ ^ 2 * (s ^ 2 / r) ≤ t := by
    have := mul_le_mul_of_nonneg_right hM4 hy0
    linarith
  rw [eω]
  linarith [hω1, hω2]

/-- The vote's range: `ℓ_V √λ_δ ≤ ℓ_lim + t`, from `σ̂ √λ_δ = c_σ`, `K ∈ [8√2 r, 8√2 r + 1]` and `s²/r ≤ t²/M₀`. -/
theorem small_lv_part (r R D cσ B V W K σ s M0 t : ℝ) (hDr : D = r * R) (hR : 0 < R) (hr1 : 1 ≤ r)
    (hcσ : 0 < cσ) (hB : 0 < B) (hV : 0 < V) (hW : 0 ≤ W) (hs0 : 0 < s)
    (hσs : σ * s = cσ) (hK1 : 8 * √2 * r ≤ K) (ht : 0 < t) (hsqt : t ^ 2 ≤ t)
    (hM0 : 0 < M0) (hM2 : 9 * V ^ 2 ≤ M0) (hM3 : 3 * ((W + 1) * B / cσ) ≤ M0)
    (hy : s ^ 2 / r ≤ t ^ 2 / M0) :
    (σ / (16 * √2 * B) + V / √K + W * B / (σ * K) + B * R / (σ * D)) * s ≤ cσ / (16 * √2 * B) + t := by
  subst hDr
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2n : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs2b : 1 ≤ √2 := by nlinarith only [hsq2, hs2n]
  have hr0 : 0 < r := by linarith
  have hrK : r ≤ 8 * √2 * r := by
    have := mul_le_mul_of_nonneg_right hs2b hr0.le
    linarith
  have hKr : r ≤ K := hrK.trans hK1
  have hKpos : 0 < K := by linarith
  have hσ0 : σ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hσs
    linarith
  have hyM : s ^ 2 / r * M0 ≤ t ^ 2 := (le_div_iff₀ hM0).1 hy
  have hy0 : 0 ≤ s ^ 2 / r := by positivity
  have e1 : σ / (16 * √2 * B) * s = cσ / (16 * √2 * B) := by
    rw [div_mul_eq_mul_div, hσs]
  have e2 : W * B / (σ * K) * s = W * B * s ^ 2 / (cσ * K) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hσ0 hKpos.ne') (mul_ne_zero hcσ.ne' hKpos.ne'),
      ← hσs]
    ring
  have e3 : B * R / (σ * (r * R)) * s = B * s ^ 2 / (cσ * r) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hσ0 (mul_ne_zero hr0.ne' hR.ne'))
      (mul_ne_zero hcσ.ne' hr0.ne'), ← hσs]
    ring
  have expand : (σ / (16 * √2 * B) + V / √K + W * B / (σ * K) + B * R / (σ * (r * R))) * s
      = σ / (16 * √2 * B) * s + V * s / √K + W * B / (σ * K) * s + B * R / (σ * (r * R)) * s := by
    ring
  have hu0 : 0 ≤ V * s / √K := by positivity
  have hu2 : (V * s / √K) ^ 2 ≤ V ^ 2 * (s ^ 2 / r) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hKpos.le, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hr0 hKr
  have h9 : 9 * (V * s / √K) ^ 2 ≤ t ^ 2 := by
    have h1 : 9 * (V * s / √K) ^ 2 ≤ 9 * (V ^ 2 * (s ^ 2 / r)) := by linarith [hu2]
    have h2 := mul_le_mul_of_nonneg_right hM2 hy0
    linarith [h1, h2, hyM]
  have hu : V * s / √K ≤ t / 3 := by
    nlinarith only [h9, hu0, ht]
  have hWK : W * B * s ^ 2 / (cσ * K) ≤ W * B * s ^ 2 / (cσ * r) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hKr hcσ.le)
  have hsum : W * B * s ^ 2 / (cσ * r) + B * s ^ 2 / (cσ * r)
      = (W + 1) * B / cσ * (s ^ 2 / r) := by
    field_simp
  have hM3y := mul_le_mul_of_nonneg_right hM3 hy0
  have hv : W * B * s ^ 2 / (cσ * K) + B * s ^ 2 / (cσ * r) ≤ t / 3 := by
    linarith [hWK, hsum, hM3y, hyM, hsqt]
  rw [expand, e1, e2, e3]
  linarith [hu, hv]

/-- `λ_δ/r ≤ 6 A₁ n^ρ ℓ^{a_w+1}/√n`, from `λ_δ ≤ 6ℓ` and the reciprocal of the ratio. -/
theorem small_y_le (P : Point) (hp : P.Pos) (hA0 : 0 ≤ P.A.cR0) (hCw : 0 ≤ P.Cw)
    (hr : P.r = √(P.C0 * P.n) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR))
    (hc : P.cR ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw * P.ell ^ P.aw)) :
    log (128 * (P.n : ℝ)) / P.r ≤
      6 * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / 5 * (P.n : ℝ) ^ (P.E.ρ : ℝ)) * P.ell ^ (P.aw + 1) / √(P.n : ℝ) := by
  have hinv := small_inv_r_le P hp hA0 hCw hr hc
  have hlam := (small_lam_bounds P hp).2
  have hlam1 := (small_lam_bounds P hp).1
  have hℓ : 1 ≤ P.ell := hp.ell_ge
  have hinv0 : 0 ≤ 1 / P.r := one_div_nonneg.2 (by linarith [hp.r_ge])
  calc log (128 * (P.n : ℝ)) / P.r = log (128 * (P.n : ℝ)) * (1 / P.r) := by ring
    _ ≤ (6 * P.ell) * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / 5 * (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.ell ^ P.aw /
          √(P.n : ℝ)) := mul_le_mul hlam hinv hinv0 (by linarith)
    _ = 6 * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / 5 * (P.n : ℝ) ^ (P.E.ρ : ℝ)) * P.ell ^ (P.aw + 1) /
          √(P.n : ℝ) := by ring

/-- The split of the error in norm, `e_N R₀/G = (√5/(2√(M C₀ n)))((π/2)√n + tail) + b_ng R₀/D`. -/
theorem small_eN_split (P : Point) (hp : P.Pos) :
    P.stage.eNorm * P.R0 / P.G = √5 / (2 * √((P.Mb : ℝ) * P.C0 * P.n)) *
      (π / 2 * √(P.n : ℝ) + P.stage.tail) + P.stage.bng * (P.R0 / P.D) := by
  have hG : P.G ≠ 0 := hp.G_pos.ne'
  have hR : 0 < P.R0 := hp.R0_pos
  have hD : 0 < P.D := lt_of_lt_of_le hR hp.R0_le
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hM : (6 : ℝ) ≤ P.Mb := by exact_mod_cast hp.Mb_ge
  have hC0 : (25 : ℝ) ≤ P.C0 := hp.C0_ge
  have hX : 0 < √((P.Mb : ℝ) * P.C0 * P.n) := by
    apply Real.sqrt_pos.2
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  unfold StageParams.eNorm
  show (√5 * P.G / (2 * √((P.Mb : ℝ) * P.C0 * P.n) * P.R0) * (π / 2 * √(P.n : ℝ) + P.stage.tail) +
    P.stage.bng * P.G / P.D) * P.R0 / P.G = _
  field_simp

/-- The first part of the error in norm is at most `t/2` once `ℓ ≥ 1/t²`. -/
theorem small_eN_first (P : Point) (hp : P.Pos) {t : ℝ} (ht : 0 < t) (hl : 1 / t ^ 2 ≤ P.ell) :
    √5 / (2 * √((P.Mb : ℝ) * P.C0 * P.n)) * (π / 2 * √(P.n : ℝ) + P.stage.tail) ≤ t / 2 := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hnpos : (0 : ℝ) < P.n := by linarith
  have hsn : 0 < √(P.n : ℝ) := Real.sqrt_pos.2 hnpos
  have hs2 : √(P.n : ℝ) ^ 2 = P.n := Real.sq_sqrt hnpos.le
  have htail := small_tail_le P hp
  have htail0 : 0 ≤ P.stage.tail := by
    rw [P.shares_tail_eq]
    exact Real.sqrt_nonneg _
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h95 : √5 ≤ 9 / 4 := by nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  have hX0 : 0 ≤ π / 2 * √(P.n : ℝ) + P.stage.tail := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ π / 2) hsn.le
    linarith
  have hB : π / 2 * √(P.n : ℝ) + P.stage.tail ≤ (π / 2 + 1) * √(P.n : ℝ) := by
    linarith
  have hA1 : √5 * (π / 2 * √(P.n : ℝ) + P.stage.tail) ≤ 12 * √(P.n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right h95 hX0
    have h2 := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 9 / 4)
    have h3 := mul_le_mul_of_nonneg_right hpi.le hsn.le
    nlinarith only [h1, h2, h3, hsn]
  -- the root of `M C₀ n` dominates `12 √n/t`
  have hC0e : P.C0 = 25 * P.ell := rfl
  have hM : (6 : ℝ) ≤ P.Mb := by exact_mod_cast hp.Mb_ge
  have hℓ1 : 1 ≤ t ^ 2 * P.ell := by
    rw [div_le_iff₀ (by positivity)] at hl
    linarith
  have hMC : 150 ≤ t ^ 2 * ((P.Mb : ℝ) * P.C0) := by
    have h1 : 6 * P.C0 ≤ (P.Mb : ℝ) * P.C0 := mul_le_mul_of_nonneg_right hM (by linarith [hp.C0_ge])
    have h2 : 150 ≤ t ^ 2 * (6 * P.C0) := by
      rw [hC0e]
      linarith
    have h3 : t ^ 2 * (6 * P.C0) ≤ t ^ 2 * ((P.Mb : ℝ) * P.C0) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hMC0n : 0 ≤ (P.Mb : ℝ) * P.C0 * P.n := by
    have : (0 : ℝ) ≤ P.C0 := by linarith [hp.C0_ge]
    positivity
  have hsq : (12 * √(P.n : ℝ)) ^ 2 ≤ (t * √((P.Mb : ℝ) * P.C0 * P.n)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hMC0n, hs2]
    nlinarith only [hMC, hnpos]
  have hX : 12 * √(P.n : ℝ) ≤ t * √((P.Mb : ℝ) * P.C0 * P.n) := by
    have hpos : 0 ≤ t * √((P.Mb : ℝ) * P.C0 * P.n) := mul_nonneg ht.le (Real.sqrt_nonneg _)
    nlinarith only [hsq, hpos, hsn]
  have hXpos : 0 < √((P.Mb : ℝ) * P.C0 * P.n) := by
    apply Real.sqrt_pos.2
    have : (0 : ℝ) < P.C0 := by linarith [hp.C0_ge]
    have : (0 : ℝ) < P.Mb := by linarith
    positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith only [hA1, hX]

/-- The span's ratio at a point: `(b_F + b_S)²/b_F ≤ 4 C³ n^{-ρ} ℓ^{a_w+5}` from the shares' bounds. -/
theorem small_sp_point (P : Point) (hp : P.Pos) {C : ℝ} (hC : 0 < C)
    (hbF : P.bF ≤ C * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ 2)
    (hbS : P.stage.bS ≤ C * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ 2)
    (hlip : (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) ≤ C * P.ell ^ (P.aw + 1) * P.stage.bLip) :
    (P.bF + P.stage.bS) ^ 2 / P.bF ≤ 4 * C ^ 3 * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * (P.ell ^ (P.aw + 1) * P.ell ^ 4) := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hnpos : (0 : ℝ) < P.n := by linarith
  have hx : 0 < (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) := Real.rpow_pos_of_pos hnpos _
  have hLF : P.stage.bLip ≤ P.bF := by
    have : P.bF = P.stage.bLip + 3 * P.stage.bng := rfl
    linarith [hp.bng_nonneg]
  exact small_sp_alg hx hC (pow_nonneg (by linarith [hp.ell_ge]) _) hp.bLip_pos hbF hbS hp.bS_pos.le hlip hLF

/-- The quantity `cntQ` is nonnegative for valid constants. -/
theorem small_cntQ_nonneg (A : Abs) (hA : A.Valid) : 0 ≤ cntQ A := by
  have hlo : 0 < A.lo := by linarith [hA.lo_ge, hA.one_lt_vTest]
  have hρo : 0 ≤ A.ρo := (div_pos (mul_pos hA.dTest_pos hA.C1_pos) hA.cp_pos).le
  unfold cntQ
  have := hA.C1_pos
  have := hA.win_pos
  have := hA.cW_pos
  have := hA.τDen_pos
  have := hA.CB_pos
  have := hA.cs_pos
  have := hA.cp_pos
  positivity

/-- `Q/(K b_F) ≤ Q (1/k) X Y` from `k r b_Lip ≤ K b_F`, `1/r ≤ X`, `1/b_Lip ≤ Y` and `Q ≥ 0`. -/
theorem small_u_alg {Q K bF bLip r X Y k : ℝ} (hQ : 0 ≤ Q) (hk : 0 < k) (hr : 0 < r) (hb : 0 < bLip)
    (hKb : k * r * bLip ≤ K * bF) (hX : 1 / r ≤ X) (hY : 1 / bLip ≤ Y) (hX0 : 0 ≤ X) :
    Q / (K * bF) ≤ Q * (1 / k) * X * Y := by
  have hpos : 0 < k * r * bLip := by positivity
  have hKbpos : 0 < K * bF := lt_of_lt_of_le hpos hKb
  have h1 : 1 / (K * bF) ≤ 1 / (k * r * bLip) := one_div_le_one_div_of_le hpos hKb
  have h2 : 1 / (k * r * bLip) = (1 / k) * (1 / r) * (1 / bLip) := by ring
  have h3 : (1 / k) * (1 / r) * (1 / bLip) ≤ (1 / k) * X * Y := by
    have hk1 : 0 ≤ 1 / k := one_div_nonneg.2 hk.le
    have hb1 : 0 ≤ 1 / bLip := one_div_nonneg.2 hb.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hX hk1) hY hb1 (mul_nonneg hk1 hX0)
  have h4 : Q / (K * bF) = Q * (1 / (K * bF)) := by ring
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left (h1.trans (h2 ▸ h3)) hQ
  calc Q * (1 / (K * bF)) ≤ Q * ((1 / k) * X * Y) := h5
    _ = Q * (1 / k) * X * Y := by ring

/-- The count's `u` quantity at a point: `cntQ/(K b_F) ≤ cntQ A₁ C/(8√2) · n^{2ρ} ℓ^{2a_w+1}/√n`. -/
theorem small_u_point (P : Point) (hp : P.Pos) (hQ : 0 ≤ cntQ P.A) (hA0 : 0 ≤ P.A.cR0) (hCw : 0 ≤ P.Cw)
    (hr : P.r = √(P.C0 * P.n) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR))
    (hc : P.cR ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw * P.ell ^ P.aw)) {C : ℝ}
    (hlip : (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) ≤ C * P.ell ^ (P.aw + 1) * P.stage.bLip) :
    cntQ P.A / ((P.K : ℝ) * P.bF) ≤
      cntQ P.A * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / 5 * C) / (8 * √2) *
        ((P.n : ℝ) ^ ((P.E.ρ : ℝ) + (P.E.ρ : ℝ)) * P.ell ^ (2 * P.aw + 1)) / √(P.n : ℝ) := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hnpos : (0 : ℝ) < P.n := by linarith
  have hℓ : 1 ≤ P.ell := hp.ell_ge
  have hr1 : 1 ≤ P.r := hp.r_ge
  have hr0 : 0 < P.r := by linarith
  have hbLip : 0 < P.stage.bLip := hp.bLip_pos
  have hLF : P.stage.bLip ≤ P.bF := by
    have : P.bF = P.stage.bLip + 3 * P.stage.bng := rfl
    linarith [hp.bng_nonneg]
  have hK : 8 * √2 * P.r ≤ (P.K : ℝ) := hp.K_ge
  have hKb : 8 * √2 * P.r * P.stage.bLip ≤ (P.K : ℝ) * P.bF :=
    mul_le_mul hK hLF hbLip.le (le_trans (by positivity) hK)
  have hinv_r := small_inv_r_le P hp hA0 hCw hr hc
  have hinv_b : 1 / P.stage.bLip ≤ C * P.ell ^ (P.aw + 1) * (P.n : ℝ) ^ (P.E.ρ : ℝ) := by
    have h := small_inv_of hbLip (Real.rpow_pos_of_pos hnpos (-(P.E.ρ : ℝ))) hlip
    rw [Real.rpow_neg hnpos.le, div_inv_eq_mul] at h
    exact h
  have hℓa0 : 0 ≤ P.ell ^ P.aw := pow_nonneg (by linarith) _
  have hCw1 : 0 ≤ 1 + P.Cw * 2 ^ P.aw := by positivity
  have hX0 : 0 ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / 5 * (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.ell ^ P.aw /
      √(P.n : ℝ) := by
    refine div_nonneg ?_ (Real.sqrt_nonneg _)
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hA0 hCw1) (by norm_num))
      (Real.rpow_nonneg hnpos.le _)) hℓa0
  have hmain := small_u_alg hQ (by positivity : (0 : ℝ) < 8 * √2) hr0 hbLip hKb hinv_r hinv_b hX0
  refine hmain.trans (le_of_eq ?_)
  rw [Real.rpow_add hnpos]
  ring

/-- `D = r R₀` for the ratio `r = D/R₀`. -/
theorem small_D_eq (P : Point) (hR : 0 < P.R0) : P.D = P.r * P.R0 := by
  rw [Point.r, div_mul_cancel₀ _ hR.ne']

/-- A bound `a X/S ≤ t²/M` from `a M X/t² ≤ S`, for `S, M, t > 0`. -/
theorem small_ratio_le {a X S M t : ℝ} (hS : 0 < S) (hM : 0 < M) (ht : 0 < t)
    (h : a * M / t ^ 2 * X ≤ S) : a * X / S ≤ t ^ 2 / M := by
  have ht0 : t ≠ 0 := ht.ne'
  have ht2 : 0 < t ^ 2 := by positivity
  rw [div_le_div_iff₀ hS hM]
  have h' := mul_le_mul_of_nonneg_right h ht2.le
  have e : a * M / t ^ 2 * X * t ^ 2 = a * M * X := by
    field_simp
  nlinarith [h', e]

/-- The vote's `λ_δ/r` at a point: `λ_δ/r ≤ t²/M₀` from the polylogarithmic bound on `n^ρ ℓ^{a_w+1}/√n`. -/
theorem small_y_bound (P : Point) (hp : P.Pos) (hA0 : 0 ≤ P.A.cR0) (hCw : 0 ≤ P.Cw)
    (hr : P.r = √(P.C0 * P.n) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR))
    (hc : P.cR ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw * P.ell ^ P.aw)) {t M0 : ℝ} (ht : 0 < t) (hM0 : 0 < M0)
    (hF1 : 6 * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / 5) * M0 / t ^ 2 * (P.n : ℝ) ^ (P.E.ρ : ℝ) *
      P.ell ^ (P.aw + 1) ≤ (P.n : ℝ) ^ (1 / 2 : ℝ)) :
    log (128 * (P.n : ℝ)) / P.r ≤ t ^ 2 / M0 := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hS : 0 < √(P.n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hF1' : 6 * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / 5) * M0 / t ^ 2 *
      ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.ell ^ (P.aw + 1)) ≤ √(P.n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc _ = 6 * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / 5) * M0 / t ^ 2 *
          (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.ell ^ (P.aw + 1) := by ring
      _ ≤ _ := hF1
  have h1 := small_ratio_le (a := 6 * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / 5))
    (X := (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.ell ^ (P.aw + 1)) hS hM0 ht hF1'
  calc log (128 * (P.n : ℝ)) / P.r
      ≤ 6 * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / 5 * (P.n : ℝ) ^ (P.E.ρ : ℝ)) * P.ell ^ (P.aw + 1) /
          √(P.n : ℝ) := small_y_le P hp hA0 hCw hr hc
    _ = 6 * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / 5) * ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.ell ^ (P.aw + 1)) /
          √(P.n : ℝ) := by ring
    _ ≤ t ^ 2 / M0 := h1

/-- `c X ≤ t` from `(c/t) X ≤ 1`, for `t > 0`. -/
theorem small_scale {c X t : ℝ} (ht : 0 < t) (h : c / t * X ≤ 1) : c * X ≤ t := by
  have ht0 : t ≠ 0 := ht.ne'
  calc c * X = t * (c / t * X) := by field_simp
    _ ≤ t * 1 := mul_le_mul_of_nonneg_left h ht.le
    _ = t := mul_one t

set_option maxHeartbeats 400000 in
/-- The pointwise statement: `CntSmall t` at a point, from the point's facts and the polylogarithmic bounds. -/
theorem small_cnt_point (P : Point) (hp : P.Pos) (hA : P.A.Valid) (hCw : 0 ≤ P.Cw)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {C : ℝ} (hC : 0 < C)
    (hr : P.r = √(P.C0 * P.n) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR))
    (hc : P.cR ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw * P.ell ^ P.aw))
    (hbF : P.bF ≤ C * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ 2)
    (hbS : P.stage.bS ≤ C * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ 2)
    (hbng : P.stage.bng ≤ C * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ 2)
    (hlip : (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) ≤ C * P.ell ^ (P.aw + 1) * P.stage.bLip)
    {M0 : ℝ} (hM1 : 1 ≤ M0) (hM2 : 9 * P.A.voteK ^ 2 ≤ M0)
    (hM3 : 3 * ((P.A.voteB + 1) * P.A.bsv / P.A.cσ) ≤ M0) (hM4 : 13 * P.A.bsv ^ 2 / P.A.cσ ^ 2 ≤ M0)
    (hF1 : 6 * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / 5) * M0 / t ^ 2 * (P.n : ℝ) ^ (P.E.ρ : ℝ) *
      P.ell ^ (P.aw + 1) ≤ (P.n : ℝ) ^ (1 / 2 : ℝ))
    (hF2 : cntQ P.A * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / 5 * C) / (8 * √2) / t ^ 2 *
      (P.n : ℝ) ^ ((P.E.ρ : ℝ) + (P.E.ρ : ℝ)) * P.ell ^ (2 * P.aw + 1) ≤ (P.n : ℝ) ^ (1 / 2 : ℝ))
    (hF3 : 4 * C ^ 3 / t * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ (P.aw + 5) ≤ 1)
    (hF4 : 2 * C / t * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ 2 ≤ 1)
    (hF5 : (P.n : ℝ) ^ (-(P.E.k : ℝ)) ≤ t)
    (hL1 : 1 / t ^ 2 ≤ log (P.n : ℝ)) (hL2 : P.A.cσ ^ 2 / t ^ 2 ≤ log (P.n : ℝ))
    (hn : 1 / t ≤ (P.n : ℝ)) : P.CntSmall t := by
  have hn1000 : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hnpos : (0 : ℝ) < P.n := by linarith
  have hℓ : 1 ≤ P.ell := hp.ell_ge
  have hr1 : 1 ≤ P.r := hp.r_ge
  have hr0 : 0 < P.r := by linarith
  have hR0 : 0 < P.R0 := hp.R0_pos
  have hDpos : 0 < P.D := lt_of_lt_of_le hR0 hp.R0_le
  have hDr : P.D = P.r * P.R0 := small_D_eq P hR0
  have hKge : 8 * √2 * P.r ≤ (P.K : ℝ) := hp.K_ge
  have hKle : (P.K : ℝ) ≤ 8 * √2 * P.r + 1 := hp.K_le
  have hKpos : (0 : ℝ) < P.K := lt_of_lt_of_le (by positivity) hKge
  have hcσ : 0 < P.A.cσ := hA.cσ_pos
  have hB : 0 < P.A.bsv := hA.bsv_pos
  have hV : 0 < P.A.voteK := hA.voteK_pos
  have hW : 0 ≤ P.A.voteB := hA.voteB_pos.le
  have hA0 : 0 ≤ P.A.cR0 := hA.cR0_pos.le
  have hLm : log (2 / P.δc) = log (128 * (P.n : ℝ)) := small_lam_eq P
  have hlam1 : 1 ≤ log (2 / P.δc) := by
    rw [hLm]
    exact (small_lam_bounds P hp).1
  have hlogn_le : log (P.n : ℝ) ≤ log (2 / P.δc) := by
    rw [hLm]
    exact Real.log_le_log hnpos (by linarith)
  have hlogℓ : log (P.n : ℝ) ≤ P.ell := P.shares_log_le hp
  have hLmpos : 0 < log (2 / P.δc) := by linarith
  have hs0 : 0 < √(log (2 / P.δc)) := Real.sqrt_pos.2 hLmpos
  have hsq : √(log (2 / P.δc)) ^ 2 = log (2 / P.δc) := Real.sq_sqrt hLmpos.le
  have hσs : P.σh * √(log (2 / P.δc)) = P.A.cσ := by
    show P.A.cσ / √(log (2 / P.δc)) * √(log (2 / P.δc)) = P.A.cσ
    exact div_mul_cancel₀ _ hs0.ne'
  have hM0p : 0 < M0 := by linarith
  have hsqt : t ^ 2 ≤ t := pow_le_of_le_one ht.le ht1 two_ne_zero
  have hy : √(log (2 / P.δc)) ^ 2 / P.r ≤ t ^ 2 / M0 := by
    rw [hsq, hLm]
    exact small_y_bound P hp hA0 hCw hr hc ht hM0p hF1
  have hs1 : 1 ≤ √(log (2 / P.δc)) ^ 2 := by
    rw [hsq]
    exact hlam1
  have base := small_base_part P.r P.R0 P.D (P.K : ℝ) (√(log (2 / P.δc))) M0 t hDr hR0 hr1 hs1
    hKge hKle ht ht1 hM1 hy
  have lv := small_lv_part P.r P.R0 P.D P.A.cσ P.A.bsv P.A.voteK P.A.voteB (P.K : ℝ) P.σh
    (√(log (2 / P.δc))) M0 t hDr hR0 hr1 hcσ hB hV hW hs0 hσs hKge ht hsqt hM0p hM2 hM3 hy
  have omg := small_omg_part P.r P.R0 P.D P.A.cσ P.A.bsv (P.K : ℝ) P.σh (√(log (2 / P.δc))) M0 t hDr
    hR0 hr1 hcσ hB hs0 hσs hKle ht ht1 hM1 hM4 hy
  have hCX : C * ((P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ 2) ≤ t / 2 := by
    have h := small_scale (c := 2 * C) (X := (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ 2) ht
      (by rw [← mul_assoc]; exact hF4)
    linarith
  have hbF_t : P.bF ≤ t := by linarith
  have hbS_t : P.stage.bS ≤ t := by linarith
  have hbng_t : P.stage.bng ≤ t / 2 := by linarith
  have hsp_t : (P.bF + P.stage.bS) ^ 2 / P.bF ≤ t := by
    have hsp := small_sp_point P hp hC hbF hbS hlip
    have hc3 := small_scale (c := 4 * C ^ 3) (X := (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ (P.aw + 5)) ht
      (by rw [← mul_assoc]; exact hF3)
    calc (P.bF + P.stage.bS) ^ 2 / P.bF
        ≤ 4 * C ^ 3 * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * (P.ell ^ (P.aw + 1) * P.ell ^ 4) := hsp
      _ = 4 * C ^ 3 * ((P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ (P.aw + 5)) := by ring
      _ ≤ t := hc3
  have hu_t : cntQ P.A / ((P.K : ℝ) * P.bF) ≤ t ^ 2 := by
    have hu := small_u_point P hp (small_cntQ_nonneg P.A hA) hA0 hCw hr hc hlip
    have hS : 0 < √(P.n : ℝ) := Real.sqrt_pos.2 hnpos
    have hF2' : cntQ P.A * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / 5 * C) / (8 * √2) *
        ((P.n : ℝ) ^ ((P.E.ρ : ℝ) + (P.E.ρ : ℝ)) * P.ell ^ (2 * P.aw + 1)) / √(P.n : ℝ) ≤ t ^ 2 / 1 := by
      apply small_ratio_le hS one_pos ht
      rw [Real.sqrt_eq_rpow (P.n : ℝ)]
      calc _ = cntQ P.A * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / 5 * C) / (8 * √2) / t ^ 2 *
            (P.n : ℝ) ^ ((P.E.ρ : ℝ) + (P.E.ρ : ℝ)) * P.ell ^ (2 * P.aw + 1) := by ring
        _ ≤ _ := hF2
    rw [div_one] at hF2'
    exact hu.trans hF2'
  have heN_t : P.stage.eNorm * P.R0 / P.G ≤ t := by
    rw [small_eN_split P hp]
    have h1 := small_eN_first P hp ht (hL1.trans hlogℓ)
    have hratio : P.R0 / P.D ≤ 1 := (div_le_one hDpos).2 hp.R0_le
    have h2 := mul_le_of_le_one_right hp.bng_nonneg hratio
    linarith
  have hσ_t : P.σh ≤ t := by
    have hcσ2 : P.A.cσ ^ 2 ≤ log (2 / P.δc) * t ^ 2 :=
      (div_le_iff₀ (pow_pos ht 2)).1 (hL2.trans hlogn_le)
    have hprod : (t * √(log (2 / P.δc))) ^ 2 = t ^ 2 * log (2 / P.δc) := by
      rw [mul_pow, hsq]
    have hX0 : 0 ≤ t * √(log (2 / P.δc)) := mul_nonneg ht.le (Real.sqrt_nonneg _)
    have hcσt : P.A.cσ ≤ t * √(log (2 / P.δc)) := by
      nlinarith only [hprod, hcσ2, hX0]
    show P.A.cσ / √(log (2 / P.δc)) ≤ t
    rw [div_le_iff₀ hs0]
    linarith
  have hpv_t : (P.K : ℝ) * P.count.pv ≤ t := by
    show (P.K : ℝ) * (((P.n : ℝ) ^ 5)⁻¹ / P.K) ≤ t
    have e : (P.K : ℝ) * (((P.n : ℝ) ^ 5)⁻¹ / P.K) = 1 / (P.n : ℝ) ^ 5 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have hn5 : (P.n : ℝ) ≤ (P.n : ℝ) ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have h1t : 1 ≤ (P.n : ℝ) ^ 5 * t := (div_le_iff₀ ht).1 (hn.trans hn5)
    linarith
  have hκ_t : 1 / P.κ ≤ t := by
    show 1 / (P.n : ℝ) ^ (P.E.k : ℝ) ≤ t
    rw [one_div, ← Real.rpow_neg hnpos.le]
    exact hF5
  exact ⟨ht, ht1, base.1, base.2.1, hbF_t, hbS_t, hsp_t, hu_t, heN_t, hσ_t, lv, omg, hpv_t, hκ_t,
    base.2.2⟩

set_option maxHeartbeats 400000 in
/-- `CntSmall t` holds at every large `n`, uniformly in `G` in the range, for every valid input and every
`t ∈ (0, 1]` (`eventually_cntSmall`). -/
theorem eventually_cntSmall (hP : PosSpec) (hS : SharesSpec) {I : Inputs} (hI : I.Valid) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) : I.Eventually fun P => P.CntSmall t := by
  have hH0 : HorizonSpec := Orders.horizonSpec Orders.levelSpec Orders.anchorLogSpec
  have hD0 : DepthSpec := Orders.depthSpec Orders.anchorLogSpec hH0
  have hR0 : RadiusConstSpec := Orders.radiusConstSpec Orders.anchorLogSpec
  have hr0 : RatioSpec := Orders.ratioSpec Orders.anchorLogSpec hR0 hD0
  obtain ⟨C, hC, hsh⟩ := hS I hI
  have hk : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
  have hc1 := hI.c1_pos
  have hρ := hI.ρ_pos
  have hρl := hI.ρ_lt
  have hsl := hI.shares
  have hkpos := hI.k_pos
  obtain ⟨M0, hM1, hM2, hM3, hM4⟩ : ∃ M0 : ℝ, 1 ≤ M0 ∧ 9 * I.A.voteK ^ 2 ≤ M0 ∧
      3 * ((I.A.voteB + 1) * I.A.bsv / I.A.cσ) ≤ M0 ∧ 13 * I.A.bsv ^ 2 / I.A.cσ ^ 2 ≤ M0 := by
    have h1 : 0 ≤ (I.A.voteB + 1) * I.A.bsv / I.A.cσ :=
      div_nonneg (mul_nonneg (by linarith [hI.abs.voteB_pos]) hI.abs.bsv_pos.le) hI.abs.cσ_pos.le
    have h2 : 0 ≤ 13 * I.A.bsv ^ 2 / I.A.cσ ^ 2 := by positivity
    have h3 : 0 ≤ 9 * I.A.voteK ^ 2 := by positivity
    refine ⟨1 + 9 * I.A.voteK ^ 2 + 3 * ((I.A.voteB + 1) * I.A.bsv / I.A.cσ) + 13 * I.A.bsv ^ 2 / I.A.cσ ^ 2,
      ?_, ?_, ?_, ?_⟩ <;> linarith
  have hlt1 : (I.E.ρ : ℝ) + ((I.aw + 1 : ℕ) : ℝ) * I.c1 < 1 / 2 := by
    push_cast
    nlinarith [mul_nonneg hk hc1.le]
  have hlt2 : ((I.E.ρ : ℝ) + (I.E.ρ : ℝ)) + ((2 * I.aw + 1 : ℕ) : ℝ) * I.c1 < 1 / 2 := by
    push_cast
    nlinarith [mul_nonneg hk hc1.le]
  have hlt3 : -(I.E.ρ : ℝ) + ((I.aw + 5 : ℕ) : ℝ) * I.c1 < 0 := by
    push_cast
    nlinarith [mul_nonneg hk hc1.le]
  have hlt4 : -(I.E.ρ : ℝ) + ((2 : ℕ) : ℝ) * I.c1 < 0 := by
    push_cast
    nlinarith [mul_nonneg hk hc1.le]
  have hlt5 : -(I.E.k : ℝ) + ((0 : ℕ) : ℝ) * I.c1 < 0 := by
    push_cast
    linarith
  have F1 := Inputs.eventually_polylog_le (I := I) hI.c1_pos hI.g_pos.le
    (6 * (I.A.cR0 * (1 + I.Cw * 2 ^ I.aw) / 5) * M0 / t ^ 2) (I.E.ρ : ℝ) (1 / 2) (I.aw + 1) hlt1
  have F2 := Inputs.eventually_polylog_le (I := I) hI.c1_pos hI.g_pos.le
    (cntQ I.A * (I.A.cR0 * (1 + I.Cw * 2 ^ I.aw) / 5 * C) / (8 * √2) / t ^ 2)
    ((I.E.ρ : ℝ) + (I.E.ρ : ℝ)) (1 / 2) (2 * I.aw + 1) hlt2
  have F3 := Inputs.eventually_polylog_le (I := I) hI.c1_pos hI.g_pos.le (4 * C ^ 3 / t)
    (-(I.E.ρ : ℝ)) 0 (I.aw + 5) hlt3
  have F4 := Inputs.eventually_polylog_le (I := I) hI.c1_pos hI.g_pos.le (2 * C / t)
    (-(I.E.ρ : ℝ)) 0 2 hlt4
  have F5 := Inputs.eventually_polylog_le (I := I) hI.c1_pos hI.g_pos.le (1 / t)
    (-(I.E.k : ℝ)) 0 0 hlt5
  have Flog := Inputs.eventually_log_ge (I := I) (1 / t ^ 2 + I.A.cσ ^ 2 / t ^ 2)
  have Fn := Inputs.eventually_n_ge (I := I) ⌈1 / t⌉₊
  have G1 := ((hP I hI).and (hr0 I hI)).and (hR0 I hI)
  have G2 := ((((G1.and hsh).and F1).and F2).and F3).and F4
  have G3 := (G2.and F5).and Flog
  obtain ⟨N, hN⟩ := G3.and Fn
  refine ⟨N, fun n hn G hG => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hrr⟩, hRad⟩, ⟨hbF, hbS, hbng, -, hlip⟩⟩, f1⟩, f2⟩, f3⟩, f4⟩, f5⟩, hlog⟩, hnn⟩ :=
    hN n hn G hG
  rw [Real.rpow_zero] at f3 f4
  rw [pow_zero, mul_one, Real.rpow_zero] at f5
  have hF5 : (n : ℝ) ^ (-(I.E.k : ℝ)) ≤ t := by
    have h := small_scale (c := 1) (X := (n : ℝ) ^ (-(I.E.k : ℝ))) ht f5
    linarith
  have hnr : 1 / t ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnn)
  have hL1 : 1 / t ^ 2 ≤ log (n : ℝ) := by
    have : 0 ≤ I.A.cσ ^ 2 / t ^ 2 := by positivity
    linarith
  have hL2 : I.A.cσ ^ 2 / t ^ 2 ≤ log (n : ℝ) := by
    have : 0 ≤ 1 / t ^ 2 := by positivity
    linarith
  exact small_cnt_point ⟨I, n, G⟩ hp hI.abs hI.Cw_nonneg ht ht1 hC hrr.1 hRad.2 hbF hbS hbng hlip
    hM1 hM2 hM3 hM4 f1 f2 f3 f4 hF5 hL1 hL2 hnr

end BcoDim.Main
