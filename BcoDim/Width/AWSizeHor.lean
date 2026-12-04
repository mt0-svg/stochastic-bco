/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.CSPath
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# The sizes at the anchor's horizon

At the explicit horizon `n₁ = anchorHorizon k d h = ⌈C_hor d³ log⁸(2d/h)/h²⌉`, `d ≥ 1`, `0 < h ≤ 1`, with
`ℓ = log(2d/h) ≥ log 2`:
* `horizon_le_real`: `n₁ ≤ 2 C_hor d³ ℓ⁸/h²` (the ceiling of a number above `1`);
* `LP_horizon_le`: `L_P ≤ K_L ℓ`, `K_L = m (2 log max(1, 2 C_hor) + 13)` (`awKL`), since
  `max(2, n₁, d, d^{1/2}) ≤ max(1, 2 C_hor) (2d/h)^{13}`;
* `wRead_mul_horizon_le`: `W n₁ ≤ (c_η c_λ (2 C_hor)^{1/2}/8) d ℓ⁴/h`;
* `Blk.logSig_le`: `0 ≤ log((1 + ε_S) Σ_max⁻¹/d²) ≤ L_P` at every `n`;
* `exists_cutoff`: a cut-off `N ≤ K_N ℓ` of Lemma C.7 of the paper with `W n₁ 2^{-N} (2ϱ + D₁²)/2 ≤ d`.
-/

open Real
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

/-- `K_L = m (2 log max(1, 2 C_hor) + 13)`. -/
noncomputable def awKL (k : LGConst) : ℝ := k.m * (2 * log (max 1 (2 * k.Chor)) + 13)

variable {k : LGConst}

/-- `2 ≤ ⌈Y⌉₊` forces `1 < Y`. -/
theorem ahor_one_lt_of_two_le_ceil {Y : ℝ} (h : 2 ≤ ⌈Y⌉₊) : 1 < Y := by
  have h' : 1 < ⌈Y⌉₊ := by omega
  have := Nat.lt_ceil.1 h'
  simpa using this

/-- The three points `2 ≤ x`, `d ≤ x`, `1/h ≤ x` at `x = 2d/h`. -/
theorem ahor_facts {d h : ℝ} (hd : 1 ≤ d) (hh0 : 0 < h) (hh1 : h ≤ 1) :
    2 ≤ 2 * d / h ∧ d ≤ 2 * d / h ∧ 1 / h ≤ 2 * d / h := by
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hh0]; linarith
  · rw [le_div_iff₀ hh0]
    have := mul_le_mul_of_nonneg_left hh1 (by linarith : (0 : ℝ) ≤ d)
    linarith
  · exact div_le_div_of_nonneg_right (by linarith) hh0.le

/-- `1/2 ≤ log x ≤ x` at `2 ≤ x`. -/
theorem ahor_log_facts {x : ℝ} (hx2 : 2 ≤ x) : 1 / 2 ≤ Real.log x ∧ Real.log x ≤ x := by
  have h2 := Real.log_two_gt_d9
  have hl : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  refine ⟨by linarith, ?_⟩
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < x by linarith)]

/-- `C d³ ℓ⁸ / h² ≤ C x^13` in the variables `x = 2d/h`, `ℓ = log x`. -/
theorem ahor_poly_le {C d h ℓ x : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (hdx : d ≤ x) (hℓ0 : 0 ≤ ℓ)
    (hℓx : ℓ ≤ x) (hh0 : 0 < h) (hhx : 1 / h ≤ x) :
    2 * C * d ^ 3 * ℓ ^ 8 / h ^ 2 ≤ 2 * C * x ^ 13 := by
  have hx0 : 0 ≤ x := le_trans hd hdx
  have e : 2 * C * d ^ 3 * ℓ ^ 8 / h ^ 2 = 2 * C * d ^ 3 * ℓ ^ 8 * (1 / h) ^ 2 := by ring
  have h3 : d ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hd hdx 3
  have h8 : ℓ ^ 8 ≤ x ^ 8 := pow_le_pow_left₀ hℓ0 hℓx 8
  have h2 : (1 / h) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hhx 2
  have hA : 2 * C * d ^ 3 ≤ 2 * C * x ^ 3 := mul_le_mul_of_nonneg_left h3 (by linarith)
  have hB : 2 * C * d ^ 3 * ℓ ^ 8 ≤ 2 * C * x ^ 3 * x ^ 8 :=
    mul_le_mul hA h8 (pow_nonneg hℓ0 8) (mul_nonneg (by linarith) (pow_nonneg hx0 3))
  have hC' : 2 * C * d ^ 3 * ℓ ^ 8 * (1 / h) ^ 2 ≤ 2 * C * x ^ 3 * x ^ 8 * x ^ 2 :=
    mul_le_mul hB h2 (by positivity) (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hx0 3))
      (pow_nonneg hx0 8))
  rw [e]
  calc 2 * C * d ^ 3 * ℓ ^ 8 * (1 / h) ^ 2 ≤ 2 * C * x ^ 3 * x ^ 8 * x ^ 2 := hC'
    _ = 2 * C * x ^ 13 := by ring

/-- `√d ≤ d` for `d ≥ 1`. -/
theorem ahor_sqrt_le_self {d : ℝ} (hd : 1 ≤ d) : √d ≤ d := by
  have hs1 : 1 ≤ √d := by
    have := Real.sqrt_le_sqrt hd
    rwa [Real.sqrt_one] at this
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ d by linarith), Real.sqrt_nonneg d]

/-- The base of `c_P` at the anchor's parameters: `L_P = m log max(2, n, d, √d)`. -/
theorem ahor_LP_eq (k : LGConst) (d n : ℕ) :
    (anchorPar k d n).LP = (k.m : ℝ) * Real.log (max (max 2 (n : ℝ)) (max (d : ℝ) √(d : ℝ))) := by
  simp only [LGPar.LP, LGPar.cP, anchorPar_k, anchorPar_n, anchorPar_diam]
  rw [Real.log_pow]

/-- `max(2, n, d, √d) ≤ K x^13` on the variables. -/
theorem ahor_M_le {K x n d : ℝ} (hK : 1 ≤ K) (hx2 : 2 ≤ x) (hdx : d ≤ x) (hd1 : 1 ≤ d)
    (hn : n ≤ K * x ^ 13) : max (max 2 n) (max d √d) ≤ K * x ^ 13 := by
  have hx1 : 1 ≤ x := by linarith
  have hxx : x ≤ x ^ 13 := le_self_pow₀ hx1 (by norm_num)
  have hKx : x ^ 13 ≤ K * x ^ 13 := le_mul_of_one_le_left (pow_nonneg (by linarith) 13) hK
  have hsd := ahor_sqrt_le_self hd1
  exact max_le (max_le (by linarith) hn) (max_le (by linarith) (by linarith))

/-- `log max(2, n, d, √d) ≤ (2 log K + 13) log x` times `m ≥ 0`, with `log K ≥ 0` and `log x ≥ 1/2`. -/
theorem ahor_logM_le {K x n d m : ℝ} (hK : 1 ≤ K) (hx2 : 2 ≤ x) (hdx : d ≤ x) (hd1 : 1 ≤ d)
    (hn : n ≤ K * x ^ 13) (hm : 0 ≤ m) :
    m * Real.log (max (max 2 n) (max d √d)) ≤ m * (2 * Real.log K + 13) * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hM := ahor_M_le hK hx2 hdx hd1 hn
  have hMpos : 0 < max (max 2 n) (max d √d) :=
    lt_of_lt_of_le two_pos (le_trans (le_max_left (2 : ℝ) n) (le_max_left _ _))
  have hlog : Real.log (max (max 2 n) (max d √d)) ≤ Real.log K + 13 * Real.log x := by
    have h1 := Real.log_le_log hMpos hM
    rw [Real.log_mul (show (0 : ℝ) < K by linarith).ne' (pow_pos hx0 13).ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have hc : 0 ≤ Real.log K := Real.log_nonneg hK
  have hℓ := (ahor_log_facts hx2).1
  have hL : Real.log (max (max 2 n) (max d √d)) ≤ (2 * Real.log K + 13) * Real.log x := by
    nlinarith [mul_nonneg hc (show (0 : ℝ) ≤ Real.log x - 1 / 2 by linarith)]
  calc m * Real.log (max (max 2 n) (max d √d)) ≤ m * ((2 * Real.log K + 13) * Real.log x) :=
        mul_le_mul_of_nonneg_left hL hm
    _ = m * (2 * Real.log K + 13) * Real.log x := by ring

/-- `C_hor > 0` under the horizon condition (at `d = 1`, `h = 1`, `n₁ = ⌈C_hor log⁸ 2⌉ ≥ 2`). -/
theorem Chor_pos (hH : k.HorizonOK) : 0 < k.Chor := by
  have h1 := ahor_one_lt_of_two_le_ceil (hH 1 le_rfl 1 one_pos le_rfl).1
  have hl : 0 ≤ Real.log 2 ^ 8 := by positivity
  have e : k.Chor * ((1 : ℕ) : ℝ) ^ 3 * Real.log (2 * ((1 : ℕ) : ℝ) / 1) ^ 8 / 1 ^ 2 =
      k.Chor * Real.log 2 ^ 8 := by norm_num
  have h1' : 1 < k.Chor * Real.log 2 ^ 8 := h1.trans_eq e
  nlinarith

/-- `n₁ ≤ 2 C_hor d³ log⁸(2d/h)/h²`: `n₁ ≥ 2` forces the number under the ceiling above `1`. -/
theorem horizon_le_real (hH : k.HorizonOK) {d : ℕ} (hd : 1 ≤ d) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    (anchorHorizon k d h : ℝ) ≤ 2 * k.Chor * (d : ℝ) ^ 3 * log (2 * d / h) ^ 8 / h ^ 2 := by
  have h2 := (hH d hd h hh0 hh1).1
  have hY1 := ahor_one_lt_of_two_le_ceil h2
  have hY0 : 0 ≤ k.Chor * (d : ℝ) ^ 3 * log (2 * d / h) ^ 8 / h ^ 2 := by linarith
  have hc : (anchorHorizon k d h : ℝ) < k.Chor * (d : ℝ) ^ 3 * log (2 * d / h) ^ 8 / h ^ 2 + 1 :=
    Nat.ceil_lt_add_one hY0
  have e : 2 * k.Chor * (d : ℝ) ^ 3 * log (2 * d / h) ^ 8 / h ^ 2 =
      2 * (k.Chor * (d : ℝ) ^ 3 * log (2 * d / h) ^ 8 / h ^ 2) := by ring
  rw [e]
  linarith

/-- `a² ≤ R²` with `R ≥ 0` gives `a ≤ R` for `a ≥ 0`. -/
theorem ahor_le_of_sq {a R : ℝ} (hR : 0 ≤ R) (h : a ^ 2 ≤ R ^ 2) : a ≤ R := by
  nlinarith

/-- `L_P ≤ K_L log(2d/h)` at the horizon. -/
theorem LP_horizon_le (hH : k.HorizonOK) {d : ℕ} (hd : 1 ≤ d) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h ≤ 1) :
    (anchorPar k d (anchorHorizon k d h)).LP ≤ awKL k * log (2 * d / h) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hC := Chor_pos hH
  obtain ⟨hx2, hdx, hhx⟩ := ahor_facts hdR hh0 hh1
  obtain ⟨hℓ, hℓx⟩ := ahor_log_facts hx2
  have hn := horizon_le_real hH hd hh0 hh1
  have hpoly := ahor_poly_le hC.le hd0 hdx (by linarith) hℓx hh0 hhx
  have hK1 : (1 : ℝ) ≤ max 1 (2 * k.Chor) := le_max_left _ _
  have hK2 : 2 * k.Chor ≤ max 1 (2 * k.Chor) := le_max_right _ _
  have hx0 : (0 : ℝ) ≤ 2 * d / h := by linarith
  have hN : (anchorHorizon k d h : ℝ) ≤ max 1 (2 * k.Chor) * (2 * d / h) ^ 13 := by
    have := mul_le_mul_of_nonneg_right hK2 (pow_nonneg hx0 13)
    linarith
  rw [ahor_LP_eq]
  unfold awKL
  exact ahor_logM_le hK1 hx2 hdx hdR hN (Nat.cast_nonneg _)

/-- `λ d ≤ c_λ`: `√(F_max L_P) = √C_F d L_P² ≥ d`. -/
theorem ahor_lam_mul_le {d n : ℕ} (hb : Blk k d n) : (anchorPar k d n).lam * d ≤ k.clam := by
  have hFL : (d : ℝ) ^ 2 ≤ (anchorPar k d n).Fmax * (anchorPar k d n).LP := by
    have hF : (anchorPar k d n).Fmax * (anchorPar k d n).LP =
        (d : ℝ) ^ 2 * (k.CF * (anchorPar k d n).LP ^ 4) := by
      simp only [LGPar.Fmax, anchorPar_k]
      ring
    rw [hF]
    have h1 : 1 ≤ k.CF * (anchorPar k d n).LP ^ 4 :=
      one_le_mul_of_one_le_of_one_le hb.valid.pos.2.2 (one_le_pow₀ hb.one_le_LP)
    exact le_mul_of_one_le_right (sq_nonneg _) h1
  have hs : (d : ℝ) ≤ √((anchorPar k d n).Fmax * (anchorPar k d n).LP) := by
    have := Real.sqrt_le_sqrt hFL
    rwa [Real.sqrt_sq hb.d_pos.le] at this
  have hs0 : 0 < √((anchorPar k d n).Fmax * (anchorPar k d n).LP) := lt_of_lt_of_le hb.d_pos hs
  unfold LGPar.lam
  rw [div_mul_eq_mul_div, div_le_iff₀ hs0]
  exact mul_le_mul_of_nonneg_left hs hb.clam_pos.le

/-- The real core of `W n₁ ≤ (c_η c_λ (2 C)^{1/2}/8) d ℓ⁴/h`: `η ≤ c_η q` with `q² t = d`, `λ d ≤ c_λ`, and
`t ≤ 2 C d³ ℓ⁸/h²` give `(η/8) λ t ≤ c_η c_λ (2C)^{1/2} d ℓ⁴ /(8h)`. -/
theorem ahor_W_aux {η lam t d ce cl q C ℓ h : ℝ} (hlam0 : 0 ≤ lam) (ht0 : 0 ≤ t)
    (hd : 0 < d) (hce : 0 ≤ ce) (hcl : 0 ≤ cl) (hq0 : 0 ≤ q) (hC : 0 ≤ C) (hh0 : 0 < h)
    (hη : η ≤ ce * q) (hlamd : lam * d ≤ cl) (hq2 : q ^ 2 * t = d)
    (ht : t ≤ 2 * C * d ^ 3 * ℓ ^ 8 / h ^ 2) :
    η / 8 * lam * t ≤ ce * cl * √(2 * C) / 8 * d * ℓ ^ 4 / h := by
  have hs2 : √(2 * C) ^ 2 = 2 * C := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ √(2 * C) := Real.sqrt_nonneg _
  have hℓ4 : 0 ≤ ℓ ^ 4 := by positivity
  have hR0 : 0 ≤ √(2 * C) * d ^ 2 * ℓ ^ 4 / h :=
    div_nonneg (mul_nonneg (mul_nonneg hs0 (sq_nonneg d)) hℓ4) hh0.le
  have hqt0 : 0 ≤ q * t := mul_nonneg hq0 ht0
  have hsq : (q * t) ^ 2 ≤ (√(2 * C) * d ^ 2 * ℓ ^ 4 / h) ^ 2 := by
    have e1 : (q * t) ^ 2 = d * t := by rw [← hq2]; ring
    have e2 : (√(2 * C) * d ^ 2 * ℓ ^ 4 / h) ^ 2 = 2 * C * d ^ 4 * ℓ ^ 8 / h ^ 2 := by
      calc (√(2 * C) * d ^ 2 * ℓ ^ 4 / h) ^ 2 = (√(2 * C)) ^ 2 * d ^ 4 * ℓ ^ 8 / h ^ 2 := by ring
        _ = 2 * C * d ^ 4 * ℓ ^ 8 / h ^ 2 := by rw [hs2]
    rw [e1, e2]
    calc d * t ≤ d * (2 * C * d ^ 3 * ℓ ^ 8 / h ^ 2) := mul_le_mul_of_nonneg_left ht hd.le
      _ = 2 * C * d ^ 4 * ℓ ^ 8 / h ^ 2 := by ring
  have hqtR : q * t ≤ √(2 * C) * d ^ 2 * ℓ ^ 4 / h := ahor_le_of_sq hR0 hsq
  have A1 : η * (lam * d) ≤ ce * q * cl :=
    mul_le_mul hη hlamd (mul_nonneg hlam0 hd.le) (mul_nonneg hce hq0)
  have A2 : η * (lam * d) * t ≤ ce * q * cl * t := mul_le_mul_of_nonneg_right A1 ht0
  have A4 : ce * cl * (q * t) ≤ ce * cl * (√(2 * C) * d ^ 2 * ℓ ^ 4 / h) :=
    mul_le_mul_of_nonneg_left hqtR (mul_nonneg hce hcl)
  have A3 : d * (η * lam * t) ≤ d * (ce * cl * √(2 * C) * d * ℓ ^ 4 / h) := by
    have e : d * (η * lam * t) = η * (lam * d) * t := by ring
    have e' : d * (ce * cl * √(2 * C) * d * ℓ ^ 4 / h) = ce * cl * (√(2 * C) * d ^ 2 * ℓ ^ 4 / h) := by
      ring
    rw [e, e']
    calc η * (lam * d) * t ≤ ce * q * cl * t := A2
      _ = ce * cl * (q * t) := by ring
      _ ≤ ce * cl * (√(2 * C) * d ^ 2 * ℓ ^ 4 / h) := A4
  have A6 : η * lam * t ≤ ce * cl * √(2 * C) * d * ℓ ^ 4 / h := le_of_mul_le_mul_left A3 hd
  calc η / 8 * lam * t = (η * lam * t) / 8 := by ring
    _ ≤ (ce * cl * √(2 * C) * d * ℓ ^ 4 / h) / 8 := by linarith
    _ = ce * cl * √(2 * C) / 8 * d * ℓ ^ 4 / h := by ring

/-- `W n₁ ≤ (c_η c_λ (2 C_hor)^{1/2}/8) d log⁴(2d/h)/h`: `W = ηλ/8`, `η ≤ c_η (d/n₁)^{1/2}` (`D_max ≥ 1`),
`λ d ≤ c_λ`. -/
theorem wRead_mul_horizon_le (hH : k.HorizonOK) {d : ℕ} {h : ℝ} (hb : Blk k d (anchorHorizon k d h))
    (hh0 : 0 < h) (hh1 : h ≤ 1) :
    (anchorPar k d (anchorHorizon k d h)).wRead * (anchorHorizon k d h) ≤
      k.ceta * k.clam * √(2 * k.Chor) / 8 * d * log (2 * d / h) ^ 4 / h := by
  have hdR : (1 : ℝ) ≤ d := hb.one_le_d_real
  have hdpos : (0 : ℝ) < d := hb.d_pos
  have hnR : (2 : ℝ) ≤ (anchorHorizon k d h : ℝ) := hb.two_le_n_real
  have hnpos : (0 : ℝ) < (anchorHorizon k d h : ℝ) := by linarith
  have hn := horizon_le_real hH hb.one_le_d hh0 hh1
  have hw : (anchorPar k d (anchorHorizon k d h)).wRead =
      (anchorPar k d (anchorHorizon k d h)).eta / 8 * (anchorPar k d (anchorHorizon k d h)).lam := by
    unfold LGPar.wRead
    rw [anchorPar_theta0]
    ring
  have hEta : (anchorPar k d (anchorHorizon k d h)).eta ≤
      k.ceta * √((d : ℝ) / (anchorHorizon k d h : ℝ)) := by
    have h1 : (anchorPar k d (anchorHorizon k d h)).eta ≤
        (anchorPar k d (anchorHorizon k d h)).eta * (anchorPar k d (anchorHorizon k d h)).Dmax :=
      le_mul_of_one_le_right hb.eta_pos.le hb.one_le_Dmax
    have h2 := hb.eta_mul_Dmax_le
    linarith
  have hq2 : √((d : ℝ) / (anchorHorizon k d h : ℝ)) ^ 2 * (anchorHorizon k d h : ℝ) = d := by
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hnpos.ne']
  have hlamd := ahor_lam_mul_le hb
  rw [hw]
  exact ahor_W_aux hb.lam_pos.le (Nat.cast_nonneg _) hdpos hb.ceta_pos.le hb.clam_pos.le
    (Real.sqrt_nonneg _) (Chor_pos hH).le hh0 hEta hlamd hq2 hn

/-- The argument `(1 + e) s²/d²` of the logarithm lies in `[1, 2 n⁴]`, for `s = n d + d n²/4 + n`, `1 ≤ d`,
`2 ≤ n`, `0 ≤ e ≤ 1/10`. -/
theorem ahor_sig_bounds {d n e : ℝ} (hd : 1 ≤ d) (hn : 2 ≤ n) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10) :
    1 ≤ (1 + e) * (n * d + d * n ^ 2 / 4 + n) ^ 2 / d ^ 2 ∧
      (1 + e) * (n * d + d * n ^ 2 / 4 + n) ^ 2 / d ^ 2 ≤ 2 * n ^ 4 := by
  have hd0 : 0 < d := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hs0 : 0 ≤ n * d + d * n ^ 2 / 4 + n := by positivity
  have hsd : d ≤ n * d + d * n ^ 2 / 4 + n := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ n - 1 by linarith) hd0.le, sq_nonneg n]
  have hshi : n * d + d * n ^ 2 / 4 + n ≤ 5 / 4 * d * n ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hd0.le hn0) (show (0 : ℝ) ≤ n - 2 by linarith),
      mul_nonneg (show (0 : ℝ) ≤ d - 1 by linarith) (sq_nonneg n),
      mul_nonneg hn0 (show (0 : ℝ) ≤ n - 2 by linarith)]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hd0.le hsd 2, mul_nonneg he0 (sq_nonneg (n * d + d * n ^ 2 / 4 + n))]
  · rw [div_le_iff₀ (by positivity)]
    have h1 : (1 + e) * (n * d + d * n ^ 2 / 4 + n) ^ 2 ≤
        11 / 10 * (n * d + d * n ^ 2 / 4 + n) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : (n * d + d * n ^ 2 / 4 + n) ^ 2 ≤ (5 / 4 * d * n ^ 2) ^ 2 :=
      pow_le_pow_left₀ hs0 hshi 2
    have h3 : (5 / 4 * d * n ^ 2) ^ 2 = 25 / 16 * (d ^ 2 * n ^ 4) := by ring
    nlinarith [mul_nonneg (sq_nonneg d) (pow_nonneg hn0 4)]

/-- `log 2 + 4 log n ≤ m log M` for `m ≥ 6` and `M ≥ max(2, n)`. -/
theorem ahor_log_sum_le {m n M : ℝ} (hm : 6 ≤ m) (hn : 2 ≤ n) (hM2 : 2 ≤ M) (hnM : n ≤ M) :
    Real.log 2 + 4 * Real.log n ≤ m * Real.log M := by
  have hM0 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have h1 : Real.log n ≤ Real.log M := Real.log_le_log (by linarith) hnM
  have h2 : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) hM2
  have h3 : 6 * Real.log M ≤ m * Real.log M := mul_le_mul_of_nonneg_right hm hM0
  linarith

/-- `0 ≤ log((1 + ε_S) Σ_max⁻¹/d²) ≤ L_P`: `d² ≤ Σ_max⁻¹ ≤ (5 d n²/4)²` and `ε_S ≤ 1/10`, so the argument lies in
`[1, 2 n⁴]`, and `log 2 + 4 log n ≤ 5 log max(2, n, d, d^{1/2}) ≤ L_P`. -/
theorem Blk.logSig_le {d n : ℕ} (hb : Blk k d n) :
    0 ≤ log ((1 + (anchorPar k d n).epsS) * (anchorPar k d n).SigInvMax / (d : ℝ) ^ 2) ∧
      log ((1 + (anchorPar k d n).epsS) * (anchorPar k d n).SigInvMax / (d : ℝ) ^ 2) ≤ (anchorPar k d n).LP := by
  have hd := hb.one_le_d_real
  have hn := hb.two_le_n_real
  have hnpos : (0 : ℝ) < n := by linarith
  have he0 : 0 ≤ (anchorPar k d n).epsS := hb.epsS_nonneg
  have he1 : (anchorPar k d n).epsS ≤ 1 / 10 := hb.size.K4
  rw [hb.SigInvMax_eq]
  obtain ⟨hlo, hhi⟩ := ahor_sig_bounds hd hn he0 he1
  have hXpos := lt_of_lt_of_le one_pos hlo
  have hlog1 := Real.log_le_log hXpos hhi
  have hlog2 : Real.log (2 * (n : ℝ) ^ 4) = Real.log 2 + 4 * Real.log n := by
    rw [Real.log_mul (by norm_num) (pow_pos hnpos 4).ne', Real.log_pow]
    norm_num
  have hM2 : (2 : ℝ) ≤ max (max 2 (n : ℝ)) (max (d : ℝ) √(d : ℝ)) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hnM : (n : ℝ) ≤ max (max 2 (n : ℝ)) (max (d : ℝ) √(d : ℝ)) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hsum := ahor_log_sum_le (m := (k.m : ℝ)) (by exact_mod_cast hb.m_ge) hn hM2 hnM
  rw [ahor_LP_eq]
  exact ⟨Real.log_nonneg hlo, by linarith⟩

/-- The product `W(n₁) (1 + ...)`: `(K_W d ℓ⁴/h)(5/4 + C_F d² L_P³) ≤ d K_Y x^{10}` on the variables. -/
theorem ahor_Y_le {Kw CF KL d ℓ h x LP : ℝ} (hKw : 0 ≤ Kw) (hCF : 0 ≤ CF) (hKL : 0 ≤ KL) (hd : 1 ≤ d)
    (hh0 : 0 < h) (hℓ0 : 0 ≤ ℓ) (hdx : d ≤ x) (hℓx : ℓ ≤ x) (hhx : 1 / h ≤ x) (hx1 : 1 ≤ x)
    (hLP0 : 0 ≤ LP) (hLP : LP ≤ KL * ℓ) :
    Kw * d * ℓ ^ 4 / h * (1.25 + CF * d ^ 2 * LP ^ 3) ≤ d * (Kw * (1.25 + CF * KL ^ 3) * x ^ 10) := by
  have hd0 : 0 ≤ d := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hinv : 0 ≤ 1 / h := (one_div_pos.mpr hh0).le
  have hℓ4 : ℓ ^ 4 * (1 / h) ≤ x ^ 4 * x :=
    mul_le_mul (pow_le_pow_left₀ hℓ0 hℓx 4) hhx hinv (pow_nonneg hx0 4)
  have hUb : Kw * d * ℓ ^ 4 / h ≤ Kw * d * x ^ 5 := by
    have e1 : Kw * d * ℓ ^ 4 / h = Kw * d * (ℓ ^ 4 * (1 / h)) := by ring
    have e2 : Kw * d * x ^ 5 = Kw * d * (x ^ 4 * x) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hℓ4 (mul_nonneg hKw hd0)
  have hx5 : 1 ≤ x ^ 5 := one_le_pow₀ hx1
  have hd2 : d ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hd0 hdx 2
  have hLPx : LP ≤ KL * x := le_trans hLP (mul_le_mul_of_nonneg_left hℓx hKL)
  have hLP3 : LP ^ 3 ≤ (KL * x) ^ 3 := pow_le_pow_left₀ hLP0 hLPx 3
  have hA : d ^ 2 * LP ^ 3 ≤ x ^ 2 * (KL * x) ^ 3 :=
    mul_le_mul hd2 hLP3 (pow_nonneg hLP0 3) (sq_nonneg x)
  have hB : CF * d ^ 2 * LP ^ 3 ≤ CF * KL ^ 3 * x ^ 5 := by
    have h1 := mul_le_mul_of_nonneg_left hA hCF
    have e : CF * (x ^ 2 * (KL * x) ^ 3) = CF * KL ^ 3 * x ^ 5 := by ring
    linarith [h1, e]
  have hV : 1.25 + CF * d ^ 2 * LP ^ 3 ≤ (1.25 + CF * KL ^ 3) * x ^ 5 := by
    have e : (1.25 + CF * KL ^ 3) * x ^ 5 = 1.25 * x ^ 5 + CF * KL ^ 3 * x ^ 5 := by ring
    linarith
  have hV0 : 0 ≤ 1.25 + CF * d ^ 2 * LP ^ 3 := by
    have := mul_nonneg (mul_nonneg hCF (sq_nonneg d)) (pow_nonneg hLP0 3)
    linarith
  have hUb0 : 0 ≤ Kw * d * ℓ ^ 4 / h :=
    div_nonneg (mul_nonneg (mul_nonneg hKw hd0) (pow_nonneg hℓ0 4)) hh0.le
  have hKx : 0 ≤ Kw * d * x ^ 5 := mul_nonneg (mul_nonneg hKw hd0) (pow_nonneg hx0 5)
  calc Kw * d * ℓ ^ 4 / h * (1.25 + CF * d ^ 2 * LP ^ 3)
      ≤ Kw * d * x ^ 5 * ((1.25 + CF * KL ^ 3) * x ^ 5) := mul_le_mul hUb hV hV0 hKx
    _ = d * (Kw * (1.25 + CF * KL ^ 3) * x ^ 10) := by ring

/-- `y ≤ 2^⌈logb 2 y⌉₊` for `y > 0`. -/
theorem ahor_le_two_pow_ceil {y : ℝ} (hy : 0 < y) : y ≤ 2 ^ ⌈Real.logb 2 y⌉₊ := by
  have h1 : (2 : ℝ) ^ Real.logb 2 y = y := Real.rpow_logb (by norm_num) (by norm_num) hy
  have h2 : Real.logb 2 y ≤ (⌈Real.logb 2 y⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : (2 : ℝ) ^ Real.logb 2 y ≤ (2 : ℝ) ^ ((⌈Real.logb 2 y⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  rw [Real.rpow_natCast, h1] at h3
  exact h3

/-- `K_Y x^{10} ≤ 2^{a + 10 b + 1}` when `K_Y ≤ 2^a` and `x ≤ 2^b`. -/
theorem ahor_pow_ge {KY x : ℝ} (hx : 0 < x) (a b : ℕ) (ha : KY ≤ 2 ^ a)
    (hb : x ≤ 2 ^ b) : KY * x ^ 10 ≤ (2 : ℝ) ^ (a + 10 * b + 1) := by
  have hx10 : x ^ 10 ≤ (2 ^ b) ^ 10 := pow_le_pow_left₀ hx.le hb 10
  have e : (2 : ℝ) ^ (a + 10 * b + 1) = 2 ^ a * (2 ^ b) ^ 10 * 2 := by
    rw [pow_succ, pow_add, pow_mul']
  rw [e]
  have h1 : KY * x ^ 10 ≤ 2 ^ a * (2 ^ b) ^ 10 := mul_le_mul ha hx10 (by positivity) (by positivity)
  have h0 : (0 : ℝ) ≤ 2 ^ a * (2 ^ b) ^ 10 := by positivity
  linarith

/-- `(1/2)^N K_Y x^{10} ≤ 1` when `K_Y x^{10} ≤ 2^N`. -/
theorem ahor_hpow {KY x : ℝ} (N : ℕ) (h2N : KY * x ^ 10 ≤ 2 ^ N) :
    (1 / 2 : ℝ) ^ N * (KY * x ^ 10) ≤ 1 := by
  calc (1 / 2 : ℝ) ^ N * (KY * x ^ 10) ≤ (1 / 2 : ℝ) ^ N * 2 ^ N :=
        mul_le_mul_of_nonneg_left h2N (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- The integer cut-off: `N ≤ (|logb 2 K_Y| + 22)/log 2 · ℓ` when `a < u + 1`, `b < ℓ/log 2 + 1`, `log 2 ≤ ℓ`. -/
theorem ahor_N_bound {ℓ L2 u a b : ℝ} (hL2 : 0 < L2) (hℓ : L2 ≤ ℓ) (ha : a < u + 1)
    (hb : b < ℓ / L2 + 1) : a + 10 * b + 1 ≤ (|u| + 22) / L2 * ℓ := by
  have ht : 1 ≤ ℓ / L2 := (one_le_div hL2).2 hℓ
  have hu : |u| ≤ |u| * (ℓ / L2) := le_mul_of_one_le_right (abs_nonneg u) ht
  have hu' : u ≤ |u| := le_abs_self u
  have e : (|u| + 22) / L2 * ℓ = (|u| + 22) * (ℓ / L2) := by ring
  rw [e]
  nlinarith

/-- The final assembly on the variables: `A B ≤ Ub Vb`, `Ub Vb ≤ d K_Y x^{10}`, `(1/2)^N K_Y x^{10} ≤ 1`. -/
theorem ahor_cut_final {A ϱ D1 Ub Vb KY x d : ℝ} (N : ℕ) (hA : A ≤ Ub) (hB0 : 0 ≤ (2 * ϱ + D1 ^ 2) / 2)
    (hB1 : (2 * ϱ + D1 ^ 2) / 2 ≤ Vb) (hUb0 : 0 ≤ Ub) (hUbVb : Ub * Vb ≤ d * (KY * x ^ 10))
    (hd0 : 0 ≤ d) (hpow : (1 / 2 : ℝ) ^ N * (KY * x ^ 10) ≤ 1) :
    A * ((1 / 2) ^ N * (2 * ϱ + D1 ^ 2) / 2) ≤ d := by
  have hAB : A * ((2 * ϱ + D1 ^ 2) / 2) ≤ Ub * Vb := mul_le_mul hA hB1 hB0 hUb0
  calc A * ((1 / 2) ^ N * (2 * ϱ + D1 ^ 2) / 2) = (1 / 2) ^ N * (A * ((2 * ϱ + D1 ^ 2) / 2)) := by ring
    _ ≤ (1 / 2) ^ N * (Ub * Vb) := mul_le_mul_of_nonneg_left hAB (by positivity)
    _ ≤ (1 / 2) ^ N * (d * (KY * x ^ 10)) := mul_le_mul_of_nonneg_left hUbVb (by positivity)
    _ = d * ((1 / 2) ^ N * (KY * x ^ 10)) := by ring
    _ ≤ d * 1 := mul_le_mul_of_nonneg_left hpow hd0
    _ = d := mul_one d

/-- **The cut-off of Lemma C.7 of the paper.** A constant `K_N` of `k` such that at every `d ≥ 1`, `0 < h ≤ 1`
some `N ≥ 1` with `N ≤ K_N log(2d/h)` has `W n₁ 2^{-N} (2ϱ + D₁²)/2 ≤ d`. -/
theorem exists_cutoff (hk : k.Valid) (hsz : ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK)
    (hH : k.HorizonOK) (hstep : P1Step) :
    ∃ KN : ℝ, 0 ≤ KN ∧ ∀ d : ℕ, 1 ≤ d → ∀ h : ℝ, 0 < h → h ≤ 1 → ∃ N : ℕ, 1 ≤ N ∧
      (N : ℝ) ≤ KN * log (2 * d / h) ∧
      (anchorPar k d (anchorHorizon k d h)).wRead * (anchorHorizon k d h) *
          ((1 / 2) ^ N * (2 * rhoS (anchorPar k d (anchorHorizon k d h)) +
            (anchorPar k d (anchorHorizon k d h)).D1 ^ 2) / 2) ≤ d := by
  obtain ⟨hce, hcl, hCF1⟩ := hk.pos
  have hCF0 : (0 : ℝ) ≤ k.CF := by linarith
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKL0 : 0 ≤ awKL k := by
    unfold awKL
    have := Real.log_nonneg (le_max_left (1 : ℝ) (2 * k.Chor))
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hKw0 : 0 ≤ k.ceta * k.clam * √(2 * k.Chor) / 8 :=
    div_nonneg (mul_nonneg (mul_nonneg hce.le hcl.le) (Real.sqrt_nonneg _)) (by norm_num)
  obtain ⟨KY, hKY⟩ : ∃ KY : ℝ,
      KY = max 1 (k.ceta * k.clam * √(2 * k.Chor) / 8 * (1.25 + k.CF * awKL k ^ 3)) := ⟨_, rfl⟩
  have hKY1 : 1 ≤ KY := by rw [hKY]; exact le_max_left _ _
  have hKY2 : k.ceta * k.clam * √(2 * k.Chor) / 8 * (1.25 + k.CF * awKL k ^ 3) ≤ KY := by
    rw [hKY]; exact le_max_right _ _
  have hKYpos : 0 < KY := by linarith
  have hlogKY : 0 ≤ Real.logb 2 KY := div_nonneg (Real.log_nonneg hKY1) hL2.le
  refine ⟨(|Real.logb 2 KY| + 22) / Real.log 2, div_nonneg (by positivity) hL2.le, ?_⟩
  intro d hd h hh0 hh1
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := by linarith
  obtain ⟨hx2, hdx, hhx⟩ := ahor_facts hdR hh0 hh1
  obtain ⟨hℓ, hℓx⟩ := ahor_log_facts hx2
  have hℓ0 : 0 ≤ Real.log (2 * d / h) := by linarith
  have hL2le : Real.log 2 ≤ Real.log (2 * d / h) := Real.log_le_log (by norm_num) hx2
  have hx0 : 0 < (2 : ℝ) * d / h := by linarith
  have hn₁ := (hH d hd h hh0 hh1).1
  have hb : Blk k d (anchorHorizon k d h) := blk_of_p1Step hstep hk hd hn₁ (hsz d _ hd hn₁)
  have hA := wRead_mul_horizon_le hH hb hh0 hh1
  have hLP := LP_horizon_le hH hd hh0 hh1
  have hLP0 : 0 ≤ (anchorPar k d (anchorHorizon k d h)).LP := hb.LP_pos.le
  have hϱ : rhoS (anchorPar k d (anchorHorizon k d h)) ≤ 1.25 := hb.rhoS_le
  have hϱ0 : 0 ≤ rhoS (anchorPar k d (anchorHorizon k d h)) := rhoS_nonneg _
  have hFmax : (anchorPar k d (anchorHorizon k d h)).Fmax =
      k.CF * (d : ℝ) ^ 2 * (anchorPar k d (anchorHorizon k d h)).LP ^ 3 := rfl
  have hD1 : (anchorPar k d (anchorHorizon k d h)).D1 ^ 2 =
      2 * (anchorPar k d (anchorHorizon k d h)).Fmax := by
    unfold LGPar.D1
    exact Real.sq_sqrt (by linarith [hb.Fmax_pos])
  have hB1 : (2 * rhoS (anchorPar k d (anchorHorizon k d h)) +
      (anchorPar k d (anchorHorizon k d h)).D1 ^ 2) / 2 ≤
      1.25 + k.CF * (d : ℝ) ^ 2 * (anchorPar k d (anchorHorizon k d h)).LP ^ 3 := by
    rw [hFmax] at hD1
    linarith
  have hB0 : 0 ≤ (2 * rhoS (anchorPar k d (anchorHorizon k d h)) +
      (anchorPar k d (anchorHorizon k d h)).D1 ^ 2) / 2 := by
    have := sq_nonneg (anchorPar k d (anchorHorizon k d h)).D1
    exact div_nonneg (by linarith) (by norm_num)
  have hY := ahor_Y_le hKw0 hCF0 hKL0 hdR hh0 hℓ0 hdx hℓx hhx (by linarith) hLP0 hLP
  have hK : k.ceta * k.clam * √(2 * k.Chor) / 8 * (1.25 + k.CF * awKL k ^ 3) * (2 * (d : ℝ) / h) ^ 10 ≤
      KY * (2 * (d : ℝ) / h) ^ 10 := mul_le_mul_of_nonneg_right hKY2 (pow_nonneg hx0.le 10)
  have hUbVb := le_trans hY (mul_le_mul_of_nonneg_left hK hd0)
  have ha := ahor_le_two_pow_ceil hKYpos
  have hb2 := ahor_le_two_pow_ceil hx0
  have h2N := ahor_pow_ge hx0 _ _ ha hb2
  have hpow := ahor_hpow _ h2N
  refine ⟨⌈Real.logb 2 KY⌉₊ + 10 * ⌈Real.logb 2 (2 * d / h)⌉₊ + 1, by omega, ?_, ?_⟩
  · have hlogx : 0 ≤ Real.logb 2 (2 * d / h) := div_nonneg hℓ0 hL2.le
    have haa : ((⌈Real.logb 2 KY⌉₊ : ℕ) : ℝ) < Real.logb 2 KY + 1 := Nat.ceil_lt_add_one hlogKY
    have hbb : ((⌈Real.logb 2 (2 * d / h)⌉₊ : ℕ) : ℝ) < Real.log (2 * d / h) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one hlogx
    have key := ahor_N_bound hL2 hL2le haa hbb
    have hcast : ((⌈Real.logb 2 KY⌉₊ + 10 * ⌈Real.logb 2 (2 * d / h)⌉₊ + 1 : ℕ) : ℝ) =
        ((⌈Real.logb 2 KY⌉₊ : ℕ) : ℝ) + 10 * ((⌈Real.logb 2 (2 * d / h)⌉₊ : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [hcast]
    exact key
  · exact ahor_cut_final _ hA hB0 hB1 (by positivity) hUbVb hd0 hpow

end BcoDim.Width
