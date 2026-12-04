/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Spec.P1
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Std.Internal.Order.Automation

@[expose] public section

/-!
# The parameter block of the anchor's learner

`anchorPar k d n` is `A(1/2, d^{1/2})` from the origin. Every statement carries the hypotheses `Blk k d n`: the
conditions `R1` to `R8` and `K1` on the constants (`LGConst.Valid`), `1 ≤ d`, `2 ≤ n`, the size conditions
(`LGPar.SizeOK`) and the step bound of P1, `(1/4) η λ D_max (1 + W_max²) ≤ 1/(2d)` (`P1Step` at `(k, d, n)`).

This file gives the positivity of the block, the identities `κ = η/8`, `W = ηλ/8 = κλ`, `Σ₁ = I/d` and the bound
`ȳ ≤ 1/(4d)` that (step) gives.
-/

open Real

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

open BcoDim.Anchor

/-- The hypotheses on the constants at `(d, n)`: `R1` to `R8` and `K1`, `1 ≤ d`, `2 ≤ n`, the size conditions, and
the step bound. -/
structure Blk (k : LGConst) (d n : ℕ) : Prop where
  valid : k.Valid
  one_le_d : 1 ≤ d
  two_le_n : 2 ≤ n
  size : (anchorPar k d n).SizeOK
  step : 1 / 4 * (anchorPar k d n).eta * (anchorPar k d n).lam * (anchorPar k d n).Dmax *
      (1 + (anchorPar k d n).Wmax ^ 2) ≤ 1 / (2 * d)

/-- `Blk` from (P1). -/
theorem blk_of_p1Step (hstep : P1Step) {k : LGConst} (hk : k.Valid) {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (hs : (anchorPar k d n).SizeOK) : Blk k d n :=
  ⟨hk, hd, hn, hs, hstep k hk d n hd hn hs⟩

section Fields

variable {k : LGConst} {d n : ℕ}

@[simp] theorem anchorPar_k : (anchorPar k d n).k = k := rfl
@[simp] theorem anchorPar_n : (anchorPar k d n).n = n := rfl
@[simp] theorem anchorPar_theta0 : (anchorPar k d n).theta0 = 1 / 2 := rfl
@[simp] theorem anchorPar_diam : (anchorPar k d n).diam = √(d : ℝ) := rfl
@[simp] theorem anchorPar_x0 : (anchorPar k d n).x0 = 0 := rfl

/-- `κ` of the interface is `LGPar.kap` of the statements. -/
theorem kap_eq_LGPar_kap (p : LGPar d) : kap p = p.kap := rfl

end Fields

namespace Blk

variable {k : LGConst} {d n : ℕ} (hb : Blk k d n)
include hb


theorem d_pos : (0 : ℝ) < d := by exact_mod_cast hb.one_le_d

theorem n_pos : (0 : ℝ) < n := by have := hb.two_le_n; positivity

theorem one_le_d_real : (1 : ℝ) ≤ d := by exact_mod_cast hb.one_le_d

theorem two_le_n_real : (2 : ℝ) ≤ n := by exact_mod_cast hb.two_le_n

theorem m_ge : 6 ≤ k.m := by exact_mod_cast hb.valid.R3

omit hb in
/-- The base `M = max(2, n, d, d^{1/2})` of `c_P = M^m`. -/
theorem cP_eq : (anchorPar k d n).cP = (max (max 2 (n : ℝ)) (max (d : ℝ) √(d : ℝ))) ^ k.m := rfl

omit hb in
theorem base_ge_two : (2 : ℝ) ≤ max (max 2 (n : ℝ)) (max (d : ℝ) √(d : ℝ)) :=
  le_trans (le_max_left _ _) (le_max_left _ _)

theorem two_le_cP : (2 : ℝ) ≤ (anchorPar k d n).cP := by
  rw [cP_eq]
  have hM := base_ge_two (d := d) (n := n)
  have hm : 1 ≤ k.m := le_trans (by norm_num) hb.m_ge
  calc (2 : ℝ) ≤ max (max 2 (n : ℝ)) (max (d : ℝ) √(d : ℝ)) := hM
    _ ≤ _ := le_self_pow₀ (by linarith) (by omega)

theorem cP_pos : 0 < (anchorPar k d n).cP := by have := hb.two_le_cP; linarith

/-- `L_P ≥ 6 log 2 ≥ 4`, in particular `L_P ≥ 1`. -/
theorem four_le_LP : 4 ≤ (anchorPar k d n).LP := by
  have h1 : (anchorPar k d n).LP = k.m * log (max (max 2 (n : ℝ)) (max (d : ℝ) √(d : ℝ))) := by
    rw [LGPar.LP, cP_eq, log_pow]
  rw [h1]
  have hlog : log 2 ≤ log (max (max 2 (n : ℝ)) (max (d : ℝ) √(d : ℝ))) :=
    log_le_log (by norm_num) (base_ge_two (d := d) (n := n))
  have hl2 := log_two_gt_d9
  have hm : (6 : ℝ) ≤ k.m := by exact_mod_cast hb.m_ge
  nlinarith

theorem LP_pos : 0 < (anchorPar k d n).LP := by have := hb.four_le_LP; linarith

theorem one_le_LP : 1 ≤ (anchorPar k d n).LP := by have := hb.four_le_LP; linarith

theorem CD_pos : 0 < k.CD := by have := hb.valid.R2; linarith

theorem CW_pos : 0 < k.CW := by have := hb.valid.R1; linarith

theorem CF_pos : 0 < k.CF := by have := hb.valid.pos.2.2; linarith

theorem ceta_pos : 0 < k.ceta := hb.valid.pos.1

theorem clam_pos : 0 < k.clam := hb.valid.pos.2.1

theorem Dmax_pos : 0 < (anchorPar k d n).Dmax := by
  have := hb.CD_pos
  have := hb.LP_pos
  have := hb.d_pos
  simp only [LGPar.Dmax, anchorPar_k, anchorPar_diam]
  positivity

theorem Wmax_pos : 0 < (anchorPar k d n).Wmax := by
  have := hb.CW_pos
  have := hb.LP_pos
  have := hb.d_pos
  simp only [LGPar.Wmax, anchorPar_k]
  positivity

theorem Fmax_pos : 0 < (anchorPar k d n).Fmax := by
  have := hb.CF_pos
  have := hb.LP_pos
  have := hb.d_pos
  simp only [LGPar.Fmax, anchorPar_k]
  positivity

theorem lam_pos : 0 < (anchorPar k d n).lam := by
  have := hb.clam_pos
  have := hb.Fmax_pos
  have := hb.LP_pos
  simp only [LGPar.lam, anchorPar_k]
  positivity

theorem eta_pos : 0 < (anchorPar k d n).eta := by
  have := hb.ceta_pos
  have := hb.Dmax_pos
  have := hb.LP_pos
  have := hb.d_pos
  have := hb.n_pos
  simp only [LGPar.eta, anchorPar_k, anchorPar_n]
  refine mul_pos (div_pos ‹_› ‹_›) (lt_min ?_ ?_)
  · exact sqrt_pos.2 (div_pos ‹_› ‹_›)
  · positivity

theorem D1_pos : 0 < (anchorPar k d n).D1 := by
  have := hb.Fmax_pos
  simp only [LGPar.D1]
  positivity

omit hb in
theorem kap_eq : kap (anchorPar k d n) = (anchorPar k d n).eta / 8 := by
  simp only [kap, anchorPar_theta0]
  ring

theorem kap_pos : 0 < kap (anchorPar k d n) := by rw [kap_eq]; have := hb.eta_pos; positivity

omit hb in
theorem wRead_eq : (anchorPar k d n).wRead = kap (anchorPar k d n) * (anchorPar k d n).lam := by
  simp only [LGPar.wRead, kap, anchorPar_theta0]
  ring

theorem wRead_pos : 0 < (anchorPar k d n).wRead := by rw [wRead_eq]; exact mul_pos hb.kap_pos hb.lam_pos

omit hb in
theorem sig1_eq : (anchorPar k d n).sig1 = √(d : ℝ) / d := rfl

theorem sig1_pos : 0 < (anchorPar k d n).sig1 := by
  rw [sig1_eq]
  have := hb.d_pos
  positivity

theorem sig1_sq : (anchorPar k d n).sig1 ^ 2 = 1 / d := by
  rw [sig1_eq, div_pow, sq_sqrt hb.d_pos.le]
  have := hb.d_pos
  field_simp

theorem sig1_inv : (anchorPar k d n).sig1⁻¹ = √(d : ℝ) := by
  rw [sig1_eq, inv_div]
  have h := hb.d_pos
  rw [div_eq_iff (sqrt_pos.2 h).ne', mul_self_sqrt h.le]

theorem SigInvMax_eq : (anchorPar k d n).SigInvMax = (n * d + d * (n : ℝ) ^ 2 / 4 + n) ^ 2 := by
  simp only [LGPar.SigInvMax, anchorPar_n, anchorPar_diam, sq_sqrt hb.d_pos.le]
  congr 2
  have := hb.d_pos
  field_simp

theorem SigInvMax_pos : 0 < (anchorPar k d n).SigInvMax := by
  rw [hb.SigInvMax_eq]
  have := hb.d_pos
  have := hb.n_pos
  positivity

/-- `η D_max ≤ c_η (d/n)^{1/2}`. -/
theorem eta_mul_Dmax_le : (anchorPar k d n).eta * (anchorPar k d n).Dmax ≤ k.ceta * √((d : ℝ) / n) := by
  have hD := hb.Dmax_pos
  have h : (anchorPar k d n).eta * (anchorPar k d n).Dmax = k.ceta * min (√((d : ℝ) / n)) (1 / (d * √(anchorPar k d n).LP)) := by
    simp only [LGPar.eta, anchorPar_k, anchorPar_n]
    field_simp
  rw [h]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) hb.ceta_pos.le

/-- `ȳ = κ λ D_max (W_max² + 1) ≤ 1/(4d)`, by (step). -/
theorem ybar_le : (anchorPar k d n).ybar ≤ 1 / (4 * d) := by
  have h := hb.step
  have hd := hb.d_pos
  simp only [LGPar.ybar, ← kap_eq_LGPar_kap, kap_eq]
  have : 1 / (4 * (d : ℝ)) = 1 / 2 * (1 / (2 * d)) := by field_simp; ring
  rw [this]
  nlinarith

end Blk

end BcoDim.Width
