/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

@[expose] public section

/-!
# The arithmetic of Proposition C.1 of the paper

The bound of the width chain, `√2 (2 + δ/2) d + 2 N² ϱ^{1/2} (A + W n (4/5) δ + 3 c d L + W n τ̄)`, is at most
`C ℓ⁶ (δ/h + 1) d` once `N ≤ K_N ℓ`, `ϱ ≤ 5/4`, `A ≤ K_X d L_P`, `L_P ≤ K_L ℓ`, `W n ≤ K_W d ℓ⁴/h`, `W n τ̄ ≤ d`,
`c ≤ K_c`, `0 ≤ L ≤ L_P`, with `ℓ ≥ log 2` (so `ℓ^j ≤ 2^{6-j} ℓ⁶`, `log 2 > 1/2`) and `0 < h ≤ 1`.
-/

open Real

namespace BcoDim.Width

/-- `C = 2⁸ + 3 K_N² (8 (K_X K_L + 3 K_c K_L) + K_W + 16)`. -/
noncomputable def awC (KN KX KL KW Kc : ℝ) : ℝ := 2 ^ 8 + 3 * KN ^ 2 * (8 * (KX * KL + 3 * Kc * KL) + KW + 16)

/-- `ℓ³ ≤ 8 ℓ⁶` and `ℓ² ≤ 16 ℓ⁶` once `ℓ ≥ 1/2`. -/
theorem awar_pow_le (ℓ : ℝ) (hL : 1 / 2 ≤ ℓ) : ℓ ^ 3 ≤ 8 * ℓ ^ 6 ∧ ℓ ^ 2 ≤ 16 * ℓ ^ 6 := by
  have h3 : (1 / 8 : ℝ) ≤ ℓ ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hL 3
    norm_num at h
    linarith
  have h4 : (1 / 16 : ℝ) ≤ ℓ ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hL 4
    norm_num at h
    linarith
  have e3 : ℓ ^ 6 = ℓ ^ 3 * ℓ ^ 3 := by ring
  have e4 : ℓ ^ 6 = ℓ ^ 2 * ℓ ^ 4 := by ring
  have p3 : 0 ≤ ℓ ^ 3 := by linarith
  have p2 : 0 ≤ ℓ ^ 2 := sq_nonneg ℓ
  constructor
  · rw [e3]
    nlinarith [mul_nonneg p3 (by linarith : (0 : ℝ) ≤ 8 * ℓ ^ 3 - 1)]
  · rw [e4]
    nlinarith [mul_nonneg p2 (by linarith : (0 : ℝ) ≤ 16 * ℓ ^ 4 - 1)]

/-- A square root is at most any nonnegative bound whose square dominates. -/
theorem awar_sqrt_le (x y : ℝ) (hy : 0 ≤ y) (hx : x ≤ y ^ 2) : √x ≤ y :=
  calc √x ≤ √(y ^ 2) := Real.sqrt_le_sqrt hx
    _ = y := Real.sqrt_sq hy

/-- The first term: `√2 (2 + δ/2) d ≤ 2⁸ ℓ⁶ (q + 1) d` once `δ ≤ q`. -/
theorem awar_T1 (ℓ q d δ : ℝ) (hL : 1 / 2 ≤ ℓ) (hq : 0 ≤ q) (hd : 0 ≤ d) (hδ : 0 ≤ δ) (hδq : δ ≤ q) :
    √2 * (2 + δ / 2) * d ≤ 2 ^ 8 * ℓ ^ 6 * (q + 1) * d := by
  have hs : √2 ≤ 3 / 2 := awar_sqrt_le 2 (3 / 2) (by norm_num) (by norm_num)
  have hℓ6 : 1 / 64 ≤ ℓ ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hL 6
    norm_num at h
    linarith
  have hA : 2 + δ / 2 ≤ 2 * (q + 1) := by linarith
  have hB : √2 * (2 + δ / 2) ≤ 3 * (q + 1) := by
    calc √2 * (2 + δ / 2) ≤ 3 / 2 * (2 + δ / 2) :=
          mul_le_mul_of_nonneg_right hs (by linarith)
      _ ≤ 3 / 2 * (2 * (q + 1)) := mul_le_mul_of_nonneg_left hA (by norm_num)
      _ = 3 * (q + 1) := by ring
  have hC : 3 * (q + 1) ≤ 2 ^ 8 * ℓ ^ 6 * (q + 1) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 ^ 8 * ℓ ^ 6 - 4) (by linarith : (0 : ℝ) ≤ q + 1)]
  calc √2 * (2 + δ / 2) * d ≤ 3 * (q + 1) * d := mul_le_mul_of_nonneg_right hB hd
    _ ≤ 2 ^ 8 * ℓ ^ 6 * (q + 1) * d := mul_le_mul_of_nonneg_right hC hd

/-- The second term: `3 KN² ℓ² d (KX KL ℓ + KW ℓ⁴ q + 3 Kc KL ℓ + 1)` is at most `C₂ ℓ⁶ (q + 1) d`, with
`C₂ = 3 KN² (8 (KX KL + 3 Kc KL) + KW + 16)`. -/
theorem awar_T2 (KN KX KL KW Kc ℓ q d : ℝ) (hKX : 0 ≤ KX) (hKL : 0 ≤ KL) (hKW : 0 ≤ KW) (hKc : 0 ≤ Kc)
    (hL : 1 / 2 ≤ ℓ) (hq : 0 ≤ q) (hd : 0 ≤ d) :
    3 * (KN ^ 2 * ℓ ^ 2) * (d * (KX * KL * ℓ + KW * ℓ ^ 4 * q + 3 * Kc * KL * ℓ + 1)) ≤
      3 * KN ^ 2 * (8 * (KX * KL + 3 * Kc * KL) + KW + 16) * ℓ ^ 6 * (q + 1) * d := by
  obtain ⟨h3, h2⟩ := awar_pow_le ℓ hL
  have hK1 : 0 ≤ KX * KL + 3 * Kc * KL :=
    add_nonneg (mul_nonneg hKX hKL) (mul_nonneg (mul_nonneg (by norm_num) hKc) hKL)
  have hℓ6 : 0 ≤ ℓ ^ 6 := pow_nonneg (by linarith) 6
  have hP : 0 ≤ 3 * KN ^ 2 * d := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg KN)) hd
  have stepA : ℓ ^ 2 * (KX * KL * ℓ + KW * ℓ ^ 4 * q + 3 * Kc * KL * ℓ + 1) ≤
      ℓ ^ 6 * (8 * (KX * KL + 3 * Kc * KL) + KW * q + 16) := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hK1]
  have stepB : 3 * (KN ^ 2 * ℓ ^ 2) * (d * (KX * KL * ℓ + KW * ℓ ^ 4 * q + 3 * Kc * KL * ℓ + 1)) ≤
      3 * KN ^ 2 * d * (ℓ ^ 6 * (8 * (KX * KL + 3 * Kc * KL) + KW * q + 16)) := by
    have := mul_le_mul_of_nonneg_left stepA hP
    linarith
  have stepC : 8 * (KX * KL + 3 * Kc * KL) + KW * q + 16 ≤
      (8 * (KX * KL + 3 * Kc * KL) + KW + 16) * (q + 1) := by
    nlinarith [mul_nonneg hK1 hq]
  have stepD : ℓ ^ 6 * (8 * (KX * KL + 3 * Kc * KL) + KW * q + 16) ≤
      ℓ ^ 6 * ((8 * (KX * KL + 3 * Kc * KL) + KW + 16) * (q + 1)) :=
    mul_le_mul_of_nonneg_left stepC hℓ6
  have stepE := mul_le_mul_of_nonneg_left stepD hP
  linarith [stepB, stepE]

theorem awC_ge (KN KX KL KW Kc : ℝ) (hKX : 0 ≤ KX) (hKL : 0 ≤ KL) (hKW : 0 ≤ KW) (hKc : 0 ≤ Kc) :
    13 ≤ awC KN KX KL KW Kc := by
  unfold awC
  have h1 : 0 ≤ 8 * (KX * KL + 3 * Kc * KL) + KW + 16 := by
    have e1 := mul_nonneg hKX hKL
    have e2 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hKc) hKL
    linarith
  have h2 : 0 ≤ 3 * KN ^ 2 * (8 * (KX * KL + 3 * Kc * KL) + KW + 16) :=
    mul_nonneg (by positivity) h1
  have h256 : (2 : ℝ) ^ 8 = 256 := by norm_num
  rw [h256]
  linarith

/-- **The arithmetic of Proposition C.1 of the paper.** -/
theorem awArith {KN KX KL KW Kc d ℓ h δ N ϱ A Wn τ c lg LP : ℝ}
    (hKX : 0 ≤ KX) (hKL : 0 ≤ KL) (hKW : 0 ≤ KW) (hKc : 0 ≤ Kc)
    (hd : 1 ≤ d) (hℓ : log 2 ≤ ℓ) (hh0 : 0 < h) (hh1 : h ≤ 1) (hδ : 0 ≤ δ)
    (hN0 : 0 ≤ N) (hN : N ≤ KN * ℓ) (hϱ : ϱ ≤ 1.25)
    (hA : A ≤ KX * (d * LP)) (hLP : LP ≤ KL * ℓ)
    (hWn : Wn ≤ KW * d * ℓ ^ 4 / h) (hWτ : Wn * τ ≤ d)
    (hc : c ≤ Kc) (hlg0 : 0 ≤ lg) (hlg : lg ≤ LP) :
    √2 * (2 + δ / 2) * d + 2 * N ^ 2 * √ϱ * (A + Wn * (4 / 5 * δ) + 3 * (c * (d * lg)) + Wn * τ) ≤
      awC KN KX KL KW Kc * ℓ ^ 6 * (δ / h + 1) * d := by
  have hL : (1 / 2 : ℝ) ≤ ℓ := by
    have h := Real.log_two_gt_d9
    norm_num at h
    linarith
  have hℓ0 : (0 : ℝ) ≤ ℓ := by linarith
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have h2N : 0 ≤ 2 * N ^ 2 := by positivity
  -- the square root factor and the square of N
  have hϱ' : ϱ ≤ (3 / 2) ^ 2 := by
    norm_num at hϱ ⊢
    linarith
  have hs : √ϱ ≤ 3 / 2 := awar_sqrt_le ϱ (3 / 2) (by norm_num) hϱ'
  have hN2 : N ^ 2 ≤ KN ^ 2 * ℓ ^ 2 := by
    have h := pow_le_pow_left₀ hN0 hN 2
    rw [mul_pow] at h
    exact h
  have hS : 2 * N ^ 2 * √ϱ ≤ 3 * (KN ^ 2 * ℓ ^ 2) := by
    calc 2 * N ^ 2 * √ϱ ≤ 2 * N ^ 2 * (3 / 2) := mul_le_mul_of_nonneg_left hs h2N
      _ = 3 * N ^ 2 := by ring
      _ ≤ 3 * (KN ^ 2 * ℓ ^ 2) := by linarith
  -- q stands for δ / h
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = δ / h := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact div_nonneg hδ hh0.le
  have hδq : δ ≤ q := by
    rw [hq, le_div_iff₀ hh0]
    have := mul_le_mul_of_nonneg_left hh1 hδ
    linarith
  have hWq : Wn * (4 / 5 * δ) ≤ KW * d * ℓ ^ 4 * q := by
    have hpos : 0 ≤ KW * d * ℓ ^ 4 / h :=
      div_nonneg (mul_nonneg (mul_nonneg hKW hd0) (pow_nonneg hℓ0 4)) hh0.le
    have h1 : Wn * (4 / 5 * δ) ≤ KW * d * ℓ ^ 4 / h * (4 / 5 * δ) :=
      mul_le_mul_of_nonneg_right hWn (by linarith)
    have h2 : KW * d * ℓ ^ 4 / h * (4 / 5 * δ) ≤ KW * d * ℓ ^ 4 / h * δ :=
      mul_le_mul_of_nonneg_left (by linarith) hpos
    have h3 : KW * d * ℓ ^ 4 / h * δ = KW * d * ℓ ^ 4 * q := by
      rw [hq]
      ring
    linarith
  -- the bracket is at most U
  have hc2 : c * (d * lg) ≤ Kc * (d * (KL * ℓ)) := by
    have h1 : c * (d * lg) ≤ Kc * (d * lg) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hd0 hlg0)
    have h2 : Kc * (d * lg) ≤ Kc * (d * LP) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlg hd0) hKc
    have h3 : Kc * (d * LP) ≤ Kc * (d * (KL * ℓ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLP hd0) hKc
    linarith
  have hA2 : A ≤ KX * (d * (KL * ℓ)) :=
    le_trans hA (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLP hd0) hKX)
  have hB : A + Wn * (4 / 5 * δ) + 3 * (c * (d * lg)) + Wn * τ ≤
      d * (KX * KL * ℓ + KW * ℓ ^ 4 * q + 3 * Kc * KL * ℓ + 1) := by
    linarith
  have hbr : 0 ≤ KX * KL * ℓ + KW * ℓ ^ 4 * q + 3 * Kc * KL * ℓ + 1 := by
    have e1 := mul_nonneg (mul_nonneg hKX hKL) hℓ0
    have e2 := mul_nonneg (mul_nonneg hKW (pow_nonneg hℓ0 4)) hq0
    have e3 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hKc) hKL) hℓ0
    linarith
  have hU0 : 0 ≤ d * (KX * KL * ℓ + KW * ℓ ^ 4 * q + 3 * Kc * KL * ℓ + 1) := mul_nonneg hd0 hbr
  have hT2 : 2 * N ^ 2 * √ϱ * (A + Wn * (4 / 5 * δ) + 3 * (c * (d * lg)) + Wn * τ) ≤
      3 * (KN ^ 2 * ℓ ^ 2) * (d * (KX * KL * ℓ + KW * ℓ ^ 4 * q + 3 * Kc * KL * ℓ + 1)) :=
    le_trans (mul_le_mul_of_nonneg_left hB (mul_nonneg h2N (Real.sqrt_nonneg ϱ)))
      (mul_le_mul_of_nonneg_right hS hU0)
  have T1 := awar_T1 ℓ q d δ hL hq0 hd0 hδ hδq
  have T2 := awar_T2 KN KX KL KW Kc ℓ q d hKX hKL hKW hKc hL hq0 hd0
  unfold awC
  rw [← hq]
  linarith [T1, T2, hT2]

end BcoDim.Width
