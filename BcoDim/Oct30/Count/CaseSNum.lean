/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSBBH

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the accuracies of the inner octaves and the inequalities between them

The inequalities among the levels and accuracies that the checks between
octaves, the comparator, the sub-leaders and the answer use, as real-number lemmas. The accuracy of inner octave `j`
is `G'_j = 29 κ₂ G/2^j` (`sGj`, physical units; `G'_j/c_ψ` in the units of `ψ`), the probe scale `s = 1/(80·2^{11})`
(`sS`), so that `29 s κ₂ G = G'_{11}/80`.

`caseSNum`: from `D ≥ 10^{32}`, in the range `κ₂ G < D^{-7/16}` of Case S, every inequality of `CaseSNum` holds.
The margins come from `κ₂/κ = D^{3/10} ≥ 10^9`, `κ₃ = D^{3/8} ≥ 10^{12}` and `κ₃ κ₂ G < D^{-1/16} ≤ 1/100`.
-/

open Real

namespace BcoDim.Oct30.Count

variable {D : ℕ}

/-- The probe scale of the inner octaves, `s = 1/(80·2^{11})`. -/
noncomputable def sS : ℝ := 1 / (80 * 2 ^ 11)

/-- The accuracy of inner octave `j`, `G'_j = 29 κ₂ G/2^j` (physical units). -/
noncomputable def sGj (D : ℕ) (G : ℝ) (j : ℕ) : ℝ := 29 * topKappa2 D * G / 2 ^ j

lemma sS_pos : 0 < sS := by unfold sS; norm_num

lemma sS_le_one : sS ≤ 1 := by unfold sS; norm_num

lemma sGj_succ (G : ℝ) (j : ℕ) : sGj D G (j + 1) = sGj D G j / 2 := by
  unfold sGj
  rw [pow_succ]
  ring

/-- `√2 ∈ (1.414, 1.4143)`. -/
lemma sqrt_two_bounds : 1.414 < √(2 : ℝ) ∧ √(2 : ℝ) < 1.4143 := by
  have h0 : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg _
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

/-- `10 ≤ c_ψ ≤ 11`. -/
lemma sC_bounds : 10 ≤ sC ∧ sC ≤ 11 := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  have hp : 0 < 5 / 2 * √(2 : ℝ) := by positivity
  have hinv : 1 / (5 / 2 * √(2 : ℝ)) ≤ 1 / (5 / 2 * 1.414) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hinv0 : 0 ≤ 1 / (5 / 2 * √(2 : ℝ)) := by positivity
  unfold sC frameCE
  constructor
  · nlinarith
  · have : (1 : ℝ) / (5 / 2 * 1.414) ≤ 0.3 := by norm_num
    nlinarith

/-- The inequalities of Case S among the levels `h₁`, `λ_t - f(x°) ≤ 6.5 h₁`, the accuracies `G'_j` and the bands
`κ₃ G'_j/c_ψ`, for `j ≤ 11`. -/
structure CaseSNum (D : ℕ) (G : ℝ) : Prop where
  /-- `1 ≤ κ`, `0 < κ₂`, `κ₂ G ≤ 1/48`, `h₁ ≤ 1`. -/
  kappa : 1 ≤ topKappa D
  kappa2 : 0 < topKappa2 D
  k2 : topKappa2 D * G ≤ 1 / 48
  h1 : topH1 D G ≤ 1
  /-- (F2) at every inner octave: `2 h₁ + 29 s κ₂ G ≤ G'_j/40`. -/
  comp : ∀ j ≤ 11, 2 * topH1 D G + 29 * sS * topKappa2 D * G ≤ sGj D G j / 40
  /-- (F3), the value of a checked start: `6.5 h₁ + 29 s κ₂ G ≤ 0.025 G'_j`. -/
  start : ∀ j ≤ 11, 6.5 * topH1 D G + 29 * sS * topKappa2 D * G ≤ 0.025 * sGj D G j
  /-- (e): the band of the last check is inside `κ₂ G/40`: `6.5 h₁ + G'_{12} ≤ κ₂ G/40`. -/
  answer : 6.5 * topH1 D G + sGj D G 12 ≤ topKappa2 D * G / 40
  /-- The level `λ' = λ_t + 1.2 G'_0` of the sub-leaders is above `Ψ(0)` and `Ψ(v)`. -/
  lam_zero : 16.4 * topKappa2 D * G < 1.2 * sGj D G 0
  lam_comp : 2 * topH1 D G + 29 * sS * topKappa2 D * G < 1.2 * sGj D G 0
  /-- and at most `f(x°) + κ₃ (G'_j/c_ψ)/20`. -/
  lam_band : ∀ j ≤ 11, 6.5 * topH1 D G + 1.2 * sGj D G 0 ≤ topKappa3 D * (sGj D G j / sC) / 20
  /-- `κ₃ G'_j/c_ψ ≤ 1/24`. -/
  k3 : ∀ j ≤ 11, topKappa3 D * (sGj D G j / sC) ≤ 1 / 24

lemma rpow_ten_le {D : ℕ} {e : ℝ} (he : 0 ≤ e) (n : ℕ) (hD : (10 : ℝ) ^ n ≤ D) :
    (10 : ℝ) ^ ((n : ℝ) * e) ≤ (D : ℝ) ^ e := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact Real.rpow_le_rpow (by positivity) hD he

theorem caseSNum {G : ℝ} (hD : (10 : ℝ) ^ 32 ≤ D) (hG : 0 < G)
    (hS : topKappa2 D * G < (D : ℝ) ^ (-(7 / 16 : ℝ))) : CaseSNum D G := by
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD
  have hD1 : (1 : ℝ) ≤ D := le_trans (by norm_num) hD
  -- the powers of `D`
  have e310 : (10 : ℝ) ^ (9 : ℝ) ≤ (D : ℝ) ^ (3 / 10 : ℝ) := by
    have h := rpow_ten_le (D := D) (e := 3 / 10) (by norm_num) 32 hD
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) h
    norm_num
  have e38 : (10 : ℝ) ^ (12 : ℝ) ≤ (D : ℝ) ^ (3 / 8 : ℝ) := by
    have h := rpow_ten_le (D := D) (e := 3 / 8) (by norm_num) 32 hD
    refine le_trans (le_of_eq ?_) h
    norm_num
  have e116 : (10 : ℝ) ^ (2 : ℝ) ≤ (D : ℝ) ^ (1 / 16 : ℝ) := by
    have h := rpow_ten_le (D := D) (e := 1 / 16) (by norm_num) 32 hD
    refine le_trans (le_of_eq ?_) h
    norm_num
  have t9 : (10 : ℝ) ^ (9 : ℝ) = 10 ^ 9 := by norm_num
  have t12 : (10 : ℝ) ^ (12 : ℝ) = 10 ^ 12 := by norm_num
  have t2 : (10 : ℝ) ^ (2 : ℝ) = 10 ^ 2 := by norm_num
  rw [t9] at e310
  rw [t12] at e38
  rw [t2] at e116
  -- `κ₂ = κ D^{3/10}`, `κ₃ κ₂ G < D^{-1/16}`
  have hκ : 1 ≤ topKappa D := by
    unfold topKappa
    exact Real.one_le_rpow hD1 (by norm_num)
  have hκ2 : topKappa2 D = topKappa D * (D : ℝ) ^ (3 / 10 : ℝ) := by
    unfold topKappa2 topKappa
    rw [← Real.rpow_add hD0]
    norm_num
  have hκ20 : 0 < topKappa2 D := by unfold topKappa2; positivity
  have hκ3 : topKappa3 D = (D : ℝ) ^ (3 / 8 : ℝ) := rfl
  have h716 : (D : ℝ) ^ (3 / 8 : ℝ) * (D : ℝ) ^ (-(7 / 16 : ℝ)) = 1 / (D : ℝ) ^ (1 / 16 : ℝ) := by
    rw [← Real.rpow_add hD0, one_div, ← Real.rpow_neg hD0.le]
    norm_num
  set x := topKappa2 D * G with hx
  have hx0 : 0 < x := mul_pos hκ20 hG
  have hD716 : (D : ℝ) ^ (-(7 / 16 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num)
  -- `κ₃ x ≤ 1/100`
  have hk3x : topKappa3 D * x ≤ 1 / 100 := by
    have h1 : topKappa3 D * x ≤ (D : ℝ) ^ (3 / 8 : ℝ) * (D : ℝ) ^ (-(7 / 16 : ℝ)) := by
      rw [hκ3]
      exact mul_le_mul_of_nonneg_left hS.le (by positivity)
    rw [h716] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- `κ₃ ≥ 10^{12}` and `x ≤ 10^{-14}`
  have hx1 : x ≤ 1 / 10 ^ 14 := by
    have h := mul_le_mul_of_nonneg_right e38 hx0.le
    rw [← hκ3] at h
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  -- `h₁ = κ G/80 ≤ x/(80·10^9)`
  have hh1 : topH1 D G ≤ x / (80 * 10 ^ 9) := by
    unfold topH1
    have hκG : topKappa D * G * 10 ^ 9 ≤ x := by
      rw [hx, hκ2]
      have := mul_le_mul_of_nonneg_left e310 (by positivity : (0 : ℝ) ≤ topKappa D * G)
      nlinarith
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have hh10 : 0 ≤ topH1 D G := topH1_nonneg hG
  obtain ⟨hc1, hc2⟩ := sC_bounds
  have hGj : ∀ j ≤ 11, 29 * x / 2 ^ 11 ≤ sGj D G j := by
    intro j hj
    unfold sGj
    rw [hx, mul_assoc]
    have : (2 : ℝ) ^ j ≤ 2 ^ 11 := pow_le_pow_right₀ (by norm_num) hj
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) this
  have hGj1 : ∀ j, sGj D G j ≤ 29 * x := by
    intro j
    unfold sGj
    rw [hx, mul_assoc]
    exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hG0 : sGj D G 0 = 29 * x := by unfold sGj; rw [hx]; ring
  have hG12 : sGj D G 12 = 29 * x / 2 ^ 12 := by unfold sGj; rw [hx]; ring
  have hsS : 29 * sS * topKappa2 D * G = 29 * x / (80 * 2 ^ 11) := by unfold sS; rw [hx]; ring
  refine ⟨hκ, hκ20, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · intro j hj
    have := hGj j hj
    rw [hsS]
    linarith
  · intro j hj
    have := hGj j hj
    rw [hsS]
    linarith
  · rw [hG12]
    linarith
  · rw [hG0]
    linarith
  · rw [hG0, hsS]
    linarith
  · intro j hj
    have h1 := hGj j hj
    have h2 : 29 * x / 2 ^ 11 / sC ≤ sGj D G j / sC := div_le_div_of_nonneg_right h1 (by linarith)
    have h3 : 29 * x / 2 ^ 11 / 11 ≤ 29 * x / 2 ^ 11 / sC :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hc2
    have h4 : (10 : ℝ) ^ 12 * (29 * x / 2 ^ 11 / 11) ≤ topKappa3 D * (sGj D G j / sC) :=
      mul_le_mul e38 (h3.trans h2) (by positivity) (by rw [hκ3]; positivity)
    rw [hG0]
    linarith
  · intro j hj
    have h1 := hGj1 j
    have h2 : sGj D G j / sC ≤ 29 * x / 10 :=
      (div_le_div_of_nonneg_right h1 (by linarith)).trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hc1)
    have h3 := mul_le_mul_of_nonneg_left h2 (by rw [hκ3]; positivity : (0 : ℝ) ≤ topKappa3 D)
    have h4 : topKappa3 D * (29 * x / 10) = 2.9 * (topKappa3 D * x) := by ring
    linarith

end BcoDim.Oct30.Count
