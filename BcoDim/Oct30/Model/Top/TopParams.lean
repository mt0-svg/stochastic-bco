/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.TopHyp
public import BcoDim.Oct30.Model.Top.RegAnchor
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The parameters of the top octave

The middle range of Theorem 1.1 (Theorem 2.12 of the paper): dimension `D`, accuracy `G` with
`exp(-D^{c₁}) ≤ G < D^{-7/15}`, `ℓ = log(2D/G)`, `κ = D^{1/15}`, `κ₂ = D^{11/30}`, link 1 at the level
`h₁ = κ G/80` (`topH1`) and Lemma 4.8 of the paper at `h₂ = 5 κ₂ G/(2 c_E)` (`topH2`).

* At a level `0 < h ≤ 1` of the anchor, `L = log(2d/h)`: the horizon `n = ⌈C_hor d³ L⁸/h²⌉` satisfies
  `C_hor d³ L⁸/h² ≤ n ≤ 2 C_hor d³ L⁸/h²` (`horizon_ge`, `horizon_le`), `1 ≤ L_P ≤ A_k L` with
  `A_k = m (2 log max(1, 4 C_hor) + 14)` (`kAh`, `LP_le`), and the depth `D₁ = (2 F_max)^{1/2}` satisfies
  `d ≤ D₁ ≤ 2 C_F d (A_k L)³` (`le_D1`, `D1_le`).
* At the top: `G/80 ≤ h₁ ≤ 1/80`, `G/5 ≤ h₂`, `log(2D/h₁) ≤ 8 ℓ`, `log(2D/h₂) ≤ 4 ℓ`, `κ₂/κ = D^{3/10}`.
* The parameters `topP` of the octave: `n = D`, `G`, `s = 1/κ`, `D = D₁` (`topD1`), the padding `R = R₀` (`topR0`),
  `C₀` and `M` at their least admissible values (`topC0`, `topM`), `B₀ = ⌈D^{3/4}⌉`, `C_L = √2`, `C_pad = 1130`.
  `R₀` is written so that the padding condition (F4) holds by the width bound (1c) of link 1 at the level
  `λ_t + 2 κ₂ G` (Model/Top/TopFrame.lean), and `R₀ ≥ D^{4/5}`.
-/

open Real

namespace BcoDim.Oct30.TopOct

open BcoDim.Oct30.Anchor BcoDim.Oct30.Count

/-! ### The anchor at a level `h` -/

/-- `A_k = m (2 log max(1, 4 C_hor) + 14)`, the constant of `L_P ≤ A_k log(2d/h)` at the horizon. -/
noncomputable def kAh (k : LGConst) : ℝ := k.m * (2 * log (max 1 (4 * k.Chor)) + 14)

section Level

variable {k : LGConst}

/-- `C_hor > 0` under the horizon condition. -/
lemma chor_pos (hH : k.HorizonOK) : 0 < k.Chor := by
  have h2 := (hH 1 le_rfl 1 one_pos le_rfl).1
  by_contra hneg
  rw [not_lt] at hneg
  have hx : k.Chor * ((1 : ℕ) : ℝ) ^ 3 * log (2 * ((1 : ℕ) : ℝ) / 1) ^ 8 / 1 ^ 2 ≤ 0 := by
    have : 0 ≤ log (2 * ((1 : ℕ) : ℝ) / 1) ^ 8 := by positivity
    push_cast
    nlinarith
  have h0 : anchorHorizon k 1 1 = 0 := Nat.ceil_eq_zero.2 hx
  omega

variable {d : ℕ} {h : ℝ}

lemma two_le_ratio (hd : 1 ≤ d) (hh0 : 0 < h) (hh1 : h ≤ 1) : 2 ≤ 2 * (d : ℝ) / h := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [le_div_iff₀ hh0]
  nlinarith

lemma log_two_le_logRatio (hd : 1 ≤ d) (hh0 : 0 < h) (hh1 : h ≤ 1) : log 2 ≤ log (2 * d / h) :=
  Real.log_le_log (by norm_num) (two_le_ratio hd hh0 hh1)

lemma half_le_logRatio (hd : 1 ≤ d) (hh0 : 0 < h) (hh1 : h ≤ 1) : 1 / 2 ≤ log (2 * d / h) := by
  have := log_two_le_logRatio hd hh0 hh1
  have := Real.log_two_gt_d9
  linarith

lemma horizon_ge (k : LGConst) (d : ℕ) (h : ℝ) :
    k.Chor * (d : ℝ) ^ 3 * log (2 * d / h) ^ 8 / h ^ 2 ≤ anchorHorizon k d h :=
  Nat.le_ceil _

/-- `n ≤ 2 C_hor d³ L⁸/h²`: `n ≥ 2` forces the number under the ceiling above `1`. -/
lemma horizon_le (hH : k.HorizonOK) (hd : 1 ≤ d) (hh0 : 0 < h) (hh1 : h ≤ 1) :
    (anchorHorizon k d h : ℝ) ≤ 2 * (k.Chor * (d : ℝ) ^ 3 * log (2 * d / h) ^ 8 / h ^ 2) := by
  set Y := k.Chor * (d : ℝ) ^ 3 * log (2 * d / h) ^ 8 / h ^ 2 with hY
  have h2 : 2 ≤ anchorHorizon k d h := (hH d hd h hh0 hh1).1
  have hY1 : 1 < Y := by
    by_contra hle
    rw [not_lt] at hle
    have : anchorHorizon k d h ≤ 1 := by
      show ⌈Y⌉₊ ≤ 1
      exact Nat.ceil_le.2 (by rw [Nat.cast_one]; exact hle)
    omega
  have hc : (anchorHorizon k d h : ℝ) < Y + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

/-- `1 ≤ L_P ≤ A_k log(2d/h)` at the horizon. -/
lemma LP_le (hk : k.Valid) (hH : k.HorizonOK) (hd : 1 ≤ d) (hh0 : 0 < h) (hh1 : h ≤ 1) :
    1 ≤ (anchorPar k d (anchorHorizon k d h)).LP ∧
      (anchorPar k d (anchorHorizon k d h)).LP ≤ kAh k * log (2 * d / h) := by
  set T := anchorHorizon k d h with hT
  have hT2 : 2 ≤ T := (hH d hd h hh0 hh1).1
  obtain ⟨hL1, hL2⟩ := Alone.anchorPar_LP_bounds hk hd hT2
  refine ⟨hL1, hL2.trans ?_⟩
  set x := 2 * (d : ℝ) / h with hx
  set L := log (2 * (d : ℝ) / h) with hL
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx2 : 2 ≤ x := two_le_ratio hd hh0 hh1
  have hx0 : 0 < x := by linarith
  have hLx : L ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hL12 : 1 / 2 ≤ L := half_le_logRatio hd hh0 hh1
  have hdx : (d : ℝ) ≤ x := by
    rw [hx, le_div_iff₀ hh0]
    nlinarith
  have hhx : 1 / h ≤ x := by
    rw [hx, div_le_div_iff_of_pos_right hh0]
    linarith
  have hC := chor_pos hH
  set K := max 1 (4 * k.Chor) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hTle := horizon_le hH hd hh0 hh1
  rw [← hT] at hTle
  have hm : (0 : ℝ) ≤ k.m := Nat.cast_nonneg _
  -- `2 d T ≤ K x^14`
  have hbound : 2 * (d : ℝ) * T ≤ K * x ^ 14 := by
    have h1 : 2 * (d : ℝ) * T ≤ 4 * k.Chor * ((d : ℝ) ^ 4 * L ^ 8 * (1 / h) ^ 2) := by
      have e : 2 * (d : ℝ) * (2 * (k.Chor * (d : ℝ) ^ 3 * L ^ 8 / h ^ 2)) =
          4 * k.Chor * ((d : ℝ) ^ 4 * L ^ 8 * (1 / h) ^ 2) := by
        field_simp
        ring
      calc 2 * (d : ℝ) * T ≤ 2 * (d : ℝ) * (2 * (k.Chor * (d : ℝ) ^ 3 * L ^ 8 / h ^ 2)) := by gcongr
        _ = _ := e
    have h2 : (d : ℝ) ^ 4 * L ^ 8 * (1 / h) ^ 2 ≤ x ^ 4 * x ^ 8 * x ^ 2 := by
      have h0h : 0 ≤ 1 / h := by positivity
      gcongr
    have h3 : 4 * k.Chor ≤ K := le_max_right _ _
    calc 2 * (d : ℝ) * T ≤ 4 * k.Chor * ((d : ℝ) ^ 4 * L ^ 8 * (1 / h) ^ 2) := h1
      _ ≤ K * (x ^ 4 * x ^ 8 * x ^ 2) := by
          apply mul_le_mul h3 h2 (by positivity) (by linarith)
      _ = K * x ^ 14 := by ring
  have hT0 : (0 : ℝ) < T := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT2
    linarith
  have hlog : log (2 * (d : ℝ) * T) ≤ log K + 14 * L := by
    calc log (2 * (d : ℝ) * T) ≤ log (K * x ^ 14) := Real.log_le_log (by positivity) hbound
      _ = log K + 14 * L := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          push_cast
          ring
  have hlK : 0 ≤ log K := Real.log_nonneg hK1
  have hlK2 : log K ≤ 2 * log K * L := by nlinarith
  unfold kAh
  calc (k.m : ℝ) * log (2 * d * T) ≤ k.m * (log K + 14 * L) := mul_le_mul_of_nonneg_left hlog hm
    _ ≤ k.m * (2 * log K * L + 14 * L) := by gcongr
    _ = k.m * (2 * log K + 14) * L := by ring

lemma kAh_nonneg (k : LGConst) : 0 ≤ kAh k := by
  unfold kAh
  have : 0 ≤ log (max 1 (4 * k.Chor)) := Real.log_nonneg (le_max_left _ _)
  positivity


lemma D1_sq_eq (k : LGConst) (d n : ℕ) (hF : 0 ≤ (anchorPar k d n).Fmax) :
    (anchorPar k d n).D1 ^ 2 = 2 * (k.CF * (d : ℝ) ^ 2 * (anchorPar k d n).LP ^ 3) := by
  show √(2 * (anchorPar k d n).Fmax) ^ 2 = _
  rw [Real.sq_sqrt (by positivity)]
  rfl

/-- `d ≤ D₁` and `D₁ ≤ 2 C_F d (A_k L)³` at the horizon. -/
lemma D1_bounds (hk : k.Valid) (hH : k.HorizonOK) (hd : 1 ≤ d) (hh0 : 0 < h) (hh1 : h ≤ 1) :
    (d : ℝ) ≤ (anchorPar k d (anchorHorizon k d h)).D1 ∧
      (anchorPar k d (anchorHorizon k d h)).D1 ≤ 2 * k.CF * d * (kAh k * log (2 * d / h)) ^ 3 := by
  set n := anchorHorizon k d h
  obtain ⟨hL1, hL2⟩ := LP_le hk hH hd hh0 hh1
  set LP := (anchorPar k d n).LP with hLP
  have hCF : 1 ≤ k.CF := hk.pos.2.2
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hF : 0 ≤ (anchorPar k d n).Fmax := by
    show 0 ≤ k.CF * (d : ℝ) ^ 2 * LP ^ 3
    have : 0 ≤ LP := by linarith
    positivity
  have hsq := D1_sq_eq k d n hF
  have hD10 : 0 ≤ (anchorPar k d n).D1 := Real.sqrt_nonneg _
  have hL3 : 1 ≤ LP ^ 3 := one_le_pow₀ hL1
  have hdD : (d : ℝ) ≤ (anchorPar k d n).D1 := by
    refine (pow_le_pow_iff_left₀ (by linarith) hD10 two_ne_zero).1 ?_
    rw [hsq, ← hLP]
    have : (d : ℝ) ^ 2 * 1 ≤ k.CF * (d : ℝ) ^ 2 * LP ^ 3 := by
      have h1 : (d : ℝ) ^ 2 ≤ k.CF * (d : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) hCF
      calc (d : ℝ) ^ 2 * 1 = (d : ℝ) ^ 2 := mul_one _
        _ ≤ k.CF * (d : ℝ) ^ 2 := h1
        _ ≤ k.CF * (d : ℝ) ^ 2 * LP ^ 3 := le_mul_of_one_le_right (by positivity) hL3
    nlinarith [sq_nonneg (d : ℝ)]
  refine ⟨hdD, ?_⟩
  have hD1pos : 0 < (anchorPar k d n).D1 := lt_of_lt_of_le (by linarith) hdD
  have hL3' : LP ^ 3 ≤ (kAh k * log (2 * d / h)) ^ 3 := pow_le_pow_left₀ (by linarith) hL2 3
  have key : (anchorPar k d n).D1 * d ≤ (anchorPar k d n).D1 ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hdD hD10
  rw [hsq] at key
  have h2 : (anchorPar k d n).D1 * d ≤ 2 * k.CF * d * (kAh k * log (2 * d / h)) ^ 3 * d := by
    calc (anchorPar k d n).D1 * d ≤ 2 * (k.CF * (d : ℝ) ^ 2 * LP ^ 3) := key
      _ ≤ 2 * (k.CF * (d : ℝ) ^ 2 * (kAh k * log (2 * d / h)) ^ 3) := by gcongr
      _ = 2 * k.CF * d * (kAh k * log (2 * d / h)) ^ 3 * d := by ring
  exact le_of_mul_le_mul_right h2 (by linarith)

end Level

/-! ### The levels of the top -/

section Top

variable {D : ℕ} {G : ℝ}

lemma one_le_topKappa (hD : 1 ≤ D) : 1 ≤ topKappa D :=
  Real.one_le_rpow (by exact_mod_cast hD) (by norm_num)

lemma one_le_topKappa2 (hD : 1 ≤ D) : 1 ≤ topKappa2 D :=
  Real.one_le_rpow (by exact_mod_cast hD) (by norm_num)

/-- `κ₂ = κ D^{3/10}`. -/
lemma topKappa2_eq (hD : 1 ≤ D) : topKappa2 D = topKappa D * (D : ℝ) ^ (3 / 10 : ℝ) := by
  have hD0 : (0 : ℝ) < D := by have : (1 : ℝ) ≤ D := by exact_mod_cast hD
                               linarith
  unfold topKappa2 topKappa
  rw [← Real.rpow_add hD0]
  norm_num

lemma frameCE_bounds' : 10.6 ≤ frameCE ∧ frameCE ≤ 10.61 := by
  have h1 : (1.414 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √(2 : ℝ) < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold frameCE
  constructor <;> nlinarith

/-- `κ G ≤ 1` and `κ₂ G ≤ 1` in the range `G < D^{-7/15}`. -/
lemma kappa_G_le (hD : 1 ≤ D) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) :
    topKappa D * G ≤ 1 ∧ topKappa2 D * G ≤ 1 := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have e1 : topKappa D * (D : ℝ) ^ (-(7 / 15 : ℝ)) = (D : ℝ) ^ (-(2 / 5 : ℝ)) := by
    unfold topKappa; rw [← Real.rpow_add hD0]; norm_num
  have e2 : topKappa2 D * (D : ℝ) ^ (-(7 / 15 : ℝ)) = (D : ℝ) ^ (-(1 / 10 : ℝ)) := by
    unfold topKappa2; rw [← Real.rpow_add hD0]; norm_num
  have l1 : (D : ℝ) ^ (-(2 / 5 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num)
  have l2 : (D : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num)
  have k1 : 0 ≤ topKappa D := by unfold topKappa; positivity
  have k2 : 0 ≤ topKappa2 D := by unfold topKappa2; positivity
  constructor
  · calc topKappa D * G ≤ topKappa D * (D : ℝ) ^ (-(7 / 15 : ℝ)) := mul_le_mul_of_nonneg_left hGD.le k1
      _ ≤ 1 := by rw [e1]; exact l1
  · calc topKappa2 D * G ≤ topKappa2 D * (D : ℝ) ^ (-(7 / 15 : ℝ)) := mul_le_mul_of_nonneg_left hGD.le k2
      _ ≤ 1 := by rw [e2]; exact l2

lemma topH1_pos (hD : 1 ≤ D) (hG : 0 < G) : 0 < topH1 D G := by
  unfold topH1
  have := one_le_topKappa hD
  positivity

/-- `G/80 ≤ h₁ ≤ 1/80`. -/
lemma topH1_bounds (hD : 1 ≤ D) (hG : 0 < G) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) :
    G / 80 ≤ topH1 D G ∧ topH1 D G ≤ 1 / 80 := by
  have hk := one_le_topKappa hD
  have h1 := (kappa_G_le hD hGD).1
  unfold topH1
  constructor
  · have : G ≤ topKappa D * G := le_mul_of_one_le_left hG.le hk
    linarith
  · linarith

lemma topH2_pos (hD : 1 ≤ D) (hG : 0 < G) : 0 < topH2 D G := by
  unfold topH2
  have := one_le_topKappa2 hD
  have := frameCE_bounds'.1
  have : 0 < frameCE := by linarith
  positivity

/-- `G/5 ≤ h₂`. -/
lemma topH2_ge (hD : 1 ≤ D) (hG : 0 < G) : G / 5 ≤ topH2 D G := by
  have hk := one_le_topKappa2 hD
  obtain ⟨hc1, hc2⟩ := frameCE_bounds'
  unfold topH2
  rw [le_div_iff₀ (by linarith)]
  have : G ≤ topKappa2 D * G := le_mul_of_one_le_left hG.le hk
  nlinarith

/-- `log(2D/h) ≤ log K + ℓ` for a level `h ≥ G/K`. -/
lemma logRatio_le (hD : 1 ≤ D) (hG : 0 < G) {h K : ℝ} (hK : 0 < K) (hh : G / K ≤ h) :
    log (2 * D / h) ≤ log K + log (2 * D / G) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  rw [← Real.log_mul hK.ne' (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  rw [div_le_iff₀ hh0]
  have e : K * (2 * D / G) * (G / K) = 2 * D := by field_simp
  calc 2 * (D : ℝ) = K * (2 * D / G) * (G / K) := e.symm
    _ ≤ K * (2 * D / G) * h := mul_le_mul_of_nonneg_left hh (by positivity)

/-- `log(2D/h₁) ≤ 8 ℓ`. -/
lemma logH1_le (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) :
    log (2 * D / topH1 D G) ≤ 8 * log (2 * D / G) := by
  have h1 := logRatio_le hD hG (K := 80) (by norm_num) (topH1_bounds hD hG hGD).1
  have hl := log_two_le_logRatio hD hG hG1
  have h80 : log 80 ≤ 7 * log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  linarith

/-- `log(2D/h₂) ≤ 4 ℓ`. -/
lemma logH2_le (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) :
    log (2 * D / topH2 D G) ≤ 4 * log (2 * D / G) := by
  have h1 := logRatio_le hD hG (K := 5) (by norm_num) (topH2_ge hD hG)
  have hl := log_two_le_logRatio hD hG hG1
  have h5 : log 5 ≤ 3 * log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  linarith

end Top

/-! ### The parameters of the top octave -/

/-- The padding constant `C_pad = 1130 ≥ 160 √5 π`. -/
noncomputable def topCpad : ℝ := 1130

lemma topCpad_ge : 160 * √5 * π ≤ topCpad := by
  have h5 : √(5 : ℝ) ≤ 2.2361 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hpi := Real.pi_lt_d2
  unfold topCpad
  have : 0 ≤ √(5 : ℝ) := Real.sqrt_nonneg _
  nlinarith

/-- `log(2D/h₁)`. -/
noncomputable def topL1 (D : ℕ) (G : ℝ) : ℝ := log (2 * D / topH1 D G)

/-- The padding `R₀ = C_pad (3 C⁺ log^a(2D/h₁) (7.5 + 160 D^{3/10}) D + 3.2 D₁)/(5 D^{1/2}) + D^{4/5}`. -/
noncomputable def topR0 (k : LGConst) (C : ℝ) (a : ℕ) (D : ℕ) (G : ℝ) : ℝ :=
  topCpad * (3 * (max C 0 * topL1 D G ^ a * (7.5 + 160 * (D : ℝ) ^ (3 / 10 : ℝ)) * D) + 3.2 * topD1 k D G) /
      (5 * √(D : ℝ)) + (D : ℝ) ^ (4 / 5 : ℝ)

/-- The temperature constant at its least admissible value, `max(25, 25 log(250 C_L R/(G √n)))`. -/
noncomputable def topC0 (CL R G : ℝ) (n : ℕ) : ℝ := max 25 (25 * log (250 * CL * R / (G * √(n : ℝ))))

/-- The relaxation times at their least admissible value, `max(6, ⌈log(4·10⁴ r)⌉)`. -/
noncomputable def topM (r : ℝ) : ℕ := max 6 ⌈log (40000 * r)⌉₊

/-- The parameters of the top octave. -/
noncomputable def topP (k : LGConst) (C : ℝ) (a : ℕ) (D : ℕ) (G : ℝ) : OctParams where
  n := D
  G := G
  s := 1 / topKappa D
  D := topD1 k D G
  R := topR0 k C a D G
  C0 := topC0 √2 (topR0 k C a D G) G D
  M := topM (topD1 k D G / topR0 k C a D G)
  B0 := ⌈(D : ℝ) ^ (3 / 4 : ℝ)⌉₊
  CL := √2
  Cpad := topCpad

section P

variable {k : LGConst} {C : ℝ} {a : ℕ} {D : ℕ} {G : ℝ}

lemma topC0_ge (CL R G : ℝ) (n : ℕ) : 25 ≤ topC0 CL R G n := le_max_left _ _

lemma topC0_ge' (CL R G : ℝ) (n : ℕ) : 25 * log (250 * CL * R / (G * √(n : ℝ))) ≤ topC0 CL R G n :=
  le_max_right _ _

lemma topM_ge (r : ℝ) : 6 ≤ topM r := le_max_left _ _

lemma topM_ge' (r : ℝ) : log (40000 * r) ≤ topM r := by
  unfold topM
  calc log (40000 * r) ≤ ⌈log (40000 * r)⌉₊ := Nat.le_ceil _
    _ ≤ ((max 6 ⌈log (40000 * r)⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _

lemma topP_tau0_pos (hG : 0 < G) : 0 < (topP k C a D G).τ0 := by
  show 0 < G / 40
  positivity

lemma topL1_nonneg (hD : 1 ≤ D) (hG : 0 < G) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) : 0 ≤ topL1 D G := by
  obtain ⟨-, h2⟩ := topH1_bounds hD hG hGD
  have h0 := topH1_pos hD hG
  have := log_two_le_logRatio hD h0 (by linarith)
  have := Real.log_two_gt_d9
  unfold topL1
  linarith

/-- `D^{4/5} ≤ R₀`. -/
lemma rpow_le_topR0 (hk : k.Valid) (hD : 1 ≤ D) (hG : 0 < G) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) :
    (D : ℝ) ^ (4 / 5 : ℝ) ≤ topR0 k C a D G := by
  have hL := topL1_nonneg hD hG hGD
  have hD1 := (topD1_pos hk hD G).le
  unfold topR0
  have : 0 ≤ topCpad * (3 * (max C 0 * topL1 D G ^ a * (7.5 + 160 * (D : ℝ) ^ (3 / 10 : ℝ)) * D) +
      3.2 * topD1 k D G) / (5 * √(D : ℝ)) := by
    unfold topCpad
    have := le_max_right C 0
    positivity
  linarith

lemma topR0_pos (hk : k.Valid) (hD : 1 ≤ D) (hG : 0 < G) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) :
    0 < topR0 k C a D G :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast hD) _) (rpow_le_topR0 hk hD hG hGD)

end P

end BcoDim.Oct30.TopOct
