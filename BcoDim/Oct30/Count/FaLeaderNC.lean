/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.FaLeaderN
public import BcoDim.Oct30.Model.Near.Online

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case N: the numbers

Case N of Lemma 7.7 of the paper, `κ₂ G ≥ D^{-7/16}`, with the black box `B` the online
near policy (`exists_machine_nearN`, first `T` plays at most
`1710 (D² T³)^{1/4} log(2DT)`). Write `a = κ₂ G`, `u = log(2D/G)`, `L = log(2D/(δ_L G))`. The numbers:

* the horizon `T = max(2, ⌈K⁴ D² Λ⁴/a⁴⌉)`, `K = 1710 · 1200`, `Λ = 100 u + 100`, so that `log(2DT) ≤ Λ` and the mean
  regret of `B` over `T` plays is at most `ε = a/1200` (`near_ok`, `log_nT_le`);
* `R = ⌈log(2/δ_L)⌉` repetitions and `n₀ = ⌈8 log(12R/δ_L)/a²⌉` reads of the test, so that
  `4^{-R} + 6 R exp(-n₀ a²/8) ≤ δ_L` (`fail_le`);
* from `D ≥ 21^{10}` and `G < D^{-7/15}`, the numbers `NNum` of Count/FaLeaderN.lean (`nNum_of_large`).

Then the conclusions of Lemma 7.7 of the paper on Case N, with the bill
`C_o D^{23/8} L⁵/(κ₂ G)` (the price `D²/a³` of the black box is at most `D^{23/8}/a` exactly when `a² ≥ D^{-7/8}`) and
the length `C_b D⁵ L⁵/G²`. `faLeader_caseN3`: the same under every noise of the class N3, with the online near
policy under the class (`exists_machine_nearN`) and `nOracle_thresholdN`, `nOracle_ecostN`.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open Anchor

/-! ### The horizon -/

/-- `K = 1710 · 1200`. -/
noncomputable def nK : ℝ := 2052000

lemma one_le_nK : 1 ≤ nK := by unfold nK; norm_num

/-- The horizon of Case N, `max(2, ⌈K⁴ D² Λ⁴/a⁴⌉)`. -/
noncomputable def nT (D : ℕ) (a Λ : ℝ) : ℕ := max 2 ⌈nK ^ 4 * (D : ℝ) ^ 2 * Λ ^ 4 / a ^ 4⌉₊

variable {D : ℕ} {a Λ : ℝ}

lemma two_le_nT : 2 ≤ nT D a Λ := le_max_left _ _

lemma nT_ge : nK ^ 4 * (D : ℝ) ^ 2 * Λ ^ 4 / a ^ 4 ≤ nT D a Λ := by
  have h : ⌈nK ^ 4 * (D : ℝ) ^ 2 * Λ ^ 4 / a ^ 4⌉₊ ≤ nT D a Λ := le_max_right _ _
  exact (Nat.le_ceil _).trans (by exact_mod_cast h)

lemma nT_le (h : 0 ≤ nK ^ 4 * (D : ℝ) ^ 2 * Λ ^ 4 / a ^ 4) :
    (nT D a Λ : ℝ) ≤ nK ^ 4 * (D : ℝ) ^ 2 * Λ ^ 4 / a ^ 4 + 2 := by
  unfold nT
  rw [Nat.cast_max]
  refine max_le (by push_cast; linarith) ?_
  have := Nat.ceil_lt_add_one h
  linarith

/-- The online near policy has mean regret at most `a/1200` over `T` plays once `log(2DT) ≤ Λ`. -/
lemma near_ok (hD : 1 ≤ D) (ha : 0 < a) (hlog : log (2 * D * nT D a Λ) ≤ Λ) :
    ENNReal.ofReal (1710 * √(√((D : ℝ) ^ 2 * (nT D a Λ : ℝ) ^ 3)) * log (2 * D * nT D a Λ)) ≤
      ENNReal.ofReal (a / 1200 * nT D a Λ) := by
  apply ENNReal.ofReal_le_ofReal
  have hge := nT_ge (D := D) (a := a) (Λ := Λ)
  set T : ℝ := (nT D a Λ : ℝ) with hT
  have hT2 : (2 : ℝ) ≤ T := by rw [hT]; exact_mod_cast two_le_nT
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hL0 : 0 ≤ log (2 * D * T) := Real.log_nonneg (by nlinarith)
  have hΛ0 : 0 ≤ Λ := hL0.trans hlog
  have hs : √(√((D : ℝ) ^ 2 * T ^ 3)) ^ 4 = (D : ℝ) ^ 2 * T ^ 3 := by
    have h0 : 0 ≤ (D : ℝ) ^ 2 * T ^ 3 := by positivity
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt h0]
  have hK : nK ^ 4 * (D : ℝ) ^ 2 * Λ ^ 4 ≤ a ^ 4 * T := by
    rw [div_le_iff₀ (by positivity)] at hge
    linarith
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (4 : ℕ) ≠ 0), mul_pow, mul_pow, hs]
  calc (1710 : ℝ) ^ 4 * ((D : ℝ) ^ 2 * T ^ 3) * log (2 * D * T) ^ 4
      ≤ (1710 : ℝ) ^ 4 * ((D : ℝ) ^ 2 * T ^ 3) * Λ ^ 4 := by gcongr
    _ = (nK ^ 4 * (D : ℝ) ^ 2 * Λ ^ 4) * T ^ 3 / 1200 ^ 4 := by unfold nK; ring
    _ ≤ (a ^ 4 * T) * T ^ 3 / 1200 ^ 4 := by gcongr
    _ = (a / 1200 * T) ^ 4 := by ring

/-- `log(2DT) ≤ Λ` at `Λ = 100 log(2D/G) + 100`, when `1 ≤ a² q` and `q ≤ D`. -/
lemma log_nT_le (hD : 1 ≤ D) {G q : ℝ} (ha : 0 < a) (hG : 0 < G) (hG1 : G ≤ 1) (hqD : q ≤ D)
    (haq : 1 ≤ a ^ 2 * q) :
    log (2 * D * nT D a (100 * log (2 * D / G) + 100)) ≤ 100 * log (2 * D / G) + 100 := by
  set Y := 2 * (D : ℝ) / G with hY
  set Λ' := 100 * log Y + 100 with hΛ'
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hY0 : 0 < Y := by positivity
  have hDY : (D : ℝ) ≤ Y := by
    rw [hY, le_div_iff₀ hG]
    nlinarith
  have hY1 : 1 ≤ Y := hD1.trans hDY
  have hu : 0 ≤ log Y := Real.log_nonneg hY1
  have hΛ1 : 1 ≤ Λ' := by linarith
  have hΛY : Λ' ≤ 100 * Y := by
    have h := Real.add_one_le_exp (log Y)
    rw [Real.exp_log hY0] at h
    linarith
  have hq0 : 0 < q := by
    by_contra hq
    have : a ^ 2 * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hq)
    linarith
  have ha4 : 1 / a ^ 4 ≤ q ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hT := nT_le (D := D) (a := a) (Λ := Λ') (by positivity)
  have hK1 := one_le_nK
  have hT3 : (nT D a Λ' : ℝ) ≤ 3 * nK ^ 4 * (D : ℝ) ^ 4 * Λ' ^ 4 := by
    have h1 : nK ^ 4 * (D : ℝ) ^ 2 * Λ' ^ 4 / a ^ 4 ≤ nK ^ 4 * (D : ℝ) ^ 2 * Λ' ^ 4 * (D : ℝ) ^ 2 := by
      rw [div_eq_mul_one_div]
      have hq2 : q ^ 2 ≤ (D : ℝ) ^ 2 := pow_le_pow_left₀ hq0.le hqD 2
      gcongr
      exact ha4.trans hq2
    have h2 : 1 ≤ nK ^ 4 * (D : ℝ) ^ 4 * Λ' ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) (one_le_pow₀ hD1))
        (one_le_pow₀ hΛ1)
    nlinarith
  have hexp100 : 6 * nK ^ 4 * 100 ^ 4 ≤ Real.exp 100 := by
    have h1 : Real.exp 100 = Real.exp 1 ^ 100 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have h2 : (27 / 10 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    rw [h1]
    calc 6 * nK ^ 4 * 100 ^ 4 ≤ (27 / 10 : ℝ) ^ 100 := by unfold nK; norm_num
      _ ≤ Real.exp 1 ^ 100 := pow_le_pow_left₀ (by norm_num) h2 100
  have hexpΛ : Real.exp Λ' = Y ^ 100 * Real.exp 100 := by
    rw [hΛ', Real.exp_add, show (100 : ℝ) * log Y = ((100 : ℕ) : ℝ) * log Y by norm_num, Real.exp_natCast_mul,
      Real.exp_log hY0]
  have hbound : 2 * (D : ℝ) * nT D a Λ' ≤ Real.exp Λ' := by
    calc 2 * (D : ℝ) * nT D a Λ' ≤ 2 * Y * (3 * nK ^ 4 * Y ^ 4 * (100 * Y) ^ 4) := by
          have hD4 : (D : ℝ) ^ 4 ≤ Y ^ 4 := pow_le_pow_left₀ (by positivity) hDY 4
          have hΛ4 : Λ' ^ 4 ≤ (100 * Y) ^ 4 := pow_le_pow_left₀ (by positivity) hΛY 4
          have h3 : 3 * nK ^ 4 * (D : ℝ) ^ 4 * Λ' ^ 4 ≤ 3 * nK ^ 4 * Y ^ 4 * (100 * Y) ^ 4 := by gcongr
          have h4 : (nT D a Λ' : ℝ) ≤ 3 * nK ^ 4 * Y ^ 4 * (100 * Y) ^ 4 := hT3.trans h3
          exact mul_le_mul (mul_le_mul_of_nonneg_left hDY (by norm_num)) h4 (Nat.cast_nonneg _) (by positivity)
      _ = 6 * nK ^ 4 * 100 ^ 4 * Y ^ 9 := by ring
      _ ≤ Real.exp 100 * Y ^ 100 :=
          mul_le_mul hexp100 (pow_le_pow_right₀ hY1 (by norm_num)) (by positivity) (by positivity)
      _ = Real.exp Λ' := by rw [hexpΛ]; ring
  have hpos : 0 < 2 * (D : ℝ) * nT D a Λ' := by
    have : (0 : ℝ) < nT D a Λ' := by exact_mod_cast (lt_of_lt_of_le (by norm_num) (two_le_nT (D := D)))
    positivity
  exact (Real.log_le_log hpos hbound).trans (le_of_eq (Real.log_exp Λ'))

/-! ### Repetitions and the test -/

/-- `R = ⌈log(2/δ_L)⌉` repetitions. -/
noncomputable def nRep (δL : ℝ) : ℕ := ⌈log (2 / δL)⌉₊

/-- `n₀ = ⌈8 log(12 R/δ_L)/a²⌉` reads of the test. -/
noncomputable def nReads (a δL : ℝ) : ℕ := ⌈8 * log (12 * nRep δL / δL) / a ^ 2⌉₊

variable {δL : ℝ}

lemma one_le_nRep (h0 : 0 < δL) (h1 : δL < 1) : 1 ≤ nRep δL := by
  have h : 0 < log (2 / δL) := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 h))

lemma nRep_le (h0 : 0 < δL) (h1 : δL < 1) : (nRep δL : ℝ) ≤ log (2 / δL) + 1 :=
  (Nat.ceil_lt_add_one (Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith))).le

lemma quarter_pow_le (h0 : 0 < δL) (h1 : δL < 1) : (1 / 4 : ℝ) ^ nRep δL ≤ δL / 2 := by
  have h4 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    have := Real.exp_one_lt_d9
    exact inv_anti₀ (Real.exp_pos 1) (by linarith)
  have hR : log (2 / δL) ≤ nRep δL := Nat.le_ceil _
  calc (1 / 4 : ℝ) ^ nRep δL ≤ Real.exp (-1) ^ nRep δL := pow_le_pow_left₀ (by norm_num) h4 _
    _ = Real.exp (-(nRep δL : ℝ)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    _ ≤ Real.exp (-log (2 / δL)) := Real.exp_le_exp.2 (by linarith)
    _ = δL / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- The failures: `4^{-R} + 6 R exp(-n₀ a²/8) ≤ δ_L`. -/
lemma fail_le (h0 : 0 < δL) (h1 : δL < 1) (ha : 0 < a) :
    (1 / 4 : ℝ) ^ nRep δL + 6 * nRep δL * exp (-(nReads a δL * (a / 2) ^ 2) / 2) ≤ δL := by
  have hR1' : (1 : ℝ) ≤ nRep δL := by exact_mod_cast one_le_nRep h0 h1
  have hx : 0 < 12 * (nRep δL : ℝ) / δL := by positivity
  have hn : 8 * log (12 * nRep δL / δL) / a ^ 2 ≤ nReads a δL := Nat.le_ceil _
  have he : -(nReads a δL * (a / 2) ^ 2) / 2 ≤ -log (12 * nRep δL / δL) := by
    rw [div_le_iff₀ (by positivity)] at hn
    nlinarith
  have hexp : exp (-(nReads a δL * (a / 2) ^ 2) / 2) ≤ δL / (12 * nRep δL) := by
    calc exp (-(nReads a δL * (a / 2) ^ 2) / 2) ≤ exp (-log (12 * nRep δL / δL)) := Real.exp_le_exp.2 he
      _ = δL / (12 * nRep δL) := by rw [Real.exp_neg, Real.exp_log hx, inv_div]
  have h6 : 6 * (nRep δL : ℝ) * exp (-(nReads a δL * (a / 2) ^ 2) / 2) ≤ δL / 2 := by
    calc 6 * (nRep δL : ℝ) * exp (-(nReads a δL * (a / 2) ^ 2) / 2) ≤ 6 * nRep δL * (δL / (12 * nRep δL)) := by
          gcongr
      _ = δL / 2 := by field_simp; ring
  have h4 := quarter_pow_le h0 h1
  linarith

lemma nReads_ne_zero (h0 : 0 < δL) (h1 : δL < 1) (ha : 0 < a) : nReads a δL ≠ 0 := by
  have hR1' : (1 : ℝ) ≤ nRep δL := by exact_mod_cast one_le_nRep h0 h1
  have hx : 1 < 12 * (nRep δL : ℝ) / δL := by rw [lt_div_iff₀ h0]; nlinarith
  have hl : 0 < 8 * log (12 * nRep δL / δL) / a ^ 2 := by have := Real.log_pos hx; positivity
  exact Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hl)

/-! ### The numbers from `D ≥ 21^{10}` -/

lemma rpow_tenth_ge (hD : 21 ^ 10 ≤ D) : 21 ≤ (D : ℝ) ^ (1 / 10 : ℝ) := by
  have h1 : ((21 : ℝ) ^ 10) ^ (1 / 10 : ℝ) = 21 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← h1]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hD) (by norm_num)

lemma rpow_mul_G_le (hD : 1 ≤ D) {G : ℝ} (hGt : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) (e : ℝ) :
    (D : ℝ) ^ e * G ≤ (D : ℝ) ^ (e - 7 / 15) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  rw [sub_eq_add_neg, Real.rpow_add hD0]
  exact mul_le_mul_of_nonneg_left hGt.le (Real.rpow_nonneg hD0.le _)

/-- The numbers of Case N from `D ≥ 21^{10}` and `G < D^{-7/15}`. -/
theorem nNum_of_large {k : LGConst} (hk : k.Valid) (hD : 21 ^ 10 ≤ D) {G : ℝ} (hG : 0 < G)
    (hGt : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) : NNum k D G := by
  have hD1 : 1 ≤ D := le_trans (by norm_num) hD
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hD0 : (0 : ℝ) < D := by linarith
  have h21 := rpow_tenth_ge hD
  have hκ : 1 ≤ topKappa D := Real.one_le_rpow hD1' (by norm_num)
  have hκ2 : 0 < topKappa2 D := Real.rpow_pos_of_pos hD0 _
  have ha : topKappa2 D * G ≤ 1 / 21 := by
    have h1 := rpow_mul_G_le hD1 hGt (11 / 30)
    have h2 : (D : ℝ) ^ ((11 / 30 : ℝ) - 7 / 15) = ((D : ℝ) ^ (1 / 10 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hD0.le]
      norm_num
    rw [h2] at h1
    calc topKappa2 D * G ≤ ((D : ℝ) ^ (1 / 10 : ℝ))⁻¹ := h1
      _ ≤ 21⁻¹ := inv_anti₀ (by norm_num) h21
      _ = 1 / 21 := by norm_num
  have hκG : topKappa D * G ≤ 1 :=
    (rpow_mul_G_le hD1 hGt (1 / 15)).trans (Real.rpow_le_one_of_one_le_of_nonpos hD1' (by norm_num))
  have h0 : 0 ≤ topKappa2 D * G := mul_nonneg hκ2.le hG.le
  refine ⟨hG, topD1_pos hk hD1 G, hκ, hκ2, ?_, ?_, ?_⟩
  · unfold topH1
    linarith
  · have := mul_le_mul ha ha h0 (by norm_num)
    nlinarith
  · have hsplit : topKappa2 D = topKappa D * (D : ℝ) ^ (3 / 10 : ℝ) := by
      unfold topKappa2 topKappa
      rw [← Real.rpow_add hD0]
      norm_num
    have h3 : 21 ≤ (D : ℝ) ^ (3 / 10 : ℝ) :=
      h21.trans (Real.rpow_le_rpow_of_exponent_le hD1' (by norm_num))
    unfold topH1
    rw [hsplit]
    have hk0 : 0 ≤ topKappa D := by linarith
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hk0 hG.le)
    nlinarith

/-! ### The bill and the length in the numbers -/

lemma caseN_bill {R T n0 w q D L Λ Λt : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) (hwq : 1 ≤ w ^ 2 * q)
    (hq1 : 1 ≤ q) (hD1 : 1 ≤ D) (hL1 : 1 ≤ L) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 200 * L) (hΛt0 : 0 ≤ Λt)
    (hΛt : Λt ≤ 25 * L) (hR : R ≤ 2 * L) (hT0 : 0 ≤ T)
    (hT : T ≤ nK ^ 4 * D ^ 2 * Λ ^ 4 / w ^ 4 + 2) (hn00 : 0 ≤ n0) (hn0 : n0 ≤ 8 * Λt / w ^ 2 + 1) :
    R * (15 * (w / 1200 * T) + T * (13 * w) + 28 * n0) ≤
      2 * (14 * (nK ^ 4 * 200 ^ 4 + 2) + 28 * 201) * (D ^ 2 * q) * L ^ 5 / w := by
  set W := D ^ 2 * q / w with hW
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq1
  have hW0 : 0 < W := by positivity
  have hinv : 1 / w ^ 2 ≤ q := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hDq : 1 ≤ D ^ 2 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) hq1
  have c1 : w * T ≤ (nK ^ 4 * Λ ^ 4 + 2) * W := by
    have e1 : w * (nK ^ 4 * D ^ 2 * Λ ^ 4 / w ^ 4 + 2) =
        nK ^ 4 * Λ ^ 4 * D ^ 2 * (1 / w ^ 2) * (1 / w) + 2 * w := by
      field_simp
    have h1 : nK ^ 4 * Λ ^ 4 * D ^ 2 * (1 / w ^ 2) * (1 / w) ≤ nK ^ 4 * Λ ^ 4 * D ^ 2 * q * (1 / w) := by
      gcongr
    have h2 : w ≤ W := by
      rw [hW, le_div_iff₀ hw0]
      nlinarith
    calc w * T ≤ w * (nK ^ 4 * D ^ 2 * Λ ^ 4 / w ^ 4 + 2) := mul_le_mul_of_nonneg_left hT hw0.le
      _ = nK ^ 4 * Λ ^ 4 * D ^ 2 * (1 / w ^ 2) * (1 / w) + 2 * w := e1
      _ ≤ nK ^ 4 * Λ ^ 4 * D ^ 2 * q * (1 / w) + 2 * W := add_le_add h1 (by linarith)
      _ = (nK ^ 4 * Λ ^ 4 + 2) * W := by rw [hW]; ring
  have c2 : n0 ≤ (8 * Λt + 1) * W := by
    have h1 : 8 * Λt / w ^ 2 ≤ 8 * Λt * q := by
      rw [div_eq_mul_one_div]
      gcongr
    have h2 : q ≤ W := by
      rw [hW, le_div_iff₀ hw0]
      have h3 := mul_le_mul_of_nonneg_left hw1 hq0.le
      have h4 := mul_le_mul_of_nonneg_right (one_le_pow₀ hD1 : (1 : ℝ) ≤ D ^ 2) hq0.le
      linarith
    nlinarith
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
  have c3 : nK ^ 4 * Λ ^ 4 + 2 ≤ (nK ^ 4 * 200 ^ 4 + 2) * L ^ 4 := by
    have h1 : Λ ^ 4 ≤ (200 * L) ^ 4 := pow_le_pow_left₀ hΛ0 hΛ 4
    have hK := one_le_nK
    have h3 : nK ^ 4 * Λ ^ 4 ≤ nK ^ 4 * (200 * L) ^ 4 := by gcongr
    nlinarith
  have c4 : 8 * Λt + 1 ≤ 201 * L ^ 4 := by
    have h2 : L ≤ L ^ 4 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    nlinarith
  have inner : 15 * (w / 1200 * T) + T * (13 * w) + 28 * n0 ≤
      (14 * (nK ^ 4 * 200 ^ 4 + 2) + 28 * 201) * L ^ 4 * W := by
    have e : 15 * (w / 1200 * T) + T * (13 * w) = (13 + 1 / 80) * (w * T) := by ring
    have hwT : 0 ≤ w * T := by positivity
    have h1 : (13 + 1 / 80) * (w * T) ≤ 14 * ((nK ^ 4 * Λ ^ 4 + 2) * W) := by nlinarith
    have h2 : 14 * ((nK ^ 4 * Λ ^ 4 + 2) * W) ≤ 14 * ((nK ^ 4 * 200 ^ 4 + 2) * L ^ 4 * W) := by
      have := mul_le_mul_of_nonneg_right c3 hW0.le
      linarith
    have h3 : n0 ≤ 201 * L ^ 4 * W := c2.trans (mul_le_mul_of_nonneg_right c4 hW0.le)
    nlinarith
  have hin0 : 0 ≤ (14 * (nK ^ 4 * 200 ^ 4 + 2) + 28 * 201) * L ^ 4 * W := by positivity
  calc R * (15 * (w / 1200 * T) + T * (13 * w) + 28 * n0)
      ≤ (2 * L) * ((14 * (nK ^ 4 * 200 ^ 4 + 2) + 28 * 201) * L ^ 4 * W) :=
        mul_le_mul hR inner (by positivity) (by positivity)
    _ = 2 * (14 * (nK ^ 4 * 200 ^ 4 + 2) + 28 * 201) * (D ^ 2 * q) * L ^ 5 / w := by rw [hW]; ring

lemma caseN_len {R T n0 w q D L Λ Λt G : ℝ} (hw0 : 0 < w) (hwq : 1 ≤ w ^ 2 * q)
    (hq1 : 1 ≤ q) (hqD : q ≤ D) (hL1 : 1 ≤ L) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 200 * L) (hΛt0 : 0 ≤ Λt)
    (hΛt : Λt ≤ 25 * L) (hR : R ≤ 2 * L) (hT0 : 0 ≤ T)
    (hT : T ≤ nK ^ 4 * D ^ 2 * Λ ^ 4 / w ^ 4 + 2) (hn00 : 0 ≤ n0) (hn0 : n0 ≤ 8 * Λt / w ^ 2 + 1)
    (hG0 : 0 < G) (hG1 : G ≤ 1) :
    R * (T + n0) ≤ 2 * (nK ^ 4 * 200 ^ 4 + 203) * D ^ 5 * L ^ 5 / G ^ 2 := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq1
  have hD1 : 1 ≤ D := hq1.trans hqD
  have hD0 : 0 ≤ D := by linarith
  have hinv2 : 1 / w ^ 2 ≤ q := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hinv4 : 1 / w ^ 4 ≤ D ^ 2 := by
    have e : 1 / w ^ 4 = (1 / w ^ 2) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (hinv2.trans hqD) 2
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
  have hD4 : 1 ≤ D ^ 4 := one_le_pow₀ hD1
  have hK := one_le_nK
  have c1 : T ≤ (nK ^ 4 * 200 ^ 4 + 2) * D ^ 4 * L ^ 4 := by
    have h1 : nK ^ 4 * D ^ 2 * Λ ^ 4 / w ^ 4 ≤ nK ^ 4 * D ^ 2 * Λ ^ 4 * D ^ 2 := by
      rw [div_eq_mul_one_div]
      gcongr
    have h2 : Λ ^ 4 ≤ (200 * L) ^ 4 := pow_le_pow_left₀ hΛ0 hΛ 4
    have h3 : nK ^ 4 * D ^ 2 * Λ ^ 4 * D ^ 2 ≤ nK ^ 4 * 200 ^ 4 * D ^ 4 * L ^ 4 := by
      have : nK ^ 4 * D ^ 2 * Λ ^ 4 * D ^ 2 = nK ^ 4 * D ^ 4 * Λ ^ 4 := by ring
      rw [this]
      have h4 : nK ^ 4 * D ^ 4 * Λ ^ 4 ≤ nK ^ 4 * D ^ 4 * (200 * L) ^ 4 := by gcongr
      nlinarith
    have h5 : 2 ≤ 2 * D ^ 4 * L ^ 4 := by nlinarith
    nlinarith
  have c2 : n0 ≤ 201 * D ^ 4 * L ^ 4 := by
    have h1 : 8 * Λt / w ^ 2 ≤ 8 * Λt * q := by
      rw [div_eq_mul_one_div]
      gcongr
    have h2 : 8 * Λt * q ≤ 200 * L * D := by nlinarith
    have hDD : D ≤ D ^ 4 := by
      calc D = D ^ 1 := (pow_one D).symm
        _ ≤ D ^ 4 := pow_le_pow_right₀ hD1 (by norm_num)
    have hLL : L ≤ L ^ 4 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    have h3 : L * D ≤ D ^ 4 * L ^ 4 := by nlinarith
    nlinarith
  have hsum : T + n0 ≤ (nK ^ 4 * 200 ^ 4 + 203) * D ^ 4 * L ^ 4 := by nlinarith
  have hD5 : D ^ 4 ≤ D ^ 5 / G ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : D ^ 4 ≤ D ^ 5 := pow_le_pow_right₀ hD1 (by norm_num)
    have h2 : G ^ 2 ≤ 1 := by nlinarith
    nlinarith
  calc R * (T + n0) ≤ (2 * L) * ((nK ^ 4 * 200 ^ 4 + 203) * D ^ 4 * L ^ 4) :=
        mul_le_mul hR hsum (by positivity) (by positivity)
    _ = 2 * (nK ^ 4 * 200 ^ 4 + 203) * D ^ 4 * L ^ 5 := by ring
    _ ≤ 2 * (nK ^ 4 * 200 ^ 4 + 203) * (D ^ 5 / G ^ 2) * L ^ 5 := by gcongr
    _ = 2 * (nK ^ 4 * 200 ^ 4 + 203) * D ^ 5 * L ^ 5 / G ^ 2 := by ring

/-! ### Case N -/

/-- **Lemma 7.7 of the paper, Case N, under every noise of the class of Lemma 2.1** (`κ₂ G ≥ D^{-7/16}`): the
conclusions of `FaLeaderN3` with the constants of Case N above, on every set of directions, the black box
being the online near policy under the class (`exists_machine_nearN`). -/
theorem faLeader_caseN3 {k : LGConst} (hk : k.Valid) (C : ℝ) (a : ℕ) :
    ∃ (Co Cb : ℝ) (c D0 : ℕ), ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, 0 < G → G < (D : ℝ) ^ (-(7 / 15 : ℝ)) →
    (D : ℝ) ^ (-(7 / 16 : ℝ)) ≤ topKappa2 D * G → ∀ δL : ℝ, 0 < δL → δL < 1 →
    ∃ O : Machine (Euc D) (TopParam D × Euc D) (Bool × Euc D),
      (O.bound : ℝ) ≤ Cb * (D : ℝ) ^ 5 * log (2 * D / (δL * G)) ^ c / G ^ 2 ∧
      ∀ P : OctParams, P.n = D → P.G = G → P.D = topD1 k D G →
      ∀ f ∈ LossB D, ∀ xo ∈ Metric.closedBall (0 : Euc D) 1,
        (∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) →
      ∀ θ : TopParam D, FaLeaderHyp k C a G f xo θ → ∀ Dir : Set (Euc D),
        ThresholdOracleN P 2 δL (topLoss f θ) (topComp xo θ) (topKout k G f θ) Dir
            (O.comap (Prod.mk θ) measurable_prodMk_left) ∧
          ∀ Nz ∈ noiseN3, ∀ g : Euc D, O.ecostN Nz (topLoss f θ) (octBill (topLoss f θ) (f xo)) (θ, g) ≤
            ENNReal.ofReal (Co * (D : ℝ) ^ (23 / 8 : ℝ) * log (2 * D / (δL * G)) ^ c / (topKappa2 D * G)) := by
  refine ⟨2 * (14 * (nK ^ 4 * 200 ^ 4 + 2) + 28 * 201), 2 * (nK ^ 4 * 200 ^ 4 + 203), 5, 21 ^ 10, ?_⟩
  intro D hD G hG hGt hN δL hδ0 hδ1
  have hD1 : 1 ≤ D := le_trans (by norm_num) hD
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hD0 : (0 : ℝ) < D := by linarith
  have hNN := nNum_of_large hk hD hG hGt
  have hG1 : G ≤ 1 := hGt.le.trans (Real.rpow_le_one_of_one_le_of_nonpos hD1' (by norm_num))
  set w := topKappa2 D * G with hw
  have hw0 : 0 < w := mul_pos hNN.kappa2_pos hG
  have hw1 : w ≤ 1 := hNN.band_le.trans (by norm_num)
  set q := (D : ℝ) ^ (7 / 8 : ℝ) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow hD1' (by norm_num)
  have hqD : q ≤ D := by
    have h := Real.rpow_le_rpow_of_exponent_le hD1' (by norm_num : (7 / 8 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h
  have hwq : 1 ≤ w ^ 2 * q := by
    have h1 : ((D : ℝ) ^ (-(7 / 16 : ℝ))) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hD0.le _) hN 2
    have h2 : ((D : ℝ) ^ (-(7 / 16 : ℝ))) ^ 2 * q = 1 := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le, ← Real.rpow_add hD0]
      norm_num
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ q)
    linarith
  have h2338 : (D : ℝ) ^ (23 / 8 : ℝ) = (D : ℝ) ^ 2 * q := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_add hD0]
    norm_num
  -- the logarithms
  set L := log (2 * D / (δL * G)) with hL
  have hδG : δL * G ≤ 1 := by nlinarith
  have hδG0 : 0 < δL * G := by positivity
  have h2D : 2 * (D : ℝ) ≤ 2 * D / (δL * G) := by
    rw [le_div_iff₀ hδG0]
    nlinarith
  have hL1 : 1 ≤ L := by
    have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast (le_trans (by norm_num) hD : 2 ≤ D)
    have he : Real.exp 1 ≤ 2 * D / (δL * G) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos 1) he
  have hDG : 1 ≤ 2 * D / G := by
    rw [le_div_iff₀ hG]
    linarith
  set u := log (2 * D / G) with hu
  have hu0 : 0 ≤ u := Real.log_nonneg hDG
  have huL : u ≤ L := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hG hδG0]
    have := mul_le_mul_of_nonneg_left hδ1.le (by positivity : (0 : ℝ) ≤ 2 * D * G)
    nlinarith
  have h2δ : log (2 / δL) ≤ L := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hδ0 hδG0]
    have := mul_le_mul_of_nonneg_left (hG1.trans hD1') (by positivity : (0 : ℝ) ≤ 2 * δL)
    nlinarith
  have h1δ : log (1 / δL) ≤ L := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hδ0 hδG0]
    have := mul_le_mul_of_nonneg_left (show G ≤ 2 * D by linarith) hδ0.le
    nlinarith
  -- the horizon and the black box
  set Λ := 100 * u + 100 with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hΛL : Λ ≤ 200 * L := by linarith
  set T := nT D w Λ with hT
  have hT2 : 2 ≤ T := two_le_nT
  obtain ⟨B, hB⟩ := exists_machine_nearN hD1 hT2
  have hlog := log_nT_le hD1 hw0 hG hG1 hqD hwq
  have hBε : ∀ φ ∈ LossB D, ∀ Nz ∈ noiseN3, B.elvalN Nz (physOracle φ) (physBill φ) T () ≤
      ENNReal.ofReal (w / 1200 * T) :=
    fun φ hφ Nz hNz => (hB φ hφ Nz hNz).trans (near_ok hD1 hw0 hlog)
  have hTle : (T : ℝ) ≤ nK ^ 4 * (D : ℝ) ^ 2 * Λ ^ 4 / w ^ 4 + 2 := nT_le (by positivity)
  -- the repetitions and the test
  set R := nRep δL with hR
  set n0 := nReads w δL with hn0
  have hn0' : n0 ≠ 0 := nReads_ne_zero hδ0 hδ1 hw0
  have hfail := fail_le hδ0 hδ1 hw0
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast one_le_nRep hδ0 hδ1
  have hRle := nRep_le hδ0 hδ1
  have hRL : (R : ℝ) ≤ 2 * L := by linarith
  set Λt := log (12 * R / δL) with hΛt
  have hΛt0 : 0 ≤ Λt := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; nlinarith)
  have hΛtL : Λt ≤ 25 * L := by
    have hR2 : (R : ℝ) ≤ 2 / δL := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 / δL)
      linarith
    have h1 : 12 * (R : ℝ) / δL ≤ 24 * (1 / δL) ^ 2 := by
      rw [div_le_iff₀ hδ0]
      have e : 24 * (1 / δL) ^ 2 * δL = 12 * (2 / δL) := by field_simp; ring
      rw [e]
      linarith
    have h2 : Λt ≤ log 24 + 2 * log (1 / δL) := by
      have e : log 24 + 2 * log (1 / δL) = log (24 * (1 / δL) ^ 2) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
      rw [hΛt, e]
      exact Real.log_le_log (by positivity) h1
    have h3 : log 24 ≤ 23 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 24)
      linarith
    linarith
  have hn0le : (n0 : ℝ) ≤ 8 * Λt / w ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨nOracle B T (topD1 k D G) (topKappa2 D) G n0 R, ?_,
    fun P hPn hPG hPD f hf xo hxo hmin θ H Dir => ⟨?_, fun Nz hNz g => ?_⟩⟩
  · rw [nOracle_bound]
    push_cast
    exact caseN_len hw0 hwq hq1 hqD hL1 hΛ0 hΛL hΛt0 hΛtL hRL (Nat.cast_nonneg _) hTle (Nat.cast_nonneg _) hn0le
      hG hG1
  · exact nOracle_thresholdN hNN hf hxo hmin H B (by omega) hBε hn0' R hfail P hPG hPD Dir
  · refine (nOracle_ecostN hNN hf H B hBε hn0' R g hNz).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [h2338]
    exact caseN_bill hw0 hw1 hwq hq1 hD1' hL1 hΛ0 hΛL hΛt0 hΛtL hRL (Nat.cast_nonneg _) hTle
      (Nat.cast_nonneg _) hn0le

end BcoDim.Oct30.Count
