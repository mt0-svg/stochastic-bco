/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Boost

@[expose] public section

/-!
# The exit of the top octave

The run of the top octave returns a point of excess above `0.46 G` with probability at most `4/5`
(Model/Top/Stage.lean), not `1/4`. Lemma 2.5 of the paper (`pickBest`, BcoDim/Lib/Bandit/PickBest.lean) with `20`
rounds and a screen of threshold `θ = 0.92 G` refined to the last level `L = scrL (G/8)` (`exitPar`: `m 4^k` pairs
at level `k`, half-widths `2^{-k}`, so `w_L ≤ G/64`) brings it to the octave task:
from a centre of excess at most `G` (`exitStage_spec`),

* the output has excess above `G/2 ≥ 0.46 G + 2 w_L` with probability at most `20 δ + (4/5)^20 ≤ 1/4`, the bad event
  of a screen having probability `δ ≤ 2 (L + 1) e^{-m/4} ≤ (288/G) e^{-m/4} ≤ G/100` at `m = ⌈4 log(28800/G²)⌉`
  (`exitPar_noise_le`);
* the expected bill is at most `20 (B + 200000 m/G)`, `B` a bound on the bill of the run (`exitPar_scr_le`, the bill
  of a screen as in `boostPar_scr_le` with `2^L ≤ 144/G`).
-/

open MeasureTheory ProbabilityTheory Real

open BcoDim.Lib.Bandit

namespace BcoDim.Exit

variable {D : ℕ}

/-- The screen of the exit at scale `G`: levels `k ≤ scrL (G/8)`, `m 4^k` pairs at level `k`, half-widths `2^{-k}`,
threshold `0.92 G`. -/
noncomputable def exitPar (G : ℝ) (m : ℕ) : ScreenPar where
  L := scrL (G / 8)
  n k := m * 4 ^ k
  w k := (1 / 2 : ℝ) ^ k
  θ := 23 / 25 * G

/-- The pairs per level of the exit, `m = ⌈4 log(28800/G²)⌉`. -/
noncomputable def exitM (G : ℝ) : ℕ := ⌈4 * log (28800 / G ^ 2)⌉₊

/-- The exit: Lemma 2.5 of the paper with `20` rounds and the screen `exitPar G (exitM G)`. -/
noncomputable def exitStage (S : Stage D) (G : ℝ) : Stage D := pickBest S (exitPar G (exitM G)) 20

variable {G : ℝ}

lemma exitPar_n_ne {m : ℕ} (hm : 1 ≤ m) : ∀ k ≤ (exitPar G m).L, (exitPar G m).n k ≠ 0 :=
  fun k _ => by simp only [exitPar]; positivity

lemma exitPar_w_nonneg (G : ℝ) (m : ℕ) : ∀ k ≤ (exitPar G m).L, 0 ≤ (exitPar G m).w k :=
  fun k _ => by simp only [exitPar]; positivity

lemma two_pow_exitL_le (hG : 0 < G) (hG1 : G ≤ 1) : (2 : ℝ) ^ (exitPar G 1).L ≤ 144 / G := by
  have h := scrL_le (G := G / 8) (by positivity) (by linarith)
  have e : 18 / (G / 8) = 144 / G := by field_simp; ring
  rw [e] at h
  exact h

lemma succ_exitL_le (hG : 0 < G) (hG1 : G ≤ 1) (m : ℕ) : (((exitPar G m).L + 1 : ℕ) : ℝ) ≤ 144 / G := by
  have h : (exitPar G m).L + 1 ≤ 2 ^ (exitPar G m).L := Nat.lt_two_pow_self
  calc (((exitPar G m).L + 1 : ℕ) : ℝ) ≤ ((2 ^ (exitPar G m).L : ℕ) : ℝ) := by exact_mod_cast h
    _ = (2 : ℝ) ^ (exitPar G 1).L := by push_cast; rfl
    _ ≤ 144 / G := two_pow_exitL_le hG hG1

lemma exitPar_wL_le (hG : 0 < G) (m : ℕ) : (exitPar G m).w (exitPar G m).L ≤ G / 64 := by
  have h := half_pow_scrL_le (G := G / 8) (by positivity)
  simp only [exitPar]
  linarith

/-- The bad event of the screen of the exit. -/
theorem exitPar_noise_le (hG : 0 < G) (hG1 : G ≤ 1) {m : ℕ} (hm : 1 ≤ m) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    noiseOf N {z | ¬ (exitPar G m).Good z} ≤ ENNReal.ofReal (288 / G * exp (-(m : ℝ) / 4)) := by
  refine (ScreenPar.noiseOf_not_good_le _ hN (exitPar_n_ne hm) (exitPar_w_nonneg G m)).trans ?_
  have hterm : ∀ k, (((exitPar G m).n k : ℕ) : ℝ) * (exitPar G m).w k ^ 2 = m := by
    intro k
    have h : ((1 / 2 : ℝ) ^ k) ^ 2 * 4 ^ k = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    simp only [exitPar]
    push_cast
    linear_combination (m : ℝ) * h
  rw [Finset.sum_congr rfl fun k _ => by rw [hterm k], Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have he : 0 ≤ exp (-(m : ℝ) / 4) := (exp_pos _).le
  rw [show (((exitPar G m).L + 1 : ℕ) : ENNReal) * (2 * ENNReal.ofReal (exp (-(m : ℝ) / 4))) =
      ENNReal.ofReal (((exitPar G m).L + 1 : ℕ) * (2 * exp (-(m : ℝ) / 4))) by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (((exitPar G m).L + 1 : ℕ) : ℝ) * (2 * exp (-(m : ℝ) / 4)) ≤ 144 / G * (2 * exp (-(m : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right (succ_exitL_le hG hG1 m) (by positivity)
    _ = 288 / G * exp (-(m : ℝ) / 4) := by ring

lemma one_le_exitM (hG : 0 < G) (hG1 : G ≤ 1) : 1 ≤ exitM G := by
  unfold exitM
  have h1 : (28800 : ℝ) ≤ 28800 / G ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg G]
  have h2 : 0 < log (28800 / G ^ 2) := Real.log_pos (by linarith)
  exact Nat.one_le_iff_ne_zero.2 fun h => by
    rw [Nat.ceil_eq_zero] at h
    linarith

/-- At `m = exitM G`, the bad event of a screen has probability at most `G/100`. -/
lemma exitM_noise_le (hG : 0 < G) : 288 / G * exp (-(exitM G : ℝ) / 4) ≤ G / 100 := by
  have hm : 4 * log (28800 / G ^ 2) ≤ exitM G := Nat.le_ceil _
  have h1 : exp (-(exitM G : ℝ) / 4) ≤ exp (-log (28800 / G ^ 2)) := Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h1
  calc 288 / G * exp (-(exitM G : ℝ) / 4) ≤ 288 / G * (G ^ 2 / 28800) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = G / 100 := by field_simp; ring

/-- The bill of a screen of the exit from a centre of excess at most `G`, when its bad event has probability at
most `G`. -/
theorem exitPar_scr_le (hG : 0 < G) (hG1 : G ≤ 1) (m : ℕ) {δ : ENNReal} (hδ : δ ≤ ENNReal.ofReal G) :
    (∑ k ∈ Finset.range ((exitPar G m).L + 1), ((exitPar G m).n k : ENNReal) *
          ((if k = 0 then 2 else ENNReal.ofReal (2 * G + 2 * (exitPar G m).w (k - 1))) + ENNReal.ofReal G)) +
        (∑ k ∈ Finset.range ((exitPar G m).L + 1), ((exitPar G m).n k : ENNReal) * (2 + 2)) * δ ≤
      ENNReal.ofReal (200000 * m / G) := by
  set L := (exitPar G m).L with hLdef
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnk : ∀ k, ((exitPar G m).n k : ENNReal) = ENNReal.ofReal ((m : ℝ) * 4 ^ k) := by
    intro k
    simp only [exitPar]
    rw [ENNReal.ofReal_mul hm0, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    push_cast; ring
  have h1 : ∀ k ∈ Finset.range (L + 1), ((exitPar G m).n k : ENNReal) *
      ((if k = 0 then 2 else ENNReal.ofReal (2 * G + 2 * (exitPar G m).w (k - 1))) + ENNReal.ofReal G) ≤
        ENNReal.ofReal ((m : ℝ) * (3 * G * 4 ^ k + 4 * 2 ^ k)) := by
    intro k _
    rw [hnk k]
    rcases k with _ | j
    · simp only [↓reduceIte]
      rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_add (by norm_num) hG.le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [pow_zero, mul_one]
      nlinarith
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, exitPar]
      rw [← ENNReal.ofReal_add (by positivity) hG.le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have h12 : (1 / 2 : ℝ) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
      have h4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
      rw [pow_succ, pow_succ, h4]
      linear_combination (8 * (m : ℝ) * 2 ^ j) * h12
  have hy0 : (0 : ℝ) < 2 ^ L := by positivity
  have hy : (2 : ℝ) ^ L ≤ 144 / G := two_pow_exitL_le hG hG1
  have hGy : G * 2 ^ L ≤ 144 := by rw [le_div_iff₀ hG] at hy; linarith
  have h4L : (4 : ℝ) ^ (L + 1) = 4 * ((2 : ℝ) ^ L) ^ 2 := by
    have h4 : (4 : ℝ) ^ L = ((2 : ℝ) ^ L) ^ 2 := by rw [← pow_mul, mul_comm L 2, pow_mul]; norm_num
    rw [pow_succ, h4]; ring
  have hg4 : ∑ k ∈ Finset.range (L + 1), (4 : ℝ) ^ k = (4 ^ (L + 1) - 1) / 3 := by
    rw [geom_sum_eq (by norm_num)]; norm_num
  have hg2 : ∑ k ∈ Finset.range (L + 1), (2 : ℝ) ^ k = 2 ^ (L + 1) - 1 := by
    rw [geom_sum_eq (by norm_num)]; norm_num
  have hA : ∑ k ∈ Finset.range (L + 1), (m : ℝ) * (3 * G * 4 ^ k + 4 * 2 ^ k) ≤ 84096 * m / G := by
    have : ∑ k ∈ Finset.range (L + 1), (m : ℝ) * (3 * G * 4 ^ k + 4 * 2 ^ k) =
        m * (3 * G * ∑ k ∈ Finset.range (L + 1), (4 : ℝ) ^ k + 4 * ∑ k ∈ Finset.range (L + 1), (2 : ℝ) ^ k) := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    rw [this, hg4, hg2, h4L, pow_succ]
    have hb : (m : ℝ) * (3 * G * ((4 * ((2 : ℝ) ^ L) ^ 2 - 1) / 3) + 4 * (2 ^ L * 2 - 1)) ≤
        m * (584 * 2 ^ L) := by
      apply mul_le_mul_of_nonneg_left _ hm0
      nlinarith
    calc _ ≤ (m : ℝ) * (584 * 2 ^ L) := hb
      _ ≤ m * (584 * (144 / G)) := by gcongr
      _ = 84096 * m / G := by ring
  have hB : (∑ k ∈ Finset.range (L + 1), (m : ℝ) * 4 ^ k * 4) * G ≤ 110592 * m / G := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hg4, h4L]
    calc (m : ℝ) * ((4 * ((2 : ℝ) ^ L) ^ 2 - 1) / 3) * 4 * G ≤ m * (768 * 2 ^ L) := by
          apply le_of_sub_nonneg
          have : (m : ℝ) * (768 * 2 ^ L) - m * ((4 * ((2 : ℝ) ^ L) ^ 2 - 1) / 3) * 4 * G =
            m * ((16 / 3) * 2 ^ L * (144 - G * 2 ^ L) + 4 / 3 * G) := by ring
          rw [this]
          have : 0 ≤ 144 - G * 2 ^ L := by linarith
          positivity
      _ ≤ m * (768 * (144 / G)) := by gcongr
      _ = 110592 * m / G := by ring
  calc _ ≤ ENNReal.ofReal (∑ k ∈ Finset.range (L + 1), (m : ℝ) * (3 * G * 4 ^ k + 4 * 2 ^ k)) +
        ENNReal.ofReal (∑ k ∈ Finset.range (L + 1), (m : ℝ) * 4 ^ k * 4) * ENNReal.ofReal G := by
        refine add_le_add ?_ (mul_le_mul' (le_of_eq ?_) hδ)
        · rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
          exact Finset.sum_le_sum h1
        · rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hnk k, ENNReal.ofReal_mul (p := (m : ℝ) * 4 ^ k) (q := 4) (by positivity)]
          norm_num
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (L + 1), (m : ℝ) * (3 * G * 4 ^ k + 4 * 2 ^ k)) +
        ENNReal.ofReal ((∑ k ∈ Finset.range (L + 1), (m : ℝ) * 4 ^ k * 4) * G) := by
        rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun k _ => by positivity)]
    _ ≤ ENNReal.ofReal (84096 * m / G) + ENNReal.ofReal (110592 * m / G) :=
        add_le_add (ENNReal.ofReal_le_ofReal hA) (ENNReal.ofReal_le_ofReal hB)
    _ ≤ ENNReal.ofReal (200000 * m / G) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← add_div, div_le_div_iff_of_pos_right hG]
        nlinarith

/-- **The exit of the top octave.** From a centre of excess at most `G`, if the run outputs a point of excess above
`0.46 G` with probability at most `4/5` and costs at most `B` under every noise of the class, its exit outputs a
point of excess above `G/2` with probability at most `1/4` and costs at most `20 (B + 200000 m/G)`. -/
theorem exitStage_spec (hG : 0 < G) (hG1 : G ≤ 1) {S : Stage D} {f : Euc D → ℝ} (hf : f ∈ LossB D)
    {c : Euc D} (hc : excess f c ≤ G) {B : ENNReal}
    (hq : ∀ N ∈ noiseN3, S.olawN N (physOracle f) c {y | excess f y ≤ 23 / 50 * G}ᶜ ≤ 4 / 5)
    (hS : ∀ N ∈ noiseN3, S.ecostN N (physOracle f) (physBill f) c ≤ B) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (exitStage S G).ecostN N (physOracle f) (physBill f) c ≤
        20 * (B + ENNReal.ofReal (200000 * exitM G / G)) ∧
      (exitStage S G).olawN N (physOracle f) c {y | excess f y ≤ G / 2}ᶜ ≤ 1 / 4 := by
  set m := exitM G with hmdef
  have hm := one_le_exitM hG hG1
  have hn := exitPar_n_ne (G := G) hm
  have hw := exitPar_w_nonneg G m
  have hδ : ∀ N' ∈ noiseN3, noiseOf N' {z | ¬ (exitPar G m).Good z} ≤ ENNReal.ofReal (G / 100) :=
    fun N' hN' => (exitPar_noise_le hG hG1 hm hN').trans (ENNReal.ofReal_le_ofReal (exitM_noise_le hG))
  constructor
  · refine (pickBest_ecost_le hf (exitPar G m) (show (exitPar G m).θ ≤ G by
      simp only [exitPar]; linarith) hG.le hn hw S 20 hc hδ hS hN).trans ?_
    have hscr := exitPar_scr_le hG hG1 m (δ := ENNReal.ofReal (G / 100))
      (ENNReal.ofReal_le_ofReal (by linarith))
    push_cast
    exact mul_le_mul' le_rfl (add_le_add le_rfl hscr)
  · have hwL : 0 ≤ (exitPar G m).w (exitPar G m).L := hw _ le_rfl
    have hθ : (exitPar G m).θ = 23 / 25 * G := rfl
    have hsub : {y | excess f y ≤ G / 2}ᶜ ⊆
        {y | excess f y ≤ 23 / 25 * G / 2 + 2 * (exitPar G m).w (exitPar G m).L}ᶜ := by
      intro y hy hy'
      apply hy
      have h := exitPar_wL_le hG m
      simp only [Set.mem_ofPred_eq] at hy' ⊢
      linarith
    have hq' : ∀ N' ∈ noiseN3, S.olawN N' (physOracle f) c {y | excess f y ≤ 23 / 25 * G / 2}ᶜ ≤ 4 / 5 := by
      intro N' hN'
      have e : 23 / 25 * G / 2 = 23 / 50 * G := by ring
      rw [e]
      exact hq N' hN'
    refine (measure_mono hsub).trans ((pickBest_olaw_bad hf (exitPar G m) hθ (by positivity) hn hwL S 20 c hδ
      hq' hN).trans ?_)
    have e45 : (4 / 5 : ENNReal) = ENNReal.ofReal (4 / 5) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    have e14 : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    have e20 : ((20 : ℕ) : ENNReal) = ENNReal.ofReal 20 := by simp
    rw [e45, ← ENNReal.ofReal_pow (by norm_num), e14, e20, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ((4 : ℝ) / 5) ^ 20 ≤ 1 / 20 := by norm_num
    nlinarith

end BcoDim.Exit
