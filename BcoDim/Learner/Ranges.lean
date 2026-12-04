/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Learner.Equivalence
public import BcoDim.Lib.Bandit.Near.Stage

@[expose] public section

/-!
# Powers of the logarithm in the ranges of `G`

For `D ≥ 1` and `0 < G ≤ 1`, `log(2D/G) ≥ log 2` (`log_two_le_log_ratio`), so a power of the logarithm at most `s` is
at most `L^{s}/(log 2)^{s}` (`pow_le_pow_div_log_two`). The three ranges of `G` (Lemma 2.9 of the paper,
`octaveBound18_of_ranges` in Main/Ranges.lean) and the anchor alone (Anchor/Alone.lean) compare their bounds this way,
so their constants carry `(log 2)^{-s}`.
-/

open Real

namespace BcoDim

lemma log_two_le_log_ratio {D : ℕ} {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) :
    log 2 ≤ log (2 * D / G) := by
  apply Real.log_le_log (by norm_num)
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  rw [le_div_iff₀ hG]
  nlinarith

lemma pow_le_pow_div_log_two {L : ℝ} (hL : log 2 ≤ L) {s' s : ℕ} (hs : s' ≤ s) :
    L ^ s' ≤ L ^ s / log 2 ^ s := by
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have h21 : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hL0 : 0 < L := lt_of_lt_of_le h2 hL
  rw [le_div_iff₀ (pow_pos h2 s)]
  calc L ^ s' * log 2 ^ s ≤ L ^ s' * log 2 ^ (s - s') := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL0.le _)
        exact pow_le_pow_of_le_one h2.le h21 (Nat.sub_le s s')
    _ ≤ L ^ s' * L ^ (s - s') := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL0.le _)
        exact pow_le_pow_left₀ h2.le hL _
    _ = L ^ s := by rw [← pow_add, Nat.add_sub_cancel' hs]

end BcoDim
