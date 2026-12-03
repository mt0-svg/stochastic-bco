/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Equivalence
public import BcoDim.Oct30.Model.Near.Stage

@[expose] public section

/-!
# The three ranges of `G` (Theorem 1.1 of the paper, Lemma 2.11)

The octave bound at the exponent `22/15` from three sources, each serving one range of `(D, G)`:

* the near learner (`octavePriceN_le_near`, proved) for `G ≥ D^{-7/15}`, where `D²/G² ≤ D^{44/15}`;
* the anchor alone, an octave bound at the exponent `3/2` (`OctaveBoundN (3/2) C_A s_A`), for `D < D₀` (its `D³` is
  at most `D₀ D^{44/15}`) and for `G < exp(-D^{c₁})` (there `log(2D/G) ≥ D^{c₁}`, so
  `D^{1/15} ≤ log^{⌈1/(15 c₁)⌉}(2D/G)`);
* the stage of the middle range (Theorem 2.12 of the paper), `StageRangeBound c₁ D₀ C_S s_S`, for `D ≥ D₀` and
  `exp(-D^{c₁}) ≤ G < D^{-7/15}`.

`octaveBound_of_ranges` combines them with explicit constants; `theoremOct30_of_ranges` gives the frozen
`TheoremOct30` through the equivalence (`regretBound_of_octaveBound`, `theoremOct30_iff`). The octave prices are
those of the class N3 (`octavePriceN`, Octave.lean: the stage is chosen before the noise).

The powers of the logarithm are compared through `log(2D/G) ≥ log 2` (`D ≥ 1`, `G ≤ 1`):
`L^{s'} ≤ L^{s}/(log 2)^{s}` for `s' ≤ s` (`pow_le_pow_div_log_two`), so the constant carries `(log 2)^{-s}`.
-/

open Real

namespace BcoDim.Oct30

/-- The middle range of Theorem 1.1 of the paper: for `D ≥ D₀` and `exp(-D^{c₁}) ≤ G < D^{-7/15}`,
`Q_D(G) ≤ C D^{44/15} log^s(2D/G)`. -/
def StageRangeBound (c1 : ℝ) (D0 : ℕ) (C : ℝ) (s : ℕ) : Prop :=
  ∀ D : ℕ, D0 ≤ D → 1 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → exp (-(D : ℝ) ^ c1) ≤ G →
    G < (D : ℝ) ^ (-(7 / 15 : ℝ)) →
    octavePriceN D G ≤ ENNReal.ofReal (C * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ s)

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

/-- The power of the logarithm of the combined bound. -/
noncomputable def rangesPow (c1 : ℝ) (sA sS : ℕ) : ℕ := max (sA + ⌈1 / (15 * c1)⌉₊) sS

/-- The constant of the combined bound. -/
noncomputable def rangesConst (CA CS c1 : ℝ) (sA sS D0 : ℕ) : ℝ :=
  (20000000 + max CA 0 * (D0 + 1) + max CS 0) / log 2 ^ rangesPow c1 sA sS

/-- **The three ranges of `G`.** The near learner, the anchor alone at the exponent `3/2` and the stage of the middle
range give the octave bound at the exponent `22/15`. -/
theorem octaveBound_of_ranges {CA CS c1 : ℝ} {sA sS D0 : ℕ} (hc1 : 0 < c1)
    (hA : OctaveBoundN (3 / 2) CA sA) (hS : StageRangeBound c1 D0 CS sS) :
    OctaveBoundN (22 / 15) (rangesConst CA CS c1 sA sS D0) (rangesPow c1 sA sS) := by
  intro D hD G hG hG1
  set k := ⌈1 / (15 * c1)⌉₊ with hk
  set s := rangesPow c1 sA sS with hs
  have hsA : sA + k ≤ s := le_max_left _ _
  have hsS : sS ≤ s := le_max_right _ _
  set L := log (2 * D / G) with hLdef
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0' : (0 : ℝ) < D := by linarith
  have hL2 : log 2 ≤ L := log_two_le_log_ratio hD hG hG1
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 < L := lt_of_lt_of_le h2 hL2
  set X := (D : ℝ) ^ (44 / 15 : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  set P := L ^ s / log 2 ^ s with hP
  have hP1 : 1 ≤ P := by simpa using pow_le_pow_div_log_two hL2 (Nat.zero_le s)
  have hP0 : 0 ≤ P := by linarith
  have hA0 : 0 ≤ max CA 0 := le_max_right _ _
  have hS0 : 0 ≤ max CS 0 := le_max_right _ _
  have hD00 : (0 : ℝ) ≤ D0 := Nat.cast_nonneg _
  have hgoal : rangesConst CA CS c1 sA sS D0 * (D : ℝ) ^ (2 * (22 / 15 : ℝ)) * L ^ s
      = (20000000 + max CA 0 * (D0 + 1) + max CS 0) * X * P := by
    rw [show (2 * (22 / 15 : ℝ)) = 44 / 15 by norm_num, rangesConst, ← hs, hP, hX]; ring
  rw [hgoal]
  have hD3 : (D : ℝ) ^ (2 * (3 / 2 : ℝ)) = X * (D : ℝ) ^ (1 / 15 : ℝ) := by
    rw [hX, ← Real.rpow_add hD0']; norm_num
  have hD15 : (D : ℝ) ^ (1 / 15 : ℝ) ≤ D := by
    calc (D : ℝ) ^ (1 / 15 : ℝ) ≤ (D : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD' (by norm_num)
      _ = D := Real.rpow_one _
  have hD15' : 0 ≤ (D : ℝ) ^ (1 / 15 : ℝ) := by positivity
  -- the anchor's bound, in the form `max C_A 0 X D^{1/15} L^{s_A}`
  have hanch : CA * (D : ℝ) ^ (2 * (3 / 2 : ℝ)) * L ^ sA ≤
      max CA 0 * (X * (D : ℝ) ^ (1 / 15 : ℝ) * L ^ sA) := by
    rw [hD3, ← mul_assoc]
    have : 0 ≤ X * (D : ℝ) ^ (1 / 15 : ℝ) * L ^ sA := by positivity
    nlinarith [le_max_left CA 0]
  by_cases hnear : G < (D : ℝ) ^ (-(7 / 15 : ℝ))
  · by_cases hsmall : D < D0
    · -- the anchor alone, `D < D₀`
      refine (hA D hD G hG hG1).trans (ENNReal.ofReal_le_ofReal (hanch.trans ?_))
      have hDD0 : (D : ℝ) ≤ D0 := by exact_mod_cast hsmall.le
      have hLP : L ^ sA ≤ P := pow_le_pow_div_log_two hL2 (le_trans (Nat.le_add_right _ _) hsA)
      have h1 : X * (D : ℝ) ^ (1 / 15 : ℝ) * L ^ sA ≤ X * D0 * P := by
        gcongr
        exact hD15.trans hDD0
      have h2' : max CA 0 * (X * D0 * P) ≤ (20000000 + max CA 0 * (D0 + 1) + max CS 0) * X * P := by
        have : 0 ≤ X * P := mul_nonneg hX0 hP0
        nlinarith [mul_nonneg hS0 this]
      calc max CA 0 * (X * (D : ℝ) ^ (1 / 15 : ℝ) * L ^ sA) ≤ max CA 0 * (X * D0 * P) :=
            mul_le_mul_of_nonneg_left h1 hA0
        _ ≤ _ := h2'
    · push Not at hsmall
      by_cases hfar : G < exp (-(D : ℝ) ^ c1)
      · -- the anchor alone, `G < exp(-D^{c₁})`
        refine (hA D hD G hG hG1).trans (ENNReal.ofReal_le_ofReal (hanch.trans ?_))
        have hlogG : log G < -(D : ℝ) ^ c1 := by
          have := Real.log_lt_log hG hfar
          rwa [Real.log_exp] at this
        have hLc : (D : ℝ) ^ c1 ≤ L := by
          rw [hLdef, Real.log_div (by positivity) hG.ne']
          have : 0 ≤ log (2 * (D : ℝ)) := Real.log_nonneg (by linarith)
          linarith
        have hDc1 : 1 ≤ (D : ℝ) ^ c1 := Real.one_le_rpow hD' hc1.le
        have hL1 : 1 ≤ L := hDc1.trans hLc
        have hkr : 1 / (15 * c1) ≤ (k : ℝ) := Nat.le_ceil _
        have hD15k : (D : ℝ) ^ (1 / 15 : ℝ) ≤ L ^ k := by
          have he : (1 / 15 : ℝ) = c1 * (1 / (15 * c1)) := by field_simp
          rw [he, Real.rpow_mul hD0'.le]
          calc ((D : ℝ) ^ c1) ^ (1 / (15 * c1)) ≤ L ^ (1 / (15 * c1)) :=
                Real.rpow_le_rpow (by positivity) hLc (by positivity)
            _ ≤ L ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hkr
            _ = L ^ k := Real.rpow_natCast _ _
        have hLP : L ^ (sA + k) ≤ P := pow_le_pow_div_log_two hL2 hsA
        have h1 : X * (D : ℝ) ^ (1 / 15 : ℝ) * L ^ sA ≤ X * P := by
          calc X * (D : ℝ) ^ (1 / 15 : ℝ) * L ^ sA ≤ X * L ^ k * L ^ sA := by gcongr
            _ = X * L ^ (sA + k) := by rw [pow_add]; ring
            _ ≤ X * P := by gcongr
        have : 0 ≤ X * P := mul_nonneg hX0 hP0
        calc max CA 0 * (X * (D : ℝ) ^ (1 / 15 : ℝ) * L ^ sA) ≤ max CA 0 * (X * P) :=
              mul_le_mul_of_nonneg_left h1 hA0
          _ ≤ _ := by nlinarith [mul_nonneg hS0 this, mul_nonneg (mul_nonneg hA0 hD00) this]
      · -- the stage of the middle range
        push Not at hfar
        refine (hS D hsmall hD G hG hG1 hfar hnear).trans (ENNReal.ofReal_le_ofReal ?_)
        have hLP : L ^ sS ≤ P := pow_le_pow_div_log_two hL2 hsS
        have : 0 ≤ X * P := mul_nonneg hX0 hP0
        calc CS * X * L ^ sS ≤ max CS 0 * X * P := by
              have h1 : X * L ^ sS ≤ X * P := by gcongr
              have h3 : 0 ≤ X * L ^ sS := by positivity
              nlinarith [le_max_left CS 0]
          _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hA0 hD00) this]
  · -- the near learner, `G ≥ D^{-7/15}`
    push Not at hnear
    refine (octavePriceN_le_near hD hG hG1).trans (ENNReal.ofReal_le_ofReal ?_)
    set y := (D : ℝ) ^ (-(7 / 15 : ℝ)) with hy
    have hy0 : 0 < y := by positivity
    have hXy : X * (y * y) = (D : ℝ) ^ 2 := by
      rw [hX, hy, ← Real.rpow_add hD0', ← Real.rpow_add hD0']
      norm_num
    have hDG : (D : ℝ) ^ 2 / G ^ 2 ≤ X := by
      rw [div_le_iff₀ (by positivity), ← hXy, sq]
      gcongr
    have : 0 ≤ X * P := mul_nonneg hX0 hP0
    calc 20000000 * (D : ℝ) ^ 2 / G ^ 2 = 20000000 * ((D : ℝ) ^ 2 / G ^ 2) := by ring
      _ ≤ 20000000 * X := by gcongr
      _ ≤ 20000000 * X * P := by nlinarith
      _ ≤ _ := by nlinarith [mul_nonneg hS0 this, mul_nonneg (mul_nonneg hA0 hD00) this]

/-- **Theorem 1.1 of the paper from the three ranges**: the anchor alone at the exponent `3/2` and the stage of the
middle range give the frozen statement, through the equivalence. -/
theorem theoremOct30_of_ranges {CA CS c1 : ℝ} {sA sS D0 : ℕ} (hc1 : 0 < c1)
    (hA : OctaveBoundN (3 / 2) CA sA) (hS : StageRangeBound c1 D0 CS sS) : TheoremOct30 :=
  theoremOct30_iff.2 ⟨_, _, regretBound_of_octaveBound (by norm_num) (octaveBound_of_ranges hc1 hA hS)⟩

end BcoDim.Oct30
