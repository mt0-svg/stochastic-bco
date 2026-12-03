/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSAsymp
public import BcoDim.Oct30.Count.RegimeBounds

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the parameters `P'_j` of the inner octaves and their regime

Inner octave `j ≤ 11` runs Theorem 6.3 of the paper in dimension `n = D` on `ψ = Ψ/c_ψ` at
the accuracy `G'_j/c_ψ` (`sGj`), the probe scale `s = 1/(80·2^{11})`, the depth `D_j = 3^j D_0`, the padding `R_1`,
`C_L = √2` (`sLoss_lip`), `C_pad = 1124`, and the stage constants `C₀ = max(25, 25 log(250 C_L R/(G n^{1/2})))`,
`M = max(6, ⌈log(40000 r)⌉)`, `B₀ = ⌈n^{3/4}⌉` that `regime_of_bounds` reads verbatim.

`sP_regime`: from a dimension that depends on `k`, `C` and `a` alone, in the range `exp(-D^{c₁}) ≤ G`,
`κ₂ G < D^{-7/16}` of Case S, `Regime P'_j` holds at every `j ≤ 11`.
-/

open Real

namespace BcoDim.Oct30.Count

open Anchor

/-- `C₀ = max(25, 25 log(250 C_L R/(G n^{1/2})))`. -/
noncomputable def sC0 (CL R G : ℝ) (n : ℕ) : ℝ := max 25 (25 * log (250 * CL * R / (G * √(n : ℝ))))

/-- `M = max(6, ⌈log(40000 r)⌉)`. -/
noncomputable def sM (r : ℝ) : ℕ := max 6 ⌈log (40000 * r)⌉₊

/-- The parameters `P'_j` of inner octave `j`. -/
noncomputable def sP (k : LGConst) (C : ℝ) (a : ℕ) (D : ℕ) (G : ℝ) (j : ℕ) : OctParams where
  n := D
  G := sGj D G j / sC
  s := sS
  D := sDj k D G j
  R := sR1 k C a D G
  C0 := sC0 (√2) (sR1 k C a D G) (sGj D G j / sC) D
  M := sM (sDj k D G j / sR1 k C a D G)
  B0 := ⌈(D : ℝ) ^ (3 / 4 : ℝ)⌉₊
  CL := √2
  Cpad := sCpad

lemma sCpad_ge : 160 * √5 * π ≤ sCpad := by
  have h5 : √(5 : ℝ) ≤ 2.23607 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hπ := Real.pi_lt_d4
  have h50 : 0 ≤ √(5 : ℝ) := Real.sqrt_nonneg _
  unfold sCpad
  nlinarith [Real.pi_pos]

lemma sC0_ge (CL R G : ℝ) (n : ℕ) : 25 ≤ sC0 CL R G n := le_max_left _ _

lemma sC0_ge' (CL R G : ℝ) (n : ℕ) : 25 * log (250 * CL * R / (G * √(n : ℝ))) ≤ sC0 CL R G n :=
  le_max_right _ _

lemma sM_ge (r : ℝ) : 6 ≤ sM r := le_max_left _ _

lemma sM_ge' (r : ℝ) : log (40000 * r) ≤ sM r := by
  have h : ⌈log (40000 * r)⌉₊ ≤ sM r := le_max_right _ _
  exact (Nat.le_ceil _).trans (by exact_mod_cast h)

/-- **The regime of the inner octaves.** -/
theorem sP_regime (k : LGConst) (hk : k.Valid) (C : ℝ) (a : ℕ) :
    ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, 0 < G → topKappa2 D * G < (D : ℝ) ^ (-(7 / 16 : ℝ)) →
      exp (-(D : ℝ) ^ sC1 a) ≤ G → ∀ j ≤ 11, Regime (sP k C a D G j) := by
  obtain ⟨n0, hn0⟩ := regime_of_bounds 1
  obtain ⟨N1, hN1⟩ := caseSRegime_asymp k hk C a
  refine ⟨max (max n0 N1) ⌈(10 : ℝ) ^ 32⌉₊, fun D hD G hG hS hGe j hj => ?_⟩
  have d0 : n0 ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD)
  have d1 : N1 ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD)
  have d32 : (10 : ℝ) ^ 32 ≤ D := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hD)
  obtain ⟨hs4, hR34, -, hRj, hDj, -, hr, hrs⟩ := hN1 D d1 G hG hS hGe j hj
  have HN := caseSNum d32 hG hS
  have hc := sC_bounds
  have hGj0 : 0 < sGj D G j / sC := by
    unfold sGj
    have := HN.kappa2
    have : (0 : ℝ) < sC := by linarith
    positivity
  have hGj1 : sGj D G j / sC ≤ 1 := by
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hk2 := HN.k2
    have hκ := HN.kappa2
    have h29 : sGj D G j ≤ 29 / 48 := by
      unfold sGj
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hsq : √(2 : ℝ) ≤ √2 := le_rfl
  refine hn0 (sP k C a D G j) d0 hGj0 hGj1 sS_pos sS_le_one hs4 (by show (0 : ℝ) < √2; positivity) hsq hR34 hRj ?_ ?_ ?_
    (sC0_ge' _ _ _ _) (sC0_ge _ _ _ _) (sM_ge _) (sM_ge' _) rfl sCpad_ge
  · show sDj k D G j ≤ 1 * (D : ℝ) ^ (6 / 5 : ℝ)
    rw [one_mul]
    exact hDj
  · show sDj k D G j / sR1 k C a D G ≤ 1 * (D : ℝ) ^ (6 / 25 : ℝ)
    rw [one_mul]
    exact hr
  · show (sDj k D G j / sR1 k C a D G) ^ 5 * sS ^ 2 ≤ 1 * (D : ℝ) ^ (49 / 50 : ℝ)
    rw [one_mul]
    exact hrs

end BcoDim.Oct30.Count
