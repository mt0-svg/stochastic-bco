/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Spec.Orders
public import BcoDim.Main.Asymp

@[expose] public section

/-!
# The level and the anchor's logarithm
-/

open Real

namespace BcoDim.Main.Orders

/-- The level is positive and `C₁ h ≤ 1` on the range. -/
theorem levelSpec : LevelSpec := by
  intro I hI
  have hpow := Inputs.eventually_polylog_le (I := I) hI.c1_pos hI.g_pos.le (I.A.C1 / I.A.hDen)
    ((I.E.k : ℝ) - (I.E.g : ℝ)) 0 0 (by push_cast; linarith [hI.k_lt_g])
  obtain ⟨N, hN⟩ := hpow.and (Inputs.eventually_n_ge (I := I) 1)
  refine ⟨N, fun n hn G hG => ?_⟩
  obtain ⟨hp, hn1⟩ := hN n hn G hG
  have hn1' : 1 ≤ n := hn1
  simp only [pow_zero, mul_one, Real.rpow_zero] at hp
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : 0 < (n:ℝ) ^ (I.E.k : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hC : 0 ≤ I.A.C1 / I.A.hDen := div_nonneg hI.abs.C1_pos.le hI.abs.hDen_pos.le
  have e : (n:ℝ) ^ ((I.E.k : ℝ) - (I.E.g : ℝ)) = (n:ℝ) ^ (I.E.k : ℝ) * (n:ℝ) ^ (-(I.E.g : ℝ)) := by
    rw [← Real.rpow_add hnpos, sub_eq_add_neg]
  have hG2 : G ≤ (n:ℝ) ^ (-(I.E.g : ℝ)) := hG.2
  show 0 < (n:ℝ) ^ (I.E.k : ℝ) * G / I.A.hDen ∧ I.A.C1 * ((n:ℝ) ^ (I.E.k : ℝ) * G / I.A.hDen) ≤ 1
  refine ⟨div_pos (mul_pos hx hG.G_pos) hI.abs.hDen_pos, ?_⟩
  have h1 : I.A.C1 * ((n:ℝ) ^ (I.E.k : ℝ) * G / I.A.hDen) = (I.A.C1 / I.A.hDen) * ((n:ℝ) ^ (I.E.k : ℝ) * G) := by
    ring
  have h2 : (I.A.C1 / I.A.hDen) * ((n:ℝ) ^ (I.E.k : ℝ) * G) ≤
      (I.A.C1 / I.A.hDen) * ((n:ℝ) ^ (I.E.k : ℝ) * (n:ℝ) ^ (-(I.E.g : ℝ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG2 hx.le) hC
  rw [e] at hp
  rw [h1]
  exact h2.trans hp

/-- The logarithm of the anchor's ratio `2n/h₁` with `h₁ = C₁ n^k G/(2 hDen)`. -/
theorem level_log_identity {n k G C1 hDen : ℝ} (hn : 0 < n) (hG : 0 < G) (hC1 : 0 < C1) (hD : 0 < hDen) :
    log (2 * n / (C1 * (n ^ k * G / hDen) / 2)) = log (4 * hDen / C1) - k * log n + log (n / G) := by
  have hnk : 0 < n ^ k := Real.rpow_pos_of_pos hn k
  have h4 : (0:ℝ) < 4 * hDen / C1 := div_pos (by linarith) hC1
  have hm : (0:ℝ) < n ^ k * G := mul_pos hnk hG
  have hC1' : C1 ≠ 0 := hC1.ne'
  have hD' : hDen ≠ 0 := hD.ne'
  have hnk' : n ^ k ≠ 0 := hnk.ne'
  have hG' : G ≠ 0 := hG.ne'
  have e : 2 * n / (C1 * (n ^ k * G / hDen) / 2) = (4 * hDen / C1) * n / (n ^ k * G) := by
    field_simp
    ring
  rw [e, Real.log_div (mul_pos h4 hn).ne' hm.ne', Real.log_mul h4.ne' hn.ne', Real.log_mul hnk.ne' hG.ne',
    Real.log_rpow hn, Real.log_div hn.ne' hG.ne']
  ring

/-- The bounds on the anchor's logarithm, from `4|c| ≤ log n`, `log n ≤ ℓ`, `1 ≤ ℓ` and `0 < k ≤ 1/4`. -/
theorem level_anchor_bounds {k c L ℓ : ℝ} (hk : 0 < k) (hk4 : k ≤ 1 / 4) (hL : 4 * |c| ≤ L) (hℓL : L ≤ ℓ)
    (hℓ1 : 1 ≤ ℓ) : 1 ≤ ℓ ∧ ℓ / 2 ≤ c - k * L + ℓ ∧ c - k * L + ℓ ≤ 2 * ℓ := by
  have hL0 : 0 ≤ L := by linarith [abs_nonneg c]
  have hkL : k * L ≤ 1 / 4 * L := mul_le_mul_of_nonneg_right hk4 hL0
  have hkL0 : 0 ≤ k * L := mul_nonneg hk.le hL0
  have hc1 := neg_abs_le c
  have hc2 := le_abs_self c
  refine ⟨hℓ1, ?_, ?_⟩ <;> linarith [abs_nonneg c]

/-- The anchor's logarithm is between `ℓ/2` and `2ℓ`. -/
theorem anchorLogSpec : AnchorLogSpec := by
  intro I hI
  have hev := (Inputs.eventually_log_ge (I := I) (4 * |log (4 * I.A.hDen / I.A.C1)|)).and
    (Inputs.eventually_n_ge (I := I) 3)
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn G hG => ?_⟩
  obtain ⟨hL, hn3⟩ := hN n hn G hG
  have hL' : 4 * |log (4 * I.A.hDen / I.A.C1)| ≤ log (n : ℝ) := hL
  have hn3' : 3 ≤ n := hn3
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hG0 : 0 < G := hG.G_pos
  have hL0 : 0 ≤ log (n : ℝ) := le_trans (by positivity) hL'
  have hℓ1 : 1 ≤ log ((n : ℝ) / G) := hG.one_le_ell hI.g_pos.le hn3'
  have hℓL : log (n : ℝ) ≤ log ((n : ℝ) / G) := by
    have := hG.le_ell (show 1 ≤ n by omega)
    nlinarith [mul_nonneg hI.g_pos.le hL0]
  have hid := level_log_identity (k := (I.E.k : ℝ)) hnpos hG0 hI.abs.C1_pos hI.abs.hDen_pos
  show 1 ≤ log ((n : ℝ) / G) ∧
    log ((n : ℝ) / G) / 2 ≤ log (2 * (n : ℝ) / (I.A.C1 * ((n : ℝ) ^ (I.E.k : ℝ) * G / I.A.hDen) / 2)) ∧
    log (2 * (n : ℝ) / (I.A.C1 * ((n : ℝ) ^ (I.E.k : ℝ) * G / I.A.hDen) / 2)) ≤ 2 * log ((n : ℝ) / G)
  rw [hid]
  exact level_anchor_bounds hI.k_pos hI.k_le hL' hℓL hℓ1

end BcoDim.Main.Orders
