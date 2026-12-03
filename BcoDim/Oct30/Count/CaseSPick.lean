/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSTop
public import BcoDim.Oct30.Count.CaseSPoly

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the depths of the tests, the repetitions, the lengths, the depth of the first frame

Case S: the numbers of a geometric value test and of a leader, chosen from the band
`W` of the test, the cap `b` of the bill of a point read and the confidence `δ`, so that the bill of the test is
uniform in the point read.

* `gL`, `gW`: the depth `L = ⌈log₂⌈2 max(b, W)/W⌉⌉` and the first half-width `w₀ = 2^L W/2`, so that
  `2 w₀/2^L = W` (`gW_hL`), `max(b, W) ≤ w₀ ≤ 2 max(b, W)` and `L ≤ 2^L ≤ 4 max(b, W)/W`;
  `geomCt_gW_le`: the bill of one test at these numbers;
* `rReps`, `mReps`, `reps_ok`: `R = max(1, ⌈log(2/δ)/log 4⌉)` repetitions and `m = 2 log(12 R (L + 1)/δ')` reads,
  so that `4^{-R} + 6 R (L + 1) e^{-m/2} ≤ δ` for `δ' ≤ δ`; `mDc`, `exp_mDc`: `m = 2 log(2 (L + 1)/ε)`, so that
  `2 (L + 1) e^{-m/2} = ε`;
* the lengths of the machines of Case S: `leaderMach_bbTest_bound`, `sLevM_bound`, `sChainM_bound`, `sTopM_bound`;
* `anchorD1_le`: the depth of a first frame at a level `h ≥ G/80` is at most `K_S' D ℓ²`, so `D₁ = topD1` is
  (`topD1_le_poly`).
-/

open MeasureTheory Real
open scoped ENNReal

namespace BcoDim.Oct30.Count

open Anchor

/-! ### The depth and the first half-width of a geometric test -/

/-- The depth of the geometric test of band `W` and cap `b`: `L = ⌈log₂⌈2 max(b, W)/W⌉⌉`. -/
noncomputable def gL (W b : ℝ) : ℕ := Nat.clog 2 ⌈2 * max b W / W⌉₊

/-- The first half-width `w₀ = 2^L W/2` of the geometric test of band `W` and cap `b`. -/
noncomputable def gW (W b : ℝ) : ℝ := 2 ^ gL W b * W / 2

section Geom

variable {W b : ℝ}

lemma gW_pos (hW : 0 < W) : 0 < gW W b := by unfold gW; positivity

lemma gW_hL (hW : 0 < W) : 2 * (gW W b / 2 ^ gL W b) = W := by
  unfold gW
  field_simp

lemma one_lt_ceil_gL (hW : 0 < W) : 1 < ⌈2 * max b W / W⌉₊ := by
  have h1 : W ≤ max b W := le_max_right _ _
  have h2 : (1 : ℝ) < 2 * max b W / W := by rw [lt_div_iff₀ hW]; linarith
  exact Nat.lt_ceil.2 (by exact_mod_cast h2)

lemma le_gW (hW : 0 < W) : max b W ≤ gW W b := by
  have h1 : (⌈2 * max b W / W⌉₊ : ℝ) ≤ (2 : ℝ) ^ gL W b := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) _
  have h2 := (Nat.le_ceil (2 * max b W / W)).trans h1
  rw [div_le_iff₀ hW] at h2
  unfold gW
  linarith

lemma gW_le (hW : 0 < W) : gW W b ≤ 2 * max b W := by
  have hn := one_lt_ceil_gL (b := b) hW
  have hpos : 0 < gL W b := Nat.clog_pos (by norm_num) hn
  have hp : 2 ^ (gL W b).pred < ⌈2 * max b W / W⌉₊ := Nat.pow_pred_clog_lt_self 2 hn
  have hp' : (2 : ℝ) ^ (gL W b).pred + 1 ≤ ⌈2 * max b W / W⌉₊ := by exact_mod_cast hp
  have hx0 : 0 ≤ 2 * max b W / W := by
    have : 0 < max b W := lt_of_lt_of_le hW (le_max_right _ _)
    positivity
  have hc := Nat.ceil_lt_add_one hx0
  have he : (2 : ℝ) ^ gL W b = 2 * 2 ^ (gL W b).pred := by
    rw [← pow_succ']
    congr 1
    exact (Nat.succ_pred_eq_of_pos hpos).symm
  have h3 : (2 : ℝ) ^ gL W b < 2 * (2 * max b W / W) := by rw [he]; linarith
  have h4 : (2 : ℝ) ^ gL W b * W < 2 * (2 * max b W) := by
    have := mul_lt_mul_of_pos_right h3 hW
    rwa [mul_assoc, div_mul_cancel₀ _ hW.ne'] at this
  unfold gW
  linarith

lemma two_pow_gL_le (hW : 0 < W) : (2 : ℝ) ^ gL W b ≤ 4 * max b W / W := by
  have h := gW_le (b := b) hW
  unfold gW at h
  rw [le_div_iff₀ hW]
  linarith

lemma gL_le (hW : 0 < W) : (gL W b : ℝ) ≤ 4 * max b W / W := by
  have h : (gL W b : ℝ) ≤ (2 : ℝ) ^ gL W b := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h.trans (two_pow_gL_le hW)

/-- **The bill of one geometric test** at the depth `gL W b` and the first half-width `gW W b`, for a cap `b ≥ 0`
and `lo + c ≥ 0`, with `B = max(b, W)`. -/
theorem geomCt_gW_le (hW : 0 < W) (hb : 0 ≤ b) {lo m c : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ lo + c) (δ : ℝ≥0∞) :
    geomCt lo (gW W b) m (gL W b) c b δ ≤
      ENNReal.ofReal (17 * m / W + 9 * max b W + 16 / 3 * m * (lo + c) / W ^ 2 + 4 * max b W * (lo + c) / W) +
        ENNReal.ofReal (16 * m / (3 * W ^ 2) + 4 * max b W / W + 1) * ENNReal.ofReal (max b W) * δ := by
  set B := max b W with hB
  set w0 := gW W b with hw0
  set L := gL W b with hL
  have hW0 : 0 < w0 := gW_pos hW
  have hBw : B ≤ w0 := le_gW hW
  have hwB : w0 ≤ 2 * B := gW_le hW
  have hWB : W ≤ B := le_max_right _ _
  have hbB : b ≤ B := le_max_left _ _
  have hLB : (L : ℝ) ≤ 4 * B / W := gL_le hW
  have ht : (2 : ℝ) ^ L = 2 * w0 / W := by rw [hw0, gW, ← hL]; field_simp
  have hb0 : max b 0 = b := max_eq_left hb
  have e1 : 4 / 3 * m * (lo + c) * ((2 : ℝ) ^ L) ^ 2 / w0 ^ 2 = 16 / 3 * m * (lo + c) / W ^ 2 := by
    rw [ht]; field_simp; ring
  have e2 : 8 * m * 2 ^ L / w0 = 16 * m / W := by rw [ht]; field_simp; ring
  have e3 : m * ((2 : ℝ) ^ (L + 1)) ^ 2 / (3 * w0 ^ 2) = 16 * m / (3 * W ^ 2) := by
    rw [pow_succ (2 : ℝ) L, ht]; field_simp; ring
  have t1 : (m / w0 ^ 2 + 1) * max b 0 ≤ m / W + B := by
    rw [hb0]
    have h1 : m / w0 ^ 2 * b ≤ m / W := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hW]
      have : b * W ≤ w0 ^ 2 := by
        rw [sq]
        exact mul_le_mul (hbB.trans hBw) (hWB.trans hBw) hW.le hW0.le
      nlinarith
    nlinarith
  have t4 : (L : ℝ) * (lo + c) ≤ 4 * B / W * (lo + c) := mul_le_mul_of_nonneg_right hLB hc
  unfold geomCt
  gcongr ENNReal.ofReal ?_ + ENNReal.ofReal ?_ * ENNReal.ofReal ?_ * _
  · rw [e1, e2]
    have : 4 * B / W * (lo + c) = 4 * B * (lo + c) / W := by ring
    have h17 : 0 ≤ m / W := by positivity
    have f1 : 17 * m / W = 17 * (m / W) := by ring
    have f2 : 16 * m / W = 16 * (m / W) := by ring
    linarith
  · rw [e3]
    linarith
  · rw [hb0]
    exact hbB

end Geom

/-! ### The repetitions and the reads -/

/-- The repetitions of a leader at confidence `δ`: `R = max(1, ⌈log(2/δ)/log 4⌉)`. -/
noncomputable def rReps (δ : ℝ) : ℕ := max 1 ⌈log (2 / δ) / log 4⌉₊

/-- The reads parameter of a geometric test of depth `L` repeated `R` times: `m = 2 log(12 R (L + 1)/δ)`. -/
noncomputable def mReps (R L : ℕ) (δ : ℝ) : ℝ := 2 * log (12 * R * (L + 1) / δ)

/-- The reads parameter of a geometric test of depth `L` at error `ε`: `m = 2 log(2 (L + 1)/ε)`. -/
noncomputable def mDc (L : ℕ) (ε : ℝ) : ℝ := 2 * log (2 * (L + 1) / ε)

lemma one_le_rReps (δ : ℝ) : 1 ≤ rReps δ := le_max_left _ _

lemma quarter_pow_rReps_le {δ : ℝ} (hδ : 0 < δ) : (1 / 4 : ℝ) ^ rReps δ ≤ δ / 2 := by
  have h4 : 0 < log 4 := Real.log_pos (by norm_num)
  have hR : log (2 / δ) / log 4 ≤ rReps δ :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈log (2 / δ) / log 4⌉₊)
  have hR' : log (2 / δ) ≤ log 4 * rReps δ := by rw [div_le_iff₀ h4] at hR; linarith
  have h4R : 2 / δ ≤ (4 : ℝ) ^ rReps δ := by
    rw [← Real.exp_log (by positivity : 0 < 2 / δ), ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_le_exp.2 hR'
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
  rw [div_le_iff₀ hδ] at h4R
  linarith

lemma rReps_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : (rReps δ : ℝ) ≤ log (2 / δ) + 1 := by
  have h4 : 1 ≤ log 4 := by
    have := Real.add_one_le_exp (1 : ℝ)
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hl : 0 ≤ log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hq : log (2 / δ) / log 4 ≤ log (2 / δ) := div_le_self hl h4
  unfold rReps
  rw [Nat.cast_max]
  refine max_le (by push_cast; linarith) ?_
  have := Nat.ceil_lt_add_one (div_nonneg hl (by linarith : (0 : ℝ) ≤ log 4))
  linarith

lemma exp_mReps {R L : ℕ} (hR : 1 ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    exp (-mReps R L δ / 2) = δ / (12 * R * (L + 1)) := by
  have hR0 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  unfold mReps
  rw [show -(2 * log (12 * R * (L + 1) / δ)) / 2 = -log (12 * R * (L + 1) / δ) by ring, Real.exp_neg,
    Real.exp_log (by positivity), inv_div]

lemma mReps_pos {R L : ℕ} (hR : 1 ≤ R) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : 0 < mReps R L δ := by
  have hR0 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  unfold mReps
  have : 1 < 12 * R * (L + 1) / δ := by
    rw [lt_div_iff₀ hδ]
    nlinarith
  have := Real.log_pos this
  linarith

/-- **The confidence of a repeated geometric test**: `4^{-R} + 6 R (L + 1) e^{-m/2} ≤ δ` at `R = rReps δ` and
`m = mReps R L δ'`, for `0 < δ' ≤ δ`. -/
theorem reps_ok {δ δ' : ℝ} (hδ' : 0 < δ') (h : δ' ≤ δ) (L : ℕ) :
    (1 / 4 : ℝ) ^ rReps δ + 6 * rReps δ * ((L + 1) * exp (-mReps (rReps δ) L δ' / 2)) ≤ δ := by
  have hδ : 0 < δ := lt_of_lt_of_le hδ' h
  have h1 := quarter_pow_rReps_le hδ
  have hR := one_le_rReps δ
  have hR0 : (1 : ℝ) ≤ rReps δ := by exact_mod_cast hR
  rw [exp_mReps hR hδ']
  have e : 6 * (rReps δ : ℝ) * ((L + 1) * (δ' / (12 * rReps δ * (L + 1)))) = δ' / 2 := by
    field_simp
    ring
  rw [e]
  linarith

lemma exp_mDc (L : ℕ) {ε : ℝ} (hε : 0 < ε) : exp (-mDc L ε / 2) = ε / (2 * (L + 1)) := by
  unfold mDc
  rw [show -(2 * log (2 * (L + 1) / ε)) / 2 = -log (2 * (L + 1) / ε) by ring, Real.exp_neg,
    Real.exp_log (by positivity), inv_div]

lemma mDc_pos (L : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : 0 < mDc L ε := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  unfold mDc
  have : 1 < 2 * (L + 1) / ε := by
    rw [lt_div_iff₀ hε]
    nlinarith
  have := Real.log_pos this
  linarith

/-- `2 (L + 1) e^{-m/2} = ε` in `ℝ≥0∞` at `m = mDc L ε`. -/
lemma dc_eq (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    2 * ((L : ℝ≥0∞) + 1) * ENNReal.ofReal (exp (-mDc L ε / 2)) = ENNReal.ofReal ε := by
  rw [exp_mDc L hε]
  have e : (2 : ℝ≥0∞) * ((L : ℝ≥0∞) + 1) = ENNReal.ofReal (2 * (L + 1)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [e, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-! ### The lengths of the machines of Case S -/

section Bound

variable {Θ : Type} [MeasurableSpace Θ] {d : ℕ}

lemma leaderMach_bbTest_bound (PAtt : PMachine Θ (Euc d) Unit (Euc d)) (VP : VTestPar) {lam : Θ → ℝ}
    (hlam : Measurable lam) {lead : Θ → Set (Euc d)} (hlead : MeasurableSet {p : Θ × Euc d | p.2 ∈ lead p.1})
    (y0 : Euc d) (R : ℕ) :
    (leaderMach PAtt (bbTest VP hlam hlead) hlead y0 R).bound = R * (PAtt.bound + VP.N) := by
  show 0 + (PMachine.iterM (pLrRound PAtt (bbTest VP hlam hlead)) R).bound + 0 = _
  rw [pIterM_bound]
  show 0 + R * max 0 (PAtt.bound + max VP.N 0) + 0 = _
  simp

lemma levMach_bound (Oct : Machine (Euc d) (Θ × (Euc d × Euc d)) (Euc d)) {lam : Θ → ℝ} (hlam : Measurable lam)
    (ρ : ℝ) (VP : VTestPar) (M : ℕ) : (levMach Oct hlam ρ VP M).bound = M * (Oct.bound + VP.N) := by
  unfold levMach
  rw [leaderMach_bbTest_bound]
  rfl

end Bound

variable {D : ℕ}

lemma sLevM_bound (k : LGConst) (C : ℝ) (a : ℕ) (G : ℝ) (Q : SLevPar D) (j : ℕ) (hτ : 0 < (sP k C a D G j).τ0) :
    (sLevM k C a G Q j hτ).bound =
      Q.M * ((sP k C a D G j).K * (Q.St.bound + ((sP k C a D G j).Ntot + 1) *
        (Q.R * (Q.T + (sOVP D (sGj D G j / sC) Q.w0 Q.m Q.Lt).N))) + 2 * finT (sP k C a D G j) +
        (sVP D G Q j).N) := by
  unfold sLevM
  rw [levMach_bound]
  congr 2
  show (octFP _ _ _ hτ).bound = _
  rw [octFP_bound, show (sOJ k G Q.B Q.T j Q.w0 Q.m Q.Lt Q.R).bound =
    Q.R * (Q.T + (sOVP D (sGj D G j / sC) Q.w0 Q.m Q.Lt).N) from sOracle_bound _ _ _ _ _ _ _ _ _ _ _]
  rfl

lemma sChainM_bound (k : LGConst) (C : ℝ) (a : ℕ) (G : ℝ) (Q : ℕ → SLevPar D)
    (hτ : ∀ j, 0 < (sP k C a D G j).τ0) :
    ∀ J, (sChainM k C a G Q hτ J).bound = ∑ j ∈ Finset.range (J + 1), (sLevM k C a G (Q j) j (hτ j)).bound
  | 0 => by
    show (sLevM k C a G (Q 0) 0 (hτ 0)).bound = _
    simp
  | J + 1 => by
    show (sChainM k C a G Q hτ J).bound + max (sLevM k C a G (Q (J + 1)) (J + 1) (hτ (J + 1))).bound 0 = _
    rw [sChainM_bound k C a G Q hτ J, Finset.sum_range_succ _ (J + 1)]
    simp

lemma sTopM_bound (k : LGConst) (C : ℝ) (a : ℕ) (G : ℝ) (S : STopPar D) (hτ : ∀ j, 0 < (sP k C a D G j).τ0) :
    (sTopM k C a G S hτ).bound =
      S.R * (∑ j ∈ Finset.range 12, (sLevM k C a G (S.Q j) j (hτ j)).bound + (sTopVP D G S).N) := by
  unfold sTopM
  rw [leaderMach_bbTest_bound]
  congr 2
  show (sChainM k C a G S.Q hτ 11).bound = _
  rw [sChainM_bound]

/-! ### The depth of a first frame -/

/-- `A_k' = m (log(6400 (C_hor⁺ + 3))/log 2 + 61)`, the constant of `L_P ≤ A_k' ℓ` at a level `h ≥ G/80`. -/
noncomputable def kA1 (k : LGConst) : ℝ := k.m * (log (6400 * (max k.Chor 0 + 3)) / log 2 + 61)

/-- `K_S' = (2 C_F)^{1/2} A_k'²`. -/
noncomputable def kS1 (k : LGConst) : ℝ := √(2 * k.CF) * kA1 k ^ 2

section D1

variable {G h : ℝ} (hD : 2 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) (hh : G / 80 ≤ h) (hh1 : h ≤ 1)
include hD hG hG1 hh hh1

lemma log_two_D_div_le : 0 ≤ log (2 * D / h) ∧ log (2 * D / h) ≤ 7 * sEll D G := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hl := one_le_sEll hD hG hG1
  constructor
  · refine Real.log_nonneg ?_
    rw [le_div_iff₀ hh0]
    linarith
  · have e1 : 2 * (D : ℝ) / h ≤ 80 * (2 * D / G) := by
      rw [div_le_iff₀ hh0]
      have e : 80 * (2 * (D : ℝ) / G) * (G / 80) = 2 * D := by field_simp
      calc 2 * (D : ℝ) = 80 * (2 * D / G) * (G / 80) := e.symm
        _ ≤ 80 * (2 * D / G) * h := mul_le_mul_of_nonneg_left hh (by positivity)
    have e2 : log (2 * (D : ℝ) / h) ≤ log 80 + sEll D G := by
      rw [sEll, ← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) e1
    have h80 : log 80 ≤ 6 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.add_one_le_exp (6 : ℝ)
      have h2 : (2.7 : ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith
      have h6 : exp 6 = exp 1 ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h6]
      nlinarith [pow_le_pow_left₀ (by norm_num) h2 6]
    linarith

lemma anchorHorizon_le' (k : LGConst) :
    (anchorHorizon k D h : ℝ) ≤ max k.Chor 0 * (6400 * (D : ℝ) ^ 3 * (7 * sEll D G) ^ 8 / G ^ 2) + 1 := by
  obtain ⟨l0, l1⟩ := log_two_D_div_le hD hG hG1 hh hh1
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hc := ceil_le_max_add_one (k.Chor * (D : ℝ) ^ 3 * log (2 * D / h) ^ 8 / h ^ 2)
  unfold anchorHorizon
  refine hc.trans (add_le_add ?_ le_rfl)
  have hx : 0 ≤ (D : ℝ) ^ 3 * log (2 * D / h) ^ 8 / h ^ 2 := by positivity
  have hb : (D : ℝ) ^ 3 * log (2 * D / h) ^ 8 / h ^ 2 ≤ 6400 * (D : ℝ) ^ 3 * (7 * sEll D G) ^ 8 / G ^ 2 := by
    have hp : log (2 * D / h) ^ 8 ≤ (7 * sEll D G) ^ 8 := pow_le_pow_left₀ l0 l1 8
    have hq : 1 / h ^ 2 ≤ 6400 / G ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (D : ℝ) ^ 3 * log (2 * D / h) ^ 8 / h ^ 2 = (D : ℝ) ^ 3 * log (2 * D / h) ^ 8 * (1 / h ^ 2) := by ring
      _ ≤ (D : ℝ) ^ 3 * (7 * sEll D G) ^ 8 * (6400 / G ^ 2) := by gcongr
      _ = 6400 * (D : ℝ) ^ 3 * (7 * sEll D G) ^ 8 / G ^ 2 := by ring
  rcases le_total k.Chor 0 with hC | hC
  · rw [max_eq_right hC]
    have : k.Chor * (D : ℝ) ^ 3 * log (2 * D / h) ^ 8 / h ^ 2 ≤ 0 := by
      have : k.Chor * ((D : ℝ) ^ 3 * log (2 * D / h) ^ 8 / h ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC hx
      calc _ = k.Chor * ((D : ℝ) ^ 3 * log (2 * D / h) ^ 8 / h ^ 2) := by ring
        _ ≤ 0 := this
    rw [max_eq_right this]
    simp
  · rw [max_eq_left hC]
    have e : k.Chor * (D : ℝ) ^ 3 * log (2 * D / h) ^ 8 / h ^ 2 =
        k.Chor * ((D : ℝ) ^ 3 * log (2 * D / h) ^ 8 / h ^ 2) := by ring
    rw [e]
    exact max_le (mul_le_mul_of_nonneg_left hb hC) (by positivity)

/-- `1 ≤ L_P ≤ A_k' ℓ` for an anchor at a level `h ≥ G/80`. -/
lemma anchorLP_bounds (k : LGConst) (hk : k.Valid) :
    1 ≤ (anchorPar k D (anchorHorizon k D h)).LP ∧ (anchorPar k D (anchorHorizon k D h)).LP ≤ kA1 k * sEll D G := by
  set T := anchorHorizon k D h
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hm : (6 : ℝ) ≤ k.m := by exact_mod_cast hk.R3
  have hsq : √(D : ℝ) ≤ D := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hLP : (anchorPar k D T).LP = k.m * log (max (max 2 (T : ℝ)) (max (D : ℝ) √(D : ℝ))) := by
    show log ((max (max 2 (T : ℝ)) (max (D : ℝ) √(D : ℝ))) ^ k.m) = _
    rw [Real.log_pow]
  set Mx := max (max 2 (T : ℝ)) (max (D : ℝ) √(D : ℝ)) with hMx
  have h2 : 2 ≤ Mx := le_trans (le_max_left _ _) (le_max_left _ _)
  have hl2 := Real.log_two_gt_d9
  have hlM : log 2 ≤ log Mx := Real.log_le_log (by norm_num) h2
  rw [hLP]
  constructor
  · nlinarith
  have hT := anchorHorizon_le' hD hG hG1 hh hh1 k
  set ℓ := sEll D G with hℓ
  have hℓ1 := one_le_sEll hD hG hG1
  set P0 := 6400 * (D : ℝ) ^ 3 * (7 * ℓ) ^ 8 / G ^ 2 with hP0
  have h7ℓ : 1 ≤ 7 * ℓ := by linarith
  have hP0D : 4 * (D : ℝ) ≤ P0 := by
    have a1 : (D : ℝ) ≤ D ^ 3 := le_self_pow₀ hD1 (by norm_num)
    have a2 : 1 ≤ (7 * ℓ) ^ 8 := one_le_pow₀ h7ℓ
    have a3 : 1 ≤ 1 / G ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have : 6400 * (D : ℝ) * 1 * 1 ≤ 6400 * (D : ℝ) ^ 3 * (7 * ℓ) ^ 8 * (1 / G ^ 2) := by gcongr
    calc 4 * (D : ℝ) ≤ 6400 * D * 1 * 1 := by nlinarith
      _ ≤ 6400 * (D : ℝ) ^ 3 * (7 * ℓ) ^ 8 * (1 / G ^ 2) := this
      _ = P0 := by rw [hP0]; ring
  have hMle : Mx ≤ (max k.Chor 0 + 3) * P0 := by
    have hC0 : 0 ≤ max k.Chor 0 := le_max_right _ _
    have hT' : (T : ℝ) ≤ max k.Chor 0 * P0 + 1 := hT
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> nlinarith
  have hP0pos : 0 < P0 := lt_of_lt_of_le (by linarith) hP0D
  have hlogM : log Mx ≤ log (6400 * (max k.Chor 0 + 3)) + 61 * ℓ := by
    have hC3 : 0 < max k.Chor 0 + 3 := by have := le_max_right k.Chor 0; linarith
    refine (Real.log_le_log (by linarith) hMle).trans ?_
    rw [Real.log_mul hC3.ne' hP0pos.ne']
    have eP : log P0 = log 6400 + 3 * log D + 8 * log (7 * ℓ) + 2 * log (1 / G) := by
      rw [hP0, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, one_div,
        Real.log_inv]
      push_cast
      ring
    rw [eP, Real.log_mul (by norm_num) hC3.ne']
    have b1 := log_D_le_sEll (show 1 ≤ D by omega) hG hG1
    have b2 := log_inv_G_le_sEll (show 1 ≤ D by omega) hG
    have b3 : log (7 * ℓ) ≤ 7 * ℓ := Real.log_le_self (by linarith)
    linarith
  have hk0 : 0 ≤ log (6400 * (max k.Chor 0 + 3)) := by
    refine Real.log_nonneg ?_
    have := le_max_right k.Chor 0
    linarith
  have hlog2 : 0 < log 2 := by linarith
  have hℓ2 := log_two_le_sEll (show 1 ≤ D by omega) hG hG1
  have hc : log (6400 * (max k.Chor 0 + 3)) ≤ log (6400 * (max k.Chor 0 + 3)) / log 2 * ℓ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hℓ2 hk0
  unfold kA1
  calc k.m * log Mx ≤ k.m * (log (6400 * (max k.Chor 0 + 3)) + 61 * ℓ) :=
        mul_le_mul_of_nonneg_left hlogM (by linarith)
    _ ≤ k.m * (log (6400 * (max k.Chor 0 + 3)) / log 2 * ℓ + 61 * ℓ) := by gcongr
    _ = k.m * (log (6400 * (max k.Chor 0 + 3)) / log 2 + 61) * ℓ := by ring

/-- **The depth of a first frame** at a level `h ≥ G/80`: `D₁ ≤ K_S' D ℓ²`. -/
theorem anchorD1_le (k : LGConst) (hk : k.Valid) :
    (anchorPar k D (anchorHorizon k D h)).D1 ≤ kS1 k * D * sEll D G ^ 2 := by
  obtain ⟨hL1, hL2⟩ := anchorLP_bounds hD hG hG1 hh hh1 k hk
  set LP := (anchorPar k D (anchorHorizon k D h)).LP with hLP
  have hl := one_le_sEll hD hG hG1
  have hCF : 1 ≤ k.CF := hk.pos.2.2
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hA : 1 ≤ kA1 k * sEll D G := hL1.trans hL2
  have hsq : (anchorPar k D (anchorHorizon k D h)).D1 = √(2 * (k.CF * (D : ℝ) ^ 2 * LP ^ 3)) := rfl
  have hr : 0 ≤ kS1 k * D * sEll D G ^ 2 := by
    unfold kS1
    positivity
  rw [hsq]
  refine Real.sqrt_le_iff.2 ⟨hr, ?_⟩
  have h3 : LP ^ 3 ≤ (kA1 k * sEll D G) ^ 3 := pow_le_pow_left₀ (by linarith) hL2 3
  have h34 : (kA1 k * sEll D G) ^ 3 ≤ (kA1 k * sEll D G) ^ 4 := pow_le_pow_right₀ hA (by norm_num)
  have e : (kS1 k * D * sEll D G ^ 2) ^ 2 = 2 * k.CF * (D : ℝ) ^ 2 * (kA1 k * sEll D G) ^ 4 := by
    unfold kS1
    rw [show (√(2 * k.CF) * kA1 k ^ 2 * D * sEll D G ^ 2) ^ 2 =
      √(2 * k.CF) ^ 2 * (D : ℝ) ^ 2 * (kA1 k * sEll D G) ^ 4 by ring, Real.sq_sqrt (by linarith)]
  rw [e]
  have : k.CF * (D : ℝ) ^ 2 * LP ^ 3 ≤ k.CF * (D : ℝ) ^ 2 * (kA1 k * sEll D G) ^ 4 :=
    mul_le_mul_of_nonneg_left (h3.trans h34) (by positivity)
  linarith

end D1

/-- `D₁ ≤ K_S' D ℓ²` for the first frame of the top octave. -/
theorem topD1_le_poly {k : LGConst} (hk : k.Valid) (hD : 2 ≤ D) {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1)
    (hh1 : topH1 D G ≤ 1) : topD1 k D G ≤ kS1 k * D * sEll D G ^ 2 := by
  have hκ : 1 ≤ topKappa D := by
    unfold topKappa
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ D by omega)) (by norm_num)
  have hh : G / 80 ≤ topH1 D G := by
    unfold topH1
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    nlinarith
  exact anchorD1_le hD hG hG1 hh hh1 k hk

end BcoDim.Oct30.Count
