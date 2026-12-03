/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSNumbers

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the parameters of the inner octaves in monomials of `u`, `Λ` and `1/w`

Case S, the price: every number of Case S bounded by a constant times `u^p Λ^q/w^r`
(`sMon`), `u = D^{1/8}` (`sU8`), `Λ = log Y`, `Y = 2D/(δ_L G)`, `w = κ₂ G`, on the range of Case S (`SRange`), the
constant depending on `k`, `C`, `a` (and on the constants of the regret bound of exponent `s`) alone.

* the calculus: `sMon_mul`, `sMon_add`, `SRange.sMon_mono`, `SRange.w_mul_sMon`, `SRange.sMon_div_Y`;
* the atoms: `D = u^8`, `D^{7/8} = u^7`, `D^{1/2} = u^4`, `D^{3/2} = u^12`, `D^{3/4} = u^6`, `κ₃ = u^3`,
  `1 ≤ Λ`, `ℓ ≤ Λ`, and `u, Λ, 1/w, 1/δ_L ≤ Y`, so a logarithm of a monomial is at most a constant times `Λ`;
* the inner octave `P'_j`: `r_j = D_j/R_1 ≤ K_9 K_S u Λ²`, `100 ≤ r_j`, `K ≤ 12 r_j`, `N_tot ≤ 400000 r_j²`,
  `C₀ ≤ c Λ`, `M ≤ c Λ`, `T ≤ c u^{22} Λ^{2a+5}/w²`, the plays of a stage and the length of the final stage,
  `w/777 ≤ G''_j ≤ 3 w`.
-/

open MeasureTheory Real
open scoped ENNReal

namespace BcoDim.Oct30.Count

open Anchor

variable {D : ℕ}

/-- `u = D^{1/8}`. -/
noncomputable def sU8 (D : ℕ) : ℝ := (D : ℝ) ^ (1 / 8 : ℝ)

/-- The monomial `A u^p Λ^q/w^r` at `(D, G, δ_L)`: `Λ = log Y`, `w = κ₂ G`. -/
noncomputable def sMon (D : ℕ) (G δL A : ℝ) (p q r : ℕ) : ℝ :=
  A * sU8 D ^ p * log (sY D G δL) ^ q / (topKappa2 D * G) ^ r

lemma sMon_mul (G δL A A' : ℝ) (p q r p' q' r' : ℕ) :
    sMon D G δL A p q r * sMon D G δL A' p' q' r' = sMon D G δL (A * A') (p + p') (q + q') (r + r') := by
  unfold sMon
  rw [div_mul_div_comm, pow_add, pow_add, pow_add]
  ring

lemma sMon_add (G δL A A' : ℝ) (p q r : ℕ) :
    sMon D G δL A p q r + sMon D G δL A' p q r = sMon D G δL (A + A') p q r := by
  unfold sMon
  ring

section Atoms

variable {k : LGConst} {C : ℝ} {a : ℕ} {G δL : ℝ} (R : SRange k C a D G δL)
include R

lemma SRange.D_one : (1 : ℝ) ≤ D := by exact_mod_cast R.D1

lemma SRange.one_le_u : 1 ≤ sU8 D := Real.one_le_rpow R.D_one (by norm_num)

lemma SRange.u_pow (n : ℕ) : sU8 D ^ n = (D : ℝ) ^ ((n : ℝ) / 8) := by
  unfold sU8
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg D)]
  ring_nf

lemma SRange.D_eq : (D : ℝ) = sU8 D ^ 8 := by rw [R.u_pow]; norm_num

lemma SRange.rpow78 : (D : ℝ) ^ (7 / 8 : ℝ) = sU8 D ^ 7 := by rw [R.u_pow]; norm_num

lemma SRange.rpow32 : (D : ℝ) ^ (3 / 2 : ℝ) = sU8 D ^ 12 := by rw [R.u_pow]; norm_num

lemma SRange.rpow34 : (D : ℝ) ^ (3 / 4 : ℝ) = sU8 D ^ 6 := by rw [R.u_pow]; norm_num

lemma SRange.sqrtD : √(D : ℝ) = sU8 D ^ 4 := by rw [R.u_pow, Real.sqrt_eq_rpow]; norm_num

lemma SRange.kappa3_eq : topKappa3 D = sU8 D ^ 3 := by unfold topKappa3; rw [R.u_pow]; norm_num

lemma SRange.w_pos : 0 < topKappa2 D * G := mul_pos (lt_of_lt_of_le one_pos R.one_le_kappa2) R.G0

lemma SRange.w_le : topKappa2 D * G ≤ 1 / 48 := R.HN.k2

lemma SRange.one_le_Λ : 1 ≤ log (sY D G δL) := by
  rw [Real.le_log_iff_exp_le R.Y_pos]
  have h := Real.exp_one_lt_d9
  have := R.D_le_Y
  have : (3 : ℝ) ≤ D := le_trans (by norm_num) R.D32
  linarith

lemma SRange.u_le_Y : sU8 D ≤ sY D G δL := by
  have h : sU8 D ≤ D := by
    unfold sU8
    calc (D : ℝ) ^ (1 / 8 : ℝ) ≤ (D : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le R.D_one (by norm_num)
      _ = D := Real.rpow_one _
  exact h.trans R.D_le_Y

lemma SRange.Λ_le_Y : log (sY D G δL) ≤ sY D G δL :=
  (Real.log_le_sub_one_of_pos R.Y_pos).trans (by linarith)

lemma SRange.inv_w_le_Y : 1 / (topKappa2 D * G) ≤ sY D G δL := by
  refine le_trans ?_ R.inv_G_le_Y
  rw [div_le_div_iff₀ R.w_pos R.G0]
  have := R.one_le_kappa2
  have := R.G0
  nlinarith

lemma SRange.inv_δ_le_Y : 1 / δL ≤ sY D G δL := by
  have hδ := R.δ0
  have hG := R.G0
  have hG1 := R.G1
  unfold sY
  rw [div_le_div_iff₀ hδ (mul_pos hδ hG)]
  have := R.D_one
  nlinarith

lemma SRange.ell_le : sEll D G ≤ log (sY D G δL) := by
  unfold sEll sY
  refine Real.log_le_log (by have := R.G0; have := R.D_one; positivity) ?_
  have hδ := R.δ0
  have hδ1 := R.δ1
  have hG := R.G0
  rw [div_le_div_iff₀ hG (mul_pos hδ hG)]
  have := R.D_one
  have : 0 < 2 * (D : ℝ) * G := by positivity
  nlinarith

/-- A logarithm of a monomial in `Y`: `log X ≤ (log A + n) Λ` for `0 < X ≤ A Y^n`, `1 ≤ A`. -/
lemma SRange.log_le {X A : ℝ} (n : ℕ) (hX : 0 < X) (hA : 1 ≤ A) (h : X ≤ A * sY D G δL ^ n) :
    log X ≤ (log A + n) * log (sY D G δL) := by
  have hY := R.Y_pos
  have hΛ := R.one_le_Λ
  have h1 : log X ≤ log A + n * log (sY D G δL) := by
    refine (Real.log_le_log hX h).trans ?_
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have hA0 : 0 ≤ log A := Real.log_nonneg hA
  nlinarith

lemma SRange.sMon_nonneg {A : ℝ} (hA : 0 ≤ A) (p q r : ℕ) : 0 ≤ sMon D G δL A p q r := by
  have := R.one_le_u; have := R.one_le_Λ; have := R.w_pos
  unfold sMon
  positivity

lemma SRange.sMon_mono {A A' : ℝ} {p q r p' q' r' : ℕ} (hA0 : 0 ≤ A) (hA : A ≤ A') (hp : p ≤ p') (hq : q ≤ q')
    (hr : r ≤ r') : sMon D G δL A p q r ≤ sMon D G δL A' p' q' r' := by
  have hu := R.one_le_u
  have hΛ := R.one_le_Λ
  have hw := R.w_pos
  have hw1 : topKappa2 D * G ≤ 1 := R.κG1
  unfold sMon
  have h1 : sU8 D ^ p ≤ sU8 D ^ p' := pow_le_pow_right₀ hu hp
  have h2 : log (sY D G δL) ^ q ≤ log (sY D G δL) ^ q' := pow_le_pow_right₀ hΛ hq
  have h3 : (topKappa2 D * G) ^ r' ≤ (topKappa2 D * G) ^ r := pow_le_pow_of_le_one hw.le hw1 hr
  have hA' : 0 ≤ A' := hA0.trans hA
  have h4 : A * sU8 D ^ p * log (sY D G δL) ^ q ≤ A' * sU8 D ^ p' * log (sY D G δL) ^ q' :=
    mul_le_mul (mul_le_mul hA h1 (by positivity) hA') h2 (by positivity) (mul_nonneg hA' (by positivity))
  calc A * sU8 D ^ p * log (sY D G δL) ^ q / (topKappa2 D * G) ^ r
      ≤ A' * sU8 D ^ p' * log (sY D G δL) ^ q' / (topKappa2 D * G) ^ r := by gcongr
    _ ≤ A' * sU8 D ^ p' * log (sY D G δL) ^ q' / (topKappa2 D * G) ^ r' := by
        apply div_le_div_of_nonneg_left (by have : 0 ≤ A' := hA0.trans hA; positivity) (by positivity) h3

lemma SRange.w_mul_sMon (A : ℝ) (p q r : ℕ) :
    topKappa2 D * G * sMon D G δL A p q (r + 1) = sMon D G δL A p q r := by
  have hw := R.w_pos
  have hk0 : topKappa2 D ≠ 0 := (lt_of_lt_of_le one_pos R.one_le_kappa2).ne'
  have hG0 : G ≠ 0 := R.G0.ne'
  unfold sMon
  rw [pow_succ]
  field_simp

lemma SRange.sMon_div_Y {A : ℝ} (hA : 0 ≤ A) (p q r : ℕ) :
    sMon D G δL A p q (r + 1) / sY D G δL ≤ sMon D G δL A p q r := by
  have hw := R.w_pos
  have hY := R.Y_pos
  have hwY : 1 ≤ topKappa2 D * G * sY D G δL := by
    have := R.inv_w_le_Y
    rw [div_le_iff₀ hw] at this
    linarith
  rw [← R.w_mul_sMon A p q r, div_le_iff₀ hY]
  have h0 := R.sMon_nonneg hA p q (r + 1)
  nlinarith


end Atoms

/-! ### The inner octaves -/

/-- `C₀ ≤ c_{C₀} Λ`: `c_{C₀} = 25 (1 + log(274900 K_R) + a + 6)`. -/
noncomputable def cbC0 (k : LGConst) (C : ℝ) (a : ℕ) : ℝ := 25 * (1 + log (274900 * kR k C a) + a + 6)

/-- `M ≤ c_M Λ`: `c_M = 10 + log(40000 K_9 K_S)`. -/
noncomputable def cbM (k : LGConst) : ℝ := 10 + log (40000 * (kNine * kS k))

/-- `T ≤ c_T u^{22} Λ^{2a+5}/w²`. -/
noncomputable def cbT (k : LGConst) (C : ℝ) (a : ℕ) : ℝ := cbC0 k C a * 163840 ^ 2 * kR k C a ^ 2 * 777 ^ 2

lemma one_le_kS {k : LGConst} (hk : k.Valid) : 1 ≤ kS k := by
  have hA := one_le_kA hk
  have hCF : 1 ≤ k.CF := hk.pos.2.2
  have h2 : 1 ≤ √(2 * k.CF) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have h3 : 1 ≤ kA k ^ 2 := one_le_pow₀ hA
  unfold kS
  nlinarith

lemma one_le_kb {k : LGConst} (hk : k.Valid) : 1 ≤ kNine * kS k := by
  have := one_le_kS hk
  have h9 : 1 ≤ kNine := by unfold kNine; norm_num
  nlinarith

lemma cbC0_nonneg (k : LGConst) (C : ℝ) (a : ℕ) : 0 ≤ cbC0 k C a := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ 274900 * kR k C a by have := one_le_kR k C a; linarith)
  unfold cbC0
  positivity

lemma cbM_nonneg {k : LGConst} (hk : k.Valid) : 0 ≤ cbM k := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ 40000 * (kNine * kS k) by have := one_le_kb hk; linarith)
  unfold cbM
  positivity

lemma cbT_nonneg (k : LGConst) (C : ℝ) (a : ℕ) : 0 ≤ cbT k C a := by
  have := cbC0_nonneg k C a
  unfold cbT
  positivity


section Octave

variable {k : LGConst} {C : ℝ} {a : ℕ} {G δL : ℝ} (R : SRange k C a D G δL) (hk : k.Valid) {j : ℕ} (hj : j ≤ 11)
include R

/-- `x ≤ A u^p Λ^q/w^r` from `x w^r ≤ A u^p Λ^q`. -/
lemma SRange.le_sMon {x A : ℝ} {p q r : ℕ} (h : x * (topKappa2 D * G) ^ r ≤ A * sU8 D ^ p * log (sY D G δL) ^ q) :
    x ≤ sMon D G δL A p q r := by
  unfold sMon
  rw [le_div_iff₀ (pow_pos R.w_pos r)]
  exact h

/-- `G''_j ≤ 3 w`. -/
lemma SRange.Gpp_le (j : ℕ) : sGj D G j / sC ≤ 3 * (topKappa2 D * G) := by
  have hc := sC_bounds
  have hw := R.w_pos
  have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h30 : 10 ≤ sC * 2 ^ j := by
    have := mul_le_mul hc.1 h2 (by norm_num) (by linarith)
    linarith
  have h3 := mul_le_mul_of_nonneg_left h30 hw.le
  unfold sGj
  rw [div_le_iff₀ (by linarith), div_le_iff₀ (by positivity)]
  nlinarith

include hj in
/-- `w ≤ 777 G''_j` for `j ≤ 11`. -/
lemma SRange.w_le_Gpp : topKappa2 D * G ≤ 777 * (sGj D G j / sC) := by
  have hc := sC_bounds
  have hw := R.w_pos
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ 11 := pow_le_pow_right₀ (by norm_num) hj
  have h2' : (0 : ℝ) < 2 ^ j := by positivity
  have hsc : sC * 2 ^ j ≤ 22533 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left hsc hw.le
  unfold sGj
  rw [show 777 * (29 * topKappa2 D * G / 2 ^ j / sC) = 22533 * (topKappa2 D * G) / (sC * 2 ^ j) by
    field_simp; ring, le_div_iff₀ (by nlinarith)]
  linarith

include hk hj in
/-- `r_j = D_j/R_1 ≤ K_9 K_S u Λ²`. -/
lemma SRange.r_le : sDj k D G j / sR1 k C a D G ≤ sMon D G δL (kNine * kS k) 1 2 0 := by
  have hDj := sDj_le_poly R.D2 R.G0 R.G1 R.κG1 hk hj
  have hR1 : sU8 D ^ 7 ≤ sR1 k C a D G := by rw [← R.rpow78]; exact le_max_left _ _
  have hu := R.one_le_u
  have hl := R.ell_le
  have hl0 : 0 ≤ sEll D G := (sEll_pos R.D1 R.G0 R.G1).le
  have hkb := one_le_kb hk
  have hΛ := R.one_le_Λ
  unfold sMon
  rw [pow_zero, div_one, div_le_iff₀ (lt_of_lt_of_le (by positivity) hR1)]
  calc sDj k D G j ≤ kNine * kS k * D * sEll D G ^ 2 := hDj
    _ ≤ kNine * kS k * sU8 D ^ 8 * log (sY D G δL) ^ 2 := by
        rw [R.D_eq]; gcongr
    _ = kNine * kS k * sU8 D ^ 1 * log (sY D G δL) ^ 2 * sU8 D ^ 7 := by ring
    _ ≤ kNine * kS k * sU8 D ^ 1 * log (sY D G δL) ^ 2 * sR1 k C a D G := by gcongr

include hk hj in
/-- `r_j ≤ K_9 K_S Y³`. -/
lemma SRange.r_le_Y : sDj k D G j / sR1 k C a D G ≤ kNine * kS k * sY D G δL ^ 3 := by
  have hr := R.r_le hk hj (C := C) (a := a)
  have hkb := one_le_kb hk
  have hu := R.one_le_u
  have hΛ := R.one_le_Λ
  have h1 : sU8 D * log (sY D G δL) ^ 2 ≤ sY D G δL * sY D G δL ^ 2 :=
    mul_le_mul R.u_le_Y (pow_le_pow_left₀ (by linarith) R.Λ_le_Y 2) (by positivity) R.Y_pos.le
  unfold sMon at hr
  rw [pow_zero, div_one, pow_one] at hr
  calc _ ≤ kNine * kS k * sU8 D * log (sY D G δL) ^ 2 := hr
    _ = kNine * kS k * (sU8 D * log (sY D G δL) ^ 2) := by ring
    _ ≤ kNine * kS k * (sY D G δL * sY D G δL ^ 2) := by gcongr
    _ = kNine * kS k * sY D G δL ^ 3 := by ring

/-- `100 ≤ r_j`. -/
lemma SRange.hundred_le_r (j : ℕ) : 100 ≤ sDj k D G j / sR1 k C a D G := by
  have h := R.R1_le_Dj (k := k) (C := C) (a := a) j
  have h0 := R.R1_pos (k := k) (C := C) (a := a)
  rw [le_div_iff₀ h0]
  linarith

/-- `K ≤ 12 r_j`. -/
lemma SRange.K_le (j : ℕ) : ((sP k C a D G j).K : ℝ) ≤ 12 * (sDj k D G j / sR1 k C a D G) := by
  have h := R.hundred_le_r (k := k) (C := C) (a := a) j
  have hs := sqrt_two_bounds
  have e : 8 * √2 * sDj k D G j / sR1 k C a D G = 8 * √2 * (sDj k D G j / sR1 k C a D G) := by ring
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 8 * √2 * sDj k D G j / sR1 k C a D G by
    rw [e]; have := Real.sqrt_nonneg 2; positivity)
  have hm := mul_lt_mul_of_pos_right hs.2 (show 0 < sDj k D G j / sR1 k C a D G by linarith)
  show ((⌈8 * √2 * sDj k D G j / sR1 k C a D G⌉₊ : ℕ) : ℝ) ≤ _
  rw [e] at hc ⊢
  nlinarith

/-- `N_tot ≤ 400000 r_j²`. -/
lemma SRange.Ntot_le (j : ℕ) : ((sP k C a D G j).Ntot : ℝ) ≤ 400000 * (sDj k D G j / sR1 k C a D G) ^ 2 := by
  have h := R.hundred_le_r (k := k) (C := C) (a := a) j
  have hK := R.K_le (k := k) (C := C) (a := a) j
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 391000 * (sDj k D G j / sR1 k C a D G) ^ 2 by positivity)
  show (((sP k C a D G j).K + ⌈391000 * (sDj k D G j / sR1 k C a D G) ^ 2⌉₊ : ℕ) : ℝ) ≤ _
  push_cast
  nlinarith

include hk in
/-- `R_1 ≤ K_R u^7 Λ^{a+2}`. -/
lemma SRange.R1_le : sR1 k C a D G ≤ kR k C a * sU8 D ^ 7 * log (sY D G δL) ^ (a + 2) := by
  have hR1 := sR1_le_poly R.D2 R.G0 R.G1 R.κG1 hk (C := C) (a := a)
  have hl := R.ell_le
  have hl0 : 0 ≤ sEll D G := (sEll_pos R.D1 R.G0 R.G1).le
  have hkR := one_le_kR k C a
  refine hR1.trans ?_
  rw [R.rpow78]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl _) (mul_nonneg (by linarith) (by have := R.one_le_u; positivity))

include hk hj in
/-- `C₀ ≤ c_{C₀} Λ`. -/
lemma SRange.C0_le : (sP k C a D G j).C0 ≤ cbC0 k C a * log (sY D G δL) := by
  have h1 := R.R1_le hk (C := C) (a := a)
  have hR1p := R.R1_pos (k := k) (C := C) (a := a)
  have hwG := R.w_le_Gpp hj
  have hGp := R.Gpp_pos j
  have hu := R.one_le_u
  have hΛ := R.one_le_Λ
  have hw := R.w_pos
  have hkR := one_le_kR k C a
  have hs := sqrt_two_bounds
  have hY := R.Y_pos
  have hwY : 1 ≤ topKappa2 D * G * sY D G δL := by
    have := R.inv_w_le_Y
    rw [div_le_iff₀ hw] at this
    linarith
  have hu4 : 0 < sU8 D ^ 4 := by positivity
  have hX0 : 0 < 250 * √2 * sR1 k C a D G / (sGj D G j / sC * √(D : ℝ)) := by rw [R.sqrtD]; positivity
  have hXle : 250 * √2 * sR1 k C a D G / (sGj D G j / sC * √(D : ℝ)) ≤
      274900 * kR k C a * sY D G δL ^ (a + 6) := by
    rw [R.sqrtD, div_le_iff₀ (by positivity)]
    -- `R_1 ≤ K_R u^4 Y^{a+5}` and `1 ≤ 777 G'' Y`
    have hb : sU8 D ^ 3 * log (sY D G δL) ^ (a + 2) ≤ sY D G δL ^ 3 * sY D G δL ^ (a + 2) :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) R.u_le_Y 3) (pow_le_pow_left₀ (by linarith) R.Λ_le_Y _)
        (by positivity) (by positivity)
    have hR1' : sR1 k C a D G ≤ kR k C a * sU8 D ^ 4 * sY D G δL ^ (a + 5) := by
      calc sR1 k C a D G ≤ kR k C a * sU8 D ^ 7 * log (sY D G δL) ^ (a + 2) := h1
        _ = kR k C a * sU8 D ^ 4 * (sU8 D ^ 3 * log (sY D G δL) ^ (a + 2)) := by ring
        _ ≤ kR k C a * sU8 D ^ 4 * (sY D G δL ^ 3 * sY D G δL ^ (a + 2)) := by gcongr
        _ = kR k C a * sU8 D ^ 4 * sY D G δL ^ (a + 5) := by ring
    have hG1 : 1 ≤ 777 * (sGj D G j / sC) * sY D G δL := by nlinarith
    have hs2 : 250 * √2 * sR1 k C a D G ≤ 353.75 * (kR k C a * sU8 D ^ 4 * sY D G δL ^ (a + 5)) := by
      have := mul_le_mul_of_nonneg_left hR1' (show (0 : ℝ) ≤ 250 * √2 by positivity)
      have h2 : 250 * √2 * (kR k C a * sU8 D ^ 4 * sY D G δL ^ (a + 5)) ≤
          353.75 * (kR k C a * sU8 D ^ 4 * sY D G δL ^ (a + 5)) :=
        mul_le_mul_of_nonneg_right (by linarith [hs.2]) (by positivity)
      linarith
    have hpos : 0 ≤ kR k C a * sU8 D ^ 4 * sY D G δL ^ (a + 5) := by positivity
    calc 250 * √2 * sR1 k C a D G ≤ 353.75 * (kR k C a * sU8 D ^ 4 * sY D G δL ^ (a + 5)) := hs2
      _ ≤ 353.75 * (kR k C a * sU8 D ^ 4 * sY D G δL ^ (a + 5)) * (777 * (sGj D G j / sC) * sY D G δL) :=
          le_mul_of_one_le_right (by positivity) hG1
      _ ≤ 274900 * kR k C a * sY D G δL ^ (a + 6) * (sGj D G j / sC * sU8 D ^ 4) := by
          have e : 353.75 * (kR k C a * sU8 D ^ 4 * sY D G δL ^ (a + 5)) *
              (777 * (sGj D G j / sC) * sY D G δL) =
              274863.75 * kR k C a * sY D G δL ^ (a + 6) * (sGj D G j / sC * sU8 D ^ 4) := by ring
          rw [e]
          have : 0 ≤ kR k C a * sY D G δL ^ (a + 6) * (sGj D G j / sC * sU8 D ^ 4) := by positivity
          nlinarith
  have hlog := R.log_le (a + 6) hX0 (by linarith) hXle
  show max 25 (25 * log (250 * √2 * sR1 k C a D G / (sGj D G j / sC * √(D : ℝ)))) ≤ _
  unfold cbC0
  have hl0 := Real.log_nonneg (show (1 : ℝ) ≤ 274900 * kR k C a by linarith)
  refine max_le (by nlinarith) ?_
  push_cast at hlog
  nlinarith

include hk hj in
/-- `M ≤ c_M Λ`. -/
lemma SRange.M_le : ((sP k C a D G j).M : ℝ) ≤ cbM k * log (sY D G δL) := by
  have hr := R.r_le_Y hk hj (C := C) (a := a)
  have hr100 := R.hundred_le_r (k := k) (C := C) (a := a) j
  have hΛ := R.one_le_Λ
  have hkb := one_le_kb hk
  have hX : 40000 * (sDj k D G j / sR1 k C a D G) ≤ 40000 * (kNine * kS k) * sY D G δL ^ 3 := by linarith
  have hlog := R.log_le 3 (by positivity) (by linarith) hX
  have hl0 := Real.log_nonneg (show (1 : ℝ) ≤ 40000 * (kNine * kS k) by linarith)
  show ((max 6 ⌈log (40000 * (sDj k D G j / sR1 k C a D G))⌉₊ : ℕ) : ℝ) ≤ _
  rw [Nat.cast_max]
  have hc := ceil_le_max_add_one (log (40000 * (sDj k D G j / sR1 k C a D G)))
  have hl1 : 0 ≤ log (40000 * (sDj k D G j / sR1 k C a D G)) := Real.log_nonneg (by nlinarith)
  rw [max_eq_left hl1] at hc
  unfold cbM
  push_cast at hlog ⊢
  refine max_le (by nlinarith) ?_
  nlinarith

/-- `T G''² = C₀ κ² D R_1²` at `κ = 1/s = 163840`. -/
lemma SRange.T_mul (j : ℕ) :
    (sP k C a D G j).T * (sGj D G j / sC) ^ 2 = (sP k C a D G j).C0 * 163840 ^ 2 * D * sR1 k C a D G ^ 2 := by
  have hGp := R.Gpp_pos j
  have hc := sC_bounds
  have h1 : sGj D G j ≠ 0 := by
    have : 0 < sGj D G j := by have := sC_pos; exact (div_pos_iff_of_pos_right this).1 hGp
    exact this.ne'
  have h2 : sC ≠ 0 := by linarith
  have hC0 : (sP k C a D G j).C0 ≠ 0 := (lt_of_lt_of_le (by norm_num) (sC0_ge _ _ _ _)).ne'
  have hD : (D : ℝ) ≠ 0 := by have := R.D_one; positivity
  show sR1 k C a D G ^ 2 / (sGj D G j / sC) / ((sGj D G j / sC) / ((sP k C a D G j).C0 * (1 / sS) ^ 2 * D)) *
    (sGj D G j / sC) ^ 2 = _
  unfold sS
  field_simp
  ring

include hk hj in
/-- `T ≤ c_T u^{22} Λ^{2a+5}/w²`. -/
lemma SRange.T_le : (sP k C a D G j).T ≤ sMon D G δL (cbT k C a) 22 (2 * a + 5) 2 := by
  have hC0 := R.C0_le hk hj
  have h1 := R.R1_le hk (C := C) (a := a)
  have hR1p := R.R1_pos (k := k) (C := C) (a := a)
  have hwG := R.w_le_Gpp hj
  have hGp := R.Gpp_pos j
  have hu := R.one_le_u
  have hΛ := R.one_le_Λ
  have hw := R.w_pos
  have hkR := one_le_kR k C a
  have hc0 := cbC0_nonneg k C a
  have hC00 : 0 ≤ (sP k C a D G j).C0 := le_trans (by norm_num) (sC0_ge _ _ _ _)
  have hT0 : 0 ≤ (sP k C a D G j).T := by
    have e := R.T_mul (k := k) (C := C) (a := a) j
    have h : 0 ≤ (sP k C a D G j).T * (sGj D G j / sC) ^ 2 := by rw [e]; positivity
    exact nonneg_of_mul_nonneg_left h (by positivity)
  refine R.le_sMon ?_
  have hwG2 : (topKappa2 D * G) ^ 2 ≤ 777 ^ 2 * (sGj D G j / sC) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hw.le hwG 2
  calc (sP k C a D G j).T * (topKappa2 D * G) ^ 2 ≤ (sP k C a D G j).T * (777 ^ 2 * (sGj D G j / sC) ^ 2) :=
        mul_le_mul_of_nonneg_left hwG2 hT0
    _ = 777 ^ 2 * ((sP k C a D G j).C0 * 163840 ^ 2 * D * sR1 k C a D G ^ 2) := by
        rw [← R.T_mul j]; ring
    _ ≤ 777 ^ 2 * ((cbC0 k C a * log (sY D G δL)) * 163840 ^ 2 * sU8 D ^ 8 *
          (kR k C a * sU8 D ^ 7 * log (sY D G δL) ^ (a + 2)) ^ 2) := by
        rw [R.D_eq]; gcongr
    _ = cbT k C a * sU8 D ^ 22 * log (sY D G δL) ^ (2 * a + 5) := by
        unfold cbT; ring

/-- `B₀ ≤ u⁶ + 1`. -/
lemma SRange.B0_le (j : ℕ) : ((sP k C a D G j).B0 : ℝ) ≤ sU8 D ^ 6 + 1 := by
  show ((⌈(D : ℝ) ^ (3 / 4 : ℝ)⌉₊ : ℕ) : ℝ) ≤ _
  rw [R.rpow34]
  exact (Nat.ceil_lt_add_one (by have := R.one_le_u; positivity)).le

lemma SRange.one_le_sMon {p q r : ℕ} : 1 ≤ sMon D G δL 1 p q r := by
  have h := R.sMon_mono (A := 1) (A' := 1) (p := 0) (q := 0) (r := 0) (p' := p) (q' := q) (r' := r)
    (by norm_num) le_rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  unfold sMon at h ⊢
  simpa using h

lemma SRange.pow_u_le_sMon {n p q r : ℕ} (h : n ≤ p) : sU8 D ^ n ≤ sMon D G δL 1 p q r := by
  have h := R.sMon_mono (A := 1) (A' := 1) (p := n) (q := 0) (r := 0) (p' := p) (q' := q) (r' := r)
    (by norm_num) le_rfl h (Nat.zero_le _) (Nat.zero_le _)
  unfold sMon at h ⊢
  simpa using h

include hk hj in
/-- The plays of a stage: `16 M (⌈T⌉ + B₀) ≤ 16 c_M (c_T + 3) u^{22} Λ^{2a+6}/w²`. -/
lemma SRange.stagePlaysN_le :
    (stagePlaysN (sP k C a D G j) : ℝ) ≤ sMon D G δL (16 * cbM k * (cbT k C a + 3)) 22 (2 * a + 6) 2 := by
  have hM := R.M_le hk hj
  have hT := R.T_le hk hj
  have hB := R.B0_le (k := k) (C := C) (a := a) j
  have hΛ := R.one_le_Λ
  have hcM := cbM_nonneg hk
  have hcT := cbT_nonneg k C a
  have hm1 : sU8 D ^ 6 ≤ sMon D G δL 1 22 (2 * a + 5) 2 := R.pow_u_le_sMon (by norm_num)
  have hm1' : 1 ≤ sMon D G δL 1 22 (2 * a + 5) 2 := R.one_le_sMon
  have hT' : (sP k C a D G j).T ≤ cbT k C a * sMon D G δL 1 22 (2 * a + 5) 2 := by
    refine hT.trans (le_of_eq ?_)
    unfold sMon; ring
  have hT0 : 0 ≤ (sP k C a D G j).T := by
    have e := R.T_mul (k := k) (C := C) (a := a) j
    have hC00 : 0 ≤ (sP k C a D G j).C0 := le_trans (by norm_num) (sC0_ge _ _ _ _)
    have h : 0 ≤ (sP k C a D G j).T * (sGj D G j / sC) ^ 2 := by rw [e]; positivity
    exact nonneg_of_mul_nonneg_left h (by have := R.Gpp_pos j; positivity)
  have hceil := Nat.ceil_lt_add_one hT0
  have hM0 : (0 : ℝ) ≤ (sP k C a D G j).M := Nat.cast_nonneg _
  have hsum : (⌈(sP k C a D G j).T⌉₊ : ℝ) + (sP k C a D G j).B0 ≤
      (cbT k C a + 3) * sMon D G δL 1 22 (2 * a + 5) 2 := by nlinarith
  have hsum0 : 0 ≤ (⌈(sP k C a D G j).T⌉₊ : ℝ) + (sP k C a D G j).B0 := by positivity
  show ((4 * (4 * (sP k C a D G j).M * (⌈(sP k C a D G j).T⌉₊ + (sP k C a D G j).B0)) : ℕ) : ℝ) ≤ _
  push_cast
  calc 4 * (4 * ((sP k C a D G j).M : ℝ) * ((⌈(sP k C a D G j).T⌉₊ : ℝ) + (sP k C a D G j).B0))
      = 16 * ((sP k C a D G j).M : ℝ) * ((⌈(sP k C a D G j).T⌉₊ : ℝ) + (sP k C a D G j).B0) := by ring
    _ ≤ 16 * (cbM k * log (sY D G δL)) * ((cbT k C a + 3) * sMon D G δL 1 22 (2 * a + 5) 2) := by gcongr
    _ = sMon D G δL (16 * cbM k * (cbT k C a + 3)) 22 (2 * a + 6) 2 := by
        unfold sMon; ring

include hk hj in
/-- The length of the final stage: `finT ≤ (100 c_T + 1) u^{22} Λ^{2a+5}/w²`. -/
lemma SRange.finT_le : (finT (sP k C a D G j) : ℝ) ≤ sMon D G δL (100 * cbT k C a + 1) 22 (2 * a + 5) 2 := by
  have hT := R.T_le hk hj
  have hm1 : 1 ≤ sMon D G δL 1 22 (2 * a + 5) 2 := R.one_le_sMon
  have hGp := R.Gpp_pos j
  have hc := sC_bounds
  have e : 100 * (sP k C a D G j).C0 * (sP k C a D G j).κ ^ 2 * (sP k C a D G j).R ^ 2 * (sP k C a D G j).n /
      (sP k C a D G j).G ^ 2 = 100 * (sP k C a D G j).T := by
    have hT2 := R.T_mul (k := k) (C := C) (a := a) j
    have hG0 : (sGj D G j / sC) ^ 2 ≠ 0 := by positivity
    show 100 * (sP k C a D G j).C0 * (1 / sS) ^ 2 * sR1 k C a D G ^ 2 * (D : ℝ) / (sGj D G j / sC) ^ 2 = _
    rw [div_eq_iff hG0, show 100 * (sP k C a D G j).T * (sGj D G j / sC) ^ 2 =
      100 * ((sP k C a D G j).T * (sGj D G j / sC) ^ 2) by ring, hT2]
    unfold sS
    ring
  have hT0 : 0 ≤ 100 * (sP k C a D G j).T := by
    rw [← e]
    have hC0 : 0 ≤ (sP k C a D G j).C0 := le_trans (by norm_num) (sC0_ge _ _ _ _)
    show 0 ≤ 100 * (sP k C a D G j).C0 * (1 / sS) ^ 2 * sR1 k C a D G ^ 2 * (D : ℝ) / (sGj D G j / sC) ^ 2
    positivity
  have hceil := Nat.ceil_lt_add_one hT0
  unfold finT
  rw [e]
  have e2 : sMon D G δL (100 * cbT k C a + 1) 22 (2 * a + 5) 2 =
      100 * sMon D G δL (cbT k C a) 22 (2 * a + 5) 2 + sMon D G δL 1 22 (2 * a + 5) 2 := by
    unfold sMon; ring
  rw [e2]
  linarith

end Octave

end BcoDim.Oct30.Count
