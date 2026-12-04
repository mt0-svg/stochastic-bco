/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Statements
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Linter.Style
public import Std.Internal.Order.Automation

@[expose] public section

/-!
# The constants of the anchor (`ExistsValid`)

One choice of the seven constants serves every dimension, horizon and level: `C_W = 3`, `C_D = 15`, `c_η = 1/5`,
`c_λ = 1/10`, `C_F = 10⁸` (so `C_F^{1/2} = 10⁴`), `m = 400`, `C_hor = 2^200` (`kStar`).

* The conditions `R1` to `R8` and `K1` of `LGConst.Valid` are numerical (`kStar_valid`).
* The size conditions hold at every `d ≥ 1`, `n ≥ 2` (`ks_Pa`, `ks_Pb`, `ks_Pc`, `ks_Pd`, `ks_K2b`, `ks_K2c`,
  `ks_K3`, `ks_K4`). Write `M = max(2, n, d, d^{1/2})`, so `c_P = M^400`, `L = L_P = 400 log M ∈ [277, 400 M]`,
  `F_max = 10⁸ d² L³`, `λ = 1/(10⁵ d L²)`; every condition is a polynomial in `M` against a power `M^{100}`,
  `M^{200}` or `M^{400}`, with `M ≥ 2`. Each is proved on real variables (`Pa_arith`, `Pb_arith`, `eps_arith`,
  `Pc_gen`) and then instantiated, since the elaborator unfolds `M^400` on concrete terms.
* The horizon condition (`kStar_horizonOK`, `Hor_gen`): with `x = 2d/h ≥ 2`, `ℓ = log x`, the horizon
  `n₁ ≥ 2^200 d³ ℓ⁸/h²` has `M ≤ x^214`, so `L ≤ 2^17 ℓ` and `2^73 d³ L⁷ ≤ h² n₁`, which gives `5 F_max/η ≤ h n₁`
  and `3 d L ≤ n₁`.
-/

open Real

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

/-- The constants of the anchor. `C_hor = 2^200` is written as a numeral: with the power in the definition, every
elaboration step that unfolds `kStar.Chor` evaluates `2^200` by recursion on the exponent, past the recursion limit. -/
noncomputable def kStar : LGConst :=
  ⟨3, 15, 1 / 5, 1 / 10, 10 ^ 8, 400, 1606938044258990275541962092341162602522202993782792835301376⟩

@[simp] theorem kStar_CW : kStar.CW = 3 := rfl
@[simp] theorem kStar_CD : kStar.CD = 15 := rfl
@[simp] theorem kStar_ceta : kStar.ceta = 1 / 5 := rfl
@[simp] theorem kStar_clam : kStar.clam = 1 / 10 := rfl
@[simp] theorem kStar_CF : kStar.CF = 10 ^ 8 := rfl
@[simp] theorem kStar_m : kStar.m = 400 := rfl
@[simp] theorem kStar_Chor : kStar.Chor = 2 ^ 200 := by
  show (1606938044258990275541962092341162602522202993782792835301376 : ℝ) = 2 ^ 200
  norm_num

theorem sqrt_ten_pow_eight : √((10 : ℝ) ^ 8) = 10 ^ 4 := by
  rw [show (10 : ℝ) ^ 8 = (10 ^ 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The conditions of `LGConst.Valid` at `kStar`. -/
theorem kStar_valid : kStar.Valid where
  pos := by simp only [kStar_ceta, kStar_clam, kStar_CF]; norm_num
  R1 := by simp only [kStar_CW]; norm_num
  R2 := by simp only [kStar_CD]; norm_num
  R3 := by simp only [kStar_m]; norm_num
  R4 := by
    simp only [kStar_ceta, kStar_CW]
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h0 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    rw [le_div_iff₀ h0]
    nlinarith
  R5 := by simp only [kStar_clam]; norm_num
  R6 := by simp only [kStar_ceta, kStar_clam, kStar_CW, kStar_CF, sqrt_ten_pow_eight]; norm_num
  R7 := by simp only [kStar_ceta, kStar_clam, kStar_CF, sqrt_ten_pow_eight]; norm_num
  R8 := by simp only [kStar_ceta, kStar_clam, kStar_CF, kStar_CD, sqrt_ten_pow_eight]; norm_num
  K1 := by simp only [kStar_ceta, kStar_clam]; norm_num

/-! ## Arithmetic tools -/

/-- `M^a 2^k ≤ M^{a+k}` for `M ≥ 2`. -/
theorem pow_gap {M : ℝ} (hM : 2 ≤ M) (a k : ℕ) : M ^ a * 2 ^ k ≤ M ^ (a + k) := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hM k) (pow_nonneg (by linarith) a)

/-- `M^a 2^k ≤ M^b` for `M ≥ 2`, `a + k ≤ b`. -/
theorem pow_gap' {M : ℝ} (hM : 2 ≤ M) (a k b : ℕ) (hab : a + k ≤ b) : M ^ a * 2 ^ k ≤ M ^ b :=
  (pow_gap hM a k).trans (pow_le_pow_right₀ (by linarith) hab)

/-- `nd + dn²/4 + n ≤ M³` for `d, n ≤ M`, `M ≥ 2`. -/
theorem cube_bound {d n M : ℝ} (hd : 0 ≤ d) (hdM : d ≤ M) (hn : 0 ≤ n) (hnM : n ≤ M) (hM : 2 ≤ M) :
    n * d + d * n ^ 2 / 4 + n ≤ M ^ 3 := by
  have h1 : n * d ≤ M * M := mul_le_mul hnM hdM hd (by linarith)
  have h2 : d * n ^ 2 ≤ M * M ^ 2 := mul_le_mul hdM (pow_le_pow_left₀ hn hnM 2) (sq_nonneg _) (by linarith)
  have h3 : M ^ 2 * 2 ≤ M ^ 2 * M := mul_le_mul_of_nonneg_left hM (sq_nonneg M)
  have h4 : 4 ≤ M ^ 2 := by nlinarith
  have h5 : M * 4 ≤ M * M ^ 2 := mul_le_mul_of_nonneg_left h4 (by linarith)
  nlinarith

/-- `(M^400)^{-1/4} = (M^100)⁻¹`. -/
theorem rpow_quarter {M : ℝ} : (M ^ 400) ^ (-(1 / 4 : ℝ)) = (M ^ 100)⁻¹ := by
  rw [Real.rpow_neg (by positivity), show M ^ 400 = (M ^ 100) ^ 4 by ring,
    show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]

/-! ## The block at `kStar` -/

/-- `M = max(2, n, d, d^{1/2})`, the base of `c_P = M^m`. -/
noncomputable def MM (d n : ℕ) : ℝ := max (max 2 (n : ℝ)) (max (d : ℝ) √(d : ℝ))

variable {d n : ℕ}

theorem two_le_MM : (2 : ℝ) ≤ MM d n := le_trans (le_max_left _ _) (le_max_left _ _)
theorem n_le_MM : (n : ℝ) ≤ MM d n := le_trans (le_max_right _ _) (le_max_left _ _)
theorem d_le_MM : (d : ℝ) ≤ MM d n := le_trans (le_max_left _ _) (le_max_right _ _)

theorem ks_cP : (anchorPar kStar d n).cP = MM d n ^ 400 := rfl

theorem ks_LP : (anchorPar kStar d n).LP = 400 * log (MM d n) := by
  show log ((anchorPar kStar d n).cP) = _
  rw [ks_cP, Real.log_pow]
  norm_num

theorem ks_LP_ge : 277 ≤ (anchorPar kStar d n).LP := by
  rw [ks_LP]
  have h1 : log 2 ≤ log (MM d n) := Real.log_le_log (by norm_num) two_le_MM
  have h2 := Real.log_two_gt_d9
  linarith

theorem ks_LP_le : (anchorPar kStar d n).LP ≤ 400 * MM d n := by
  rw [ks_LP]
  have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) (two_le_MM (d := d) (n := n)))
  linarith

theorem ks_Fmax : (anchorPar kStar d n).Fmax = 10 ^ 8 * (d : ℝ) ^ 2 * (anchorPar kStar d n).LP ^ 3 := rfl

theorem ks_lam (hd : 1 ≤ d) : (anchorPar kStar d n).lam = 1 / (10 ^ 5 * d * (anchorPar kStar d n).LP ^ 2) := by
  have hL : 0 < (anchorPar kStar d n).LP := lt_of_lt_of_le (by norm_num) ks_LP_ge
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  show 1 / 10 / √(10 ^ 8 * (d : ℝ) ^ 2 * (anchorPar kStar d n).LP ^ 3 * (anchorPar kStar d n).LP) = _
  rw [show (10 : ℝ) ^ 8 * (d : ℝ) ^ 2 * (anchorPar kStar d n).LP ^ 3 * (anchorPar kStar d n).LP =
      (10 ^ 4 * d * (anchorPar kStar d n).LP ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), div_div]
  congr 1
  ring

theorem ks_Dmax : (anchorPar kStar d n).Dmax = 15 * (1 + √(d : ℝ) / d) * √(anchorPar kStar d n).LP := rfl

theorem ks_eta : (anchorPar kStar d n).eta =
    1 / 5 / (anchorPar kStar d n).Dmax * min (√((d : ℝ) / n)) (1 / (d * √(anchorPar kStar d n).LP)) := rfl

theorem ks_Wmax : (anchorPar kStar d n).Wmax = 3 * √(d * (anchorPar kStar d n).LP) := rfl

theorem ks_SIM (hd : 1 ≤ d) : (anchorPar kStar d n).SigInvMax = ((n : ℝ) * d + d * (n : ℝ) ^ 2 / 4 + n) ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  show ((n : ℝ) * (d : ℝ) ^ 2 / (√(d : ℝ)) ^ 2 + d * (n : ℝ) ^ 2 / 4 + n) ^ 2 = _
  rw [Real.sq_sqrt (Nat.cast_nonneg _), pow_two (d : ℝ), ← mul_assoc, mul_div_assoc, div_self hd0, mul_one]

/-- `1 ≤ 1 + d^{1/2}/d ≤ 2`. -/
theorem delta_bounds (hd : 1 ≤ d) : 1 ≤ 1 + √(d : ℝ) / d ∧ 1 + √(d : ℝ) / d ≤ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : √(d : ℝ) ≤ d := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h0 : 0 ≤ √(d : ℝ) / d := by positivity
  have h1 : √(d : ℝ) / d ≤ 1 := by rw [div_le_one (by linarith)]; exact hs
  constructor <;> linarith

theorem sqrt_SIM_le (hd : 1 ≤ d) : √(anchorPar kStar d n).SigInvMax ≤ MM d n ^ 3 := by
  rw [ks_SIM hd, Real.sqrt_sq (by positivity)]
  exact cube_bound (Nat.cast_nonneg _) d_le_MM (Nat.cast_nonneg _) n_le_MM two_le_MM

theorem SIM_le (hd : 1 ≤ d) : (anchorPar kStar d n).SigInvMax ≤ MM d n ^ 6 := by
  have h := sqrt_SIM_le (n := n) hd
  have h0 : 0 ≤ (anchorPar kStar d n).SigInvMax := by rw [ks_SIM hd]; positivity
  rw [Real.sqrt_le_left (by have := two_le_MM (d := d) (n := n); positivity)] at h
  calc (anchorPar kStar d n).SigInvMax ≤ (MM d n ^ 3) ^ 2 := h
    _ = MM d n ^ 6 := by ring

/-! ## The easy size conditions -/

theorem ks_Pd (hd : 1 ≤ d) :
    √(anchorPar kStar d n).SigInvMax ≤ 0.26 * √(d : ℝ) * (anchorPar kStar d n).cP := by
  rw [ks_cP]
  have hM := two_le_MM (d := d) (n := n)
  have h1 := sqrt_SIM_le (n := n) hd
  have hs : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  have hg := pow_gap' hM 3 2 400 (by norm_num)
  norm_num at hg
  have h3 : 0 ≤ MM d n ^ 3 := by positivity
  have h4 : MM d n ^ 400 ≤ √(d : ℝ) * MM d n ^ 400 := le_mul_of_one_le_left (by positivity) hs
  linarith

theorem ks_K2b : 2 * (n : ℝ) ^ 3 ≤ (anchorPar kStar d n).cP := by
  rw [ks_cP]
  have hM := two_le_MM (d := d) (n := n)
  have hn3 : (n : ℝ) ^ 3 ≤ MM d n ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) n_le_MM 3
  have hg := pow_gap' hM 3 1 400 (by norm_num)
  norm_num at hg
  have h3 : 0 ≤ MM d n ^ 3 := by positivity
  linarith

theorem ks_K2c (hd : 1 ≤ d) : 10 ^ 4 * (n : ℝ) * (anchorPar kStar d n).SigInvMax ≤ (anchorPar kStar d n).cP := by
  have hS := SIM_le (n := n) hd
  rw [ks_cP]
  have hM := two_le_MM (d := d) (n := n)
  have hnM := n_le_MM (d := d) (n := n)
  have hS0 : 0 ≤ (anchorPar kStar d n).SigInvMax := by rw [ks_SIM hd]; positivity
  have h7 : (n : ℝ) * (anchorPar kStar d n).SigInvMax ≤ MM d n * MM d n ^ 6 :=
    mul_le_mul hnM hS hS0 (by linarith)
  have hg := pow_gap' hM 7 14 400 (by norm_num)
  norm_num at hg
  have h3 : 0 ≤ MM d n ^ 7 := by positivity
  linarith

theorem ks_n : ((anchorPar kStar d n).n : ℝ) = n := rfl

/-! ## (P-a) and (P-b) -/

theorem Pa_arith {d n M L δ : ℝ} (hd : 1 ≤ d) (hdM : d ≤ M) (hn : 1 ≤ n) (hnM : n ≤ M) (hM : 2 ≤ M)
    (hL : 1 ≤ L) (hLM : L ≤ 400 * M) (hδ1 : 1 ≤ δ) (hδ : δ ≤ 2) :
    6 * (15 * δ * √L) * √(2 * (1 + 9.9) * (10 ^ 8 * d ^ 2 * L ^ 3)) * (M ^ 100)⁻¹ ≤
      1 / (10 ^ 5 * d * L ^ 2) / n := by
  have hL0 : 0 < L := by linarith
  have hd0 : 0 < d := by linarith
  have hM0 : 0 < M := by linarith
  have hn0 : 0 < n := by linarith
  have hδ0 : 0 < δ := by linarith
  have hsL : √L ≤ L := by rw [Real.sqrt_le_left hL0.le]; nlinarith
  have hsF : √(2 * (1 + 9.9) * (10 ^ 8 * d ^ 2 * L ^ 3)) ≤ 5 * 10 ^ 4 * d * L ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left h34 (sq_nonneg d)
    have h2 : 0 ≤ d ^ 2 * L ^ 4 := by positivity
    nlinarith
  have hD : 15 * δ * √L ≤ 30 * L := by
    have := mul_le_mul hδ hsL (Real.sqrt_nonneg L) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hA : 6 * (15 * δ * √L) * √(2 * (1 + 9.9) * (10 ^ 8 * d ^ 2 * L ^ 3)) ≤ 9 * 10 ^ 6 * d * L ^ 3 := by
    calc _ ≤ 6 * (30 * L) * (5 * 10 ^ 4 * d * L ^ 2) :=
          mul_le_mul (by linarith) hsF (Real.sqrt_nonneg _) (by positivity)
      _ = 9 * 10 ^ 6 * d * L ^ 3 := by ring
  rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hpoly : d ^ 2 * n * L ^ 5 ≤ M ^ 2 * M * (400 * M) ^ 5 := by gcongr
  have hg := pow_gap' hM 8 84 100 (by norm_num)
  norm_num at hg
  have h8 : 0 ≤ M ^ 8 := by positivity
  calc 6 * (15 * δ * √L) * √(2 * (1 + 9.9) * (10 ^ 8 * d ^ 2 * L ^ 3)) * (10 ^ 5 * d * L ^ 2 * n)
      ≤ 9 * 10 ^ 6 * d * L ^ 3 * (10 ^ 5 * d * L ^ 2 * n) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = 9 * 10 ^ 11 * (d ^ 2 * n * L ^ 5) := by ring
    _ ≤ 9 * 10 ^ 11 * (M ^ 2 * M * (400 * M) ^ 5) := mul_le_mul_of_nonneg_left hpoly (by norm_num)
    _ = 9 * 10 ^ 11 * 400 ^ 5 * M ^ 8 := by ring
    _ ≤ M ^ 100 := by linarith

theorem ks_Pa (hd : 1 ≤ d) (hn : 2 ≤ n) :
    6 * (anchorPar kStar d n).Dmax * √(2 * (1 + 9.9) * (anchorPar kStar d n).Fmax) *
      (anchorPar kStar d n).cP ^ (-(1 / 4 : ℝ)) ≤ (anchorPar kStar d n).lam / (anchorPar kStar d n).n := by
  have hM := two_le_MM (d := d) (n := n)
  have hL := ks_LP_ge (d := d) (n := n)
  rw [ks_Dmax, ks_Fmax, ks_cP, rpow_quarter, ks_lam hd, ks_n]
  obtain ⟨hδ1, hδ2⟩ := delta_bounds hd
  exact Pa_arith (by exact_mod_cast hd) d_le_MM (by exact_mod_cast (by omega : 1 ≤ n)) n_le_MM hM
    (by linarith) ks_LP_le hδ1 hδ2

set_option linter.constructorNameAsVariable false in
-- the linter's walk over this proof term exceeds the default recursion depth
theorem Pb_arith {d n M L δ lam S : ℝ} (hd : 1 ≤ d) (hdM : d ≤ M) (hn : 1 ≤ n) (hnM : n ≤ M) (hM : 2 ≤ M)
    (hL : 1 ≤ L) (hLM : L ≤ 400 * M) (hδ1 : 1 ≤ δ) (hδ : δ ≤ 2) (hlam : lam = 1 / (10 ^ 5 * d * L ^ 2))
    (hS0 : 0 < S) (hS : S ≤ M ^ 6) :
    6 * lam * (15 * δ * √L) * (d + 1) * (M ^ 100)⁻¹ ≤
      min (lam / (2 * n * (10 ^ 8 * d ^ 2 * L ^ 3))) (min (lam / (d * n)) (1 / (n * S))) := by
  have hL0 : 0 < L := by linarith
  have hd0 : 0 < d := by linarith
  have hM0 : 0 < M := by linarith
  have hn0 : 0 < n := by linarith
  have hδ0 : 0 < δ := by linarith
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hsL : √L ≤ L := by rw [Real.sqrt_le_left hL0.le]; nlinarith
  have hD : 15 * δ * √L ≤ 30 * L := by
    have := mul_le_mul hδ hsL (Real.sqrt_nonneg L) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hD0 : 0 ≤ 15 * δ * √L := by positivity
  have hd1 : d + 1 ≤ 2 * M := by linarith
  have hM100 : 0 < M ^ 100 := by positivity
  have hlamD : lam * (15 * δ * √L) ≤ 1 := by
    rw [hlam, one_div_mul_eq_div, div_le_one (by positivity)]
    have h1 : 30 * L ≤ 10 ^ 5 * d * L ^ 2 := by nlinarith
    linarith
  have ha : 15 * δ * √L * (d + 1) ≤ 30 * L * (2 * M) := mul_le_mul hD hd1 (by linarith) (by positivity)
  refine le_min ?_ (le_min ?_ ?_)
  · rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have hb : 15 * δ * √L * (d + 1) * n ≤ 30 * L * (2 * M) * M := mul_le_mul ha hnM hn0.le (by positivity)
    have hc : d ^ 2 * L ^ 3 ≤ M ^ 2 * L ^ 3 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0.le hdM 2) (by positivity)
    have hpoly : 15 * δ * √L * (d + 1) * n * (d ^ 2 * L ^ 3) ≤ 30 * L * (2 * M) * M * (M ^ 2 * L ^ 3) :=
      mul_le_mul hb hc (by positivity) (by positivity)
    have h4 : L ^ 4 ≤ (400 * M) ^ 4 := pow_le_pow_left₀ hL0.le hLM 4
    have hg := pow_gap' hM 8 71 100 (by norm_num)
    norm_num at hg
    have h8 : 0 ≤ M ^ 8 := by positivity
    have hfin : 12 * 10 ^ 8 * (30 * L * (2 * M) * M * (M ^ 2 * L ^ 3)) ≤ M ^ 100 := by
      have h5 : M ^ 4 * L ^ 4 ≤ M ^ 4 * (400 * M) ^ 4 := mul_le_mul_of_nonneg_left h4 (by positivity)
      have e : 12 * 10 ^ 8 * (30 * L * (2 * M) * M * (M ^ 2 * L ^ 3)) = 7.2 * 10 ^ 10 * (M ^ 4 * L ^ 4) := by ring
      have e2 : M ^ 4 * (400 * M) ^ 4 = 400 ^ 4 * M ^ 8 := by ring
      rw [e]
      rw [e2] at h5
      linarith
    calc 6 * lam * (15 * δ * √L) * (d + 1) * (2 * n * (10 ^ 8 * d ^ 2 * L ^ 3))
        = lam * (12 * 10 ^ 8 * (15 * δ * √L * (d + 1) * n * (d ^ 2 * L ^ 3))) := by ring
      _ ≤ lam * (12 * 10 ^ 8 * (30 * L * (2 * M) * M * (M ^ 2 * L ^ 3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly (by norm_num)) hlam0.le
      _ ≤ lam * M ^ 100 := mul_le_mul_of_nonneg_left hfin hlam0.le
  · rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have hb : 15 * δ * √L * (d + 1) * d ≤ 30 * L * (2 * M) * M := mul_le_mul ha hdM hd0.le (by positivity)
    have hpoly : 15 * δ * √L * (d + 1) * d * n ≤ 30 * L * (2 * M) * M * M :=
      mul_le_mul hb hnM hn0.le (by positivity)
    have hg := pow_gap' hM 4 18 100 (by norm_num)
    norm_num at hg
    have h8 : 0 ≤ M ^ 4 := by positivity
    have hfin : 6 * (30 * L * (2 * M) * M * M) ≤ M ^ 100 := by
      have h5 : M ^ 3 * L ≤ M ^ 3 * (400 * M) := mul_le_mul_of_nonneg_left hLM (by positivity)
      have e : 6 * (30 * L * (2 * M) * M * M) = 360 * (M ^ 3 * L) := by ring
      rw [e]
      linarith
    calc 6 * lam * (15 * δ * √L) * (d + 1) * (d * n) = lam * (6 * (15 * δ * √L * (d + 1) * d * n)) := by ring
      _ ≤ lam * (6 * (30 * L * (2 * M) * M * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly (by norm_num)) hlam0.le
      _ ≤ lam * M ^ 100 := mul_le_mul_of_nonneg_left hfin hlam0.le
  · rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hpoly : (d + 1) * n * S ≤ 2 * M * M * M ^ 6 :=
      mul_le_mul (mul_le_mul hd1 hnM hn0.le (by positivity)) hS hS0.le (by positivity)
    have hg := pow_gap' hM 8 4 100 (by norm_num)
    norm_num at hg
    have h8 : 0 ≤ M ^ 8 := by positivity
    calc 6 * lam * (15 * δ * √L) * (d + 1) * (n * S) = 6 * (lam * (15 * δ * √L)) * ((d + 1) * n * S) := by ring
      _ ≤ 6 * 1 * (2 * M * M * M ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlamD (by norm_num)) hpoly (by positivity) (by norm_num)
      _ ≤ M ^ 100 := by linarith

theorem ks_Pb (hd : 1 ≤ d) (hn : 2 ≤ n) :
    6 * (anchorPar kStar d n).lam * (anchorPar kStar d n).Dmax * (d + 1) *
        (anchorPar kStar d n).cP ^ (-(1 / 4 : ℝ)) ≤
      min ((anchorPar kStar d n).lam / (2 * (anchorPar kStar d n).n * (anchorPar kStar d n).Fmax))
        (min ((anchorPar kStar d n).lam / (d * (anchorPar kStar d n).n))
          (1 / ((anchorPar kStar d n).n * (anchorPar kStar d n).SigInvMax))) := by
  have hM := two_le_MM (d := d) (n := n)
  have hL := ks_LP_ge (d := d) (n := n)
  have hS0 : 0 < (anchorPar kStar d n).SigInvMax := by
    rw [ks_SIM hd]
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    positivity
  have hS := SIM_le (n := n) hd
  rw [ks_Dmax, ks_Fmax, ks_cP, rpow_quarter, ks_n]
  obtain ⟨hδ1, hδ2⟩ := delta_bounds hd
  exact Pb_arith (by exact_mod_cast hd) d_le_MM (by exact_mod_cast (by omega : 1 ≤ n)) n_le_MM hM
    (by linarith) ks_LP_le hδ1 hδ2 (ks_lam hd) hS0 hS

/-! ## (K3) and (K4) -/

theorem m0_facts {d n L m0 : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hL : 1 ≤ L) (hm0 : 0 ≤ m0)
    (hm1 : m0 ≤ √(d / n)) (hm2 : m0 ≤ 1 / (d * √L)) :
    m0 * d ≤ 1 ∧ n * m0 ^ 2 ≤ d ∧ m0 * √(n * (3 * d * L)) ≤ 2 * d * L := by
  have hd0 : 0 < d := by linarith
  have hn0 : 0 < n := by linarith
  have hL0 : 0 < L := by linarith
  have hsL : 1 ≤ √L := Real.one_le_sqrt.2 hL
  refine ⟨?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right hm2 hd0.le
    have e : 1 / (d * √L) * d = 1 / √L := by field_simp
    rw [e] at h
    have : 1 / √L ≤ 1 := by rw [div_le_one (by positivity)]; exact hsL
    linarith
  · have h := pow_le_pow_left₀ hm0 hm1 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ hn0] at h
    linarith
  · calc m0 * √(n * (3 * d * L)) ≤ √(d / n) * √(n * (3 * d * L)) :=
          mul_le_mul_of_nonneg_right hm1 (Real.sqrt_nonneg _)
      _ = √(d / n * (n * (3 * d * L))) := (Real.sqrt_mul (by positivity) _).symm
      _ = √(3 * d ^ 2 * L) := by congr 1; field_simp
      _ ≤ 2 * d * L := by
          rw [Real.sqrt_le_left (by positivity)]
          have h3 : 3 * L ≤ 4 * L ^ 2 := by nlinarith
          have := mul_le_mul_of_nonneg_left h3 (sq_nonneg d)
          nlinarith

theorem eps_arith {d n L D m0 lam : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hL : 1 ≤ L) (hD : 15 ≤ D)
    (hm0 : 0 ≤ m0) (hm1 : m0 ≤ √(d / n)) (hm2 : m0 ≤ 1 / (d * √L)) (hlam : lam = 1 / (10 ^ 5 * d * L ^ 2)) :
    0 ≤ m0 * lam / 40 * (9 * d * L + 1) ∧ m0 * lam / 40 * (9 * d * L + 1) ≤ 1 / 1000 ∧
    0 ≤ 330 * (m0 * lam / 40) * √(n * (3 * d * L)) ∧ 330 * (m0 * lam / 40) * √(n * (3 * d * L)) ≤ 1 / 1000 ∧
    0 ≤ m0 / (40 * D) * lam / d ∧ m0 / (40 * D) * lam / d ≤ 1 / 1000 ∧
    0 ≤ n * (m0 * lam / 40) * (m0 * lam / 40 * (9 * d * L + 1)) ∧
    n * (m0 * lam / 40) * (m0 * lam / 40 * (9 * d * L + 1)) ≤ 1 / 1000 := by
  obtain ⟨h1, h2, h3⟩ := m0_facts hd hn hL hm0 hm1 hm2
  have hd0 : 0 < d := by linarith
  have hn0 : 0 < n := by linarith
  have hL0 : 0 < L := by linarith
  have hD0 : 0 < D := by linarith
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hk0 : lam * (10 ^ 5 * d * L ^ 2) = 1 := by rw [hlam]; exact one_div_mul_cancel (by positivity)
  have hk : lam * d * L ^ 2 = 1 / 10 ^ 5 := by linarith
  have hdL : 1 ≤ d * L := by nlinarith
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hlamL : lam * L ≤ 1 / 10 ^ 5 := by
    have := mul_le_mul_of_nonneg_left hdL (by positivity : (0 : ℝ) ≤ lam * L)
    linarith
  have hlamdL : lam * d * L ≤ 1 / 10 ^ 5 := by
    have := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ lam * d * L)
    linarith
  have hlamd : lam * d ≤ 1 / 10 ^ 5 := by
    have := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ lam * d)
    linarith
  have hlam1 : lam ≤ 1 / 10 ^ 5 := by
    have := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ lam)
    linarith
  have hm1' : m0 ≤ 1 := by nlinarith
  refine ⟨by positivity, ?_, by positivity, ?_, by positivity, ?_, by positivity, ?_⟩
  · calc m0 * lam / 40 * (9 * d * L + 1) ≤ m0 * lam / 40 * (10 * d * L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (m0 * d) * (lam * L) / 4 := by ring
      _ ≤ 1 * (1 / 10 ^ 5) / 4 := by
          have := mul_le_mul h1 hlamL (by positivity) (by norm_num)
          linarith
      _ ≤ 1 / 1000 := by norm_num
  · calc 330 * (m0 * lam / 40) * √(n * (3 * d * L)) = 8.25 * lam * (m0 * √(n * (3 * d * L))) := by ring
      _ ≤ 8.25 * lam * (2 * d * L) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 16.5 * (lam * d * L) := by ring
      _ ≤ 1 / 1000 := by linarith
  · have hk1 : m0 / (40 * D) ≤ 1 / 600 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hk2 : lam / d ≤ 1 / 10 ^ 5 := by
      rw [div_le_iff₀ hd0]
      nlinarith
    calc m0 / (40 * D) * lam / d = m0 / (40 * D) * (lam / d) := by ring
      _ ≤ 1 / 600 * (1 / 10 ^ 5) := mul_le_mul hk1 hk2 (by positivity) (by norm_num)
      _ ≤ 1 / 1000 := by norm_num
  · calc n * (m0 * lam / 40) * (m0 * lam / 40 * (9 * d * L + 1))
        ≤ n * (m0 * lam / 40) * (m0 * lam / 40 * (10 * d * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      _ = (n * m0 ^ 2) * (lam * (lam * d * L)) / 160 := by ring
      _ ≤ d * (lam * (1 / 10 ^ 5)) / 160 := by
          have := mul_le_mul h2 (mul_le_mul_of_nonneg_left hlamdL hlam0.le) (by positivity) hd0.le
          linarith
      _ = (lam * d) / 10 ^ 5 / 160 := by ring
      _ ≤ 1 / 1000 := by
          have : (lam * d) / 10 ^ 5 / 160 ≤ (1 / 10 ^ 5) / 10 ^ 5 / 160 := by gcongr
          linarith

theorem ks_hsL (d n : ℕ) : 1 ≤ √(anchorPar kStar d n).LP :=
  Real.one_le_sqrt.2 (le_trans (by norm_num) ks_LP_ge)

theorem ks_D15 (hd : 1 ≤ d) : 15 ≤ (anchorPar kStar d n).Dmax := by
  rw [ks_Dmax]
  obtain ⟨hδ1, -⟩ := delta_bounds hd
  have hs := ks_hsL d n
  have := mul_le_mul hδ1 hs (by norm_num) (by linarith)
  nlinarith

theorem ks_u (hd : 1 ≤ d) : (anchorPar kStar d n).kap * (anchorPar kStar d n).lam * (anchorPar kStar d n).Dmax =
    min (√((d : ℝ) / n)) (1 / (d * √(anchorPar kStar d n).LP)) * (anchorPar kStar d n).lam / 40 := by
  have hD := ks_D15 (n := n) hd
  have hD0 : (anchorPar kStar d n).Dmax ≠ 0 := by linarith
  show 1 / 2 * (anchorPar kStar d n).eta / 4 * (anchorPar kStar d n).lam * (anchorPar kStar d n).Dmax = _
  rw [ks_eta]
  field_simp
  ring

theorem ks_kap (hd : 1 ≤ d) : (anchorPar kStar d n).kap =
    min (√((d : ℝ) / n)) (1 / (d * √(anchorPar kStar d n).LP)) / (40 * (anchorPar kStar d n).Dmax) := by
  have hD := ks_D15 (n := n) hd
  have hD0 : (anchorPar kStar d n).Dmax ≠ 0 := by linarith
  show 1 / 2 * (anchorPar kStar d n).eta / 4 = _
  rw [ks_eta]
  field_simp
  ring

theorem ks_W2 : (anchorPar kStar d n).Wmax ^ 2 = 9 * d * (anchorPar kStar d n).LP := by
  have hL : 0 ≤ (anchorPar kStar d n).LP := le_trans (by norm_num) ks_LP_ge
  rw [ks_Wmax, mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem ks_eps (hd : 1 ≤ d) (hn : 2 ≤ n) :
    0 ≤ (anchorPar kStar d n).ybar ∧ (anchorPar kStar d n).ybar ≤ 1 / 1000 ∧
    0 ≤ (anchorPar kStar d n).epsB ∧ (anchorPar kStar d n).epsB ≤ 1 / 1000 ∧
    0 ≤ (anchorPar kStar d n).kap * (anchorPar kStar d n).lam / d ∧
    (anchorPar kStar d n).kap * (anchorPar kStar d n).lam / d ≤ 1 / 1000 ∧
    0 ≤ 0.97 * (anchorPar kStar d n).n * (anchorPar kStar d n).kap * (anchorPar kStar d n).lam *
      (anchorPar kStar d n).Dmax * (anchorPar kStar d n).ybar ∧
    0.97 * (anchorPar kStar d n).n * (anchorPar kStar d n).kap * (anchorPar kStar d n).lam *
      (anchorPar kStar d n).Dmax * (anchorPar kStar d n).ybar ≤ 1 / 1000 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hL1 : (1 : ℝ) ≤ (anchorPar kStar d n).LP := le_trans (by norm_num) ks_LP_ge
  have hm0 : 0 ≤ min (√((d : ℝ) / n)) (1 / (d * √(anchorPar kStar d n).LP)) :=
    le_min (Real.sqrt_nonneg _) (by positivity)
  obtain ⟨y0, y1, b0, b1, k0, k1, n0, n1⟩ := eps_arith hd1 hn1 hL1 (ks_D15 (n := n) hd) hm0 (min_le_left _ _)
    (min_le_right _ _) (ks_lam hd)
  have hu := ks_u (n := n) hd
  have hyb : (anchorPar kStar d n).ybar =
      min (√((d : ℝ) / n)) (1 / (d * √(anchorPar kStar d n).LP)) * (anchorPar kStar d n).lam / 40 *
        (9 * d * (anchorPar kStar d n).LP + 1) := by
    show (anchorPar kStar d n).kap * (anchorPar kStar d n).lam * (anchorPar kStar d n).Dmax *
      ((anchorPar kStar d n).Wmax ^ 2 + 1) = _
    rw [hu, ks_W2]
  have heB : (anchorPar kStar d n).epsB = 330 * (min (√((d : ℝ) / n)) (1 / (d * √(anchorPar kStar d n).LP)) *
      (anchorPar kStar d n).lam / 40) * √(n * (3 * d * (anchorPar kStar d n).LP)) := by
    show 330 * (anchorPar kStar d n).kap * (anchorPar kStar d n).lam * (anchorPar kStar d n).Dmax *
      √((anchorPar kStar d n).n * (3 * d * (anchorPar kStar d n).LP)) = _
    rw [show 330 * (anchorPar kStar d n).kap * (anchorPar kStar d n).lam * (anchorPar kStar d n).Dmax =
      330 * ((anchorPar kStar d n).kap * (anchorPar kStar d n).lam * (anchorPar kStar d n).Dmax) by ring, hu, ks_n]
  have hkl : (anchorPar kStar d n).kap * (anchorPar kStar d n).lam / d =
      min (√((d : ℝ) / n)) (1 / (d * √(anchorPar kStar d n).LP)) / (40 * (anchorPar kStar d n).Dmax) *
        (anchorPar kStar d n).lam / d := by rw [ks_kap hd]
  have hnn : 0.97 * (anchorPar kStar d n).n * (anchorPar kStar d n).kap * (anchorPar kStar d n).lam *
      (anchorPar kStar d n).Dmax * (anchorPar kStar d n).ybar =
      0.97 * (n * (min (√((d : ℝ) / n)) (1 / (d * √(anchorPar kStar d n).LP)) * (anchorPar kStar d n).lam / 40) *
        (min (√((d : ℝ) / n)) (1 / (d * √(anchorPar kStar d n).LP)) * (anchorPar kStar d n).lam / 40 *
          (9 * d * (anchorPar kStar d n).LP + 1))) := by
    rw [← hyb, ← hu, ks_n]
    ring
  rw [hnn, hyb, heB, hkl]
  exact ⟨y0, y1, b0, b1, k0, k1, by positivity, by linarith⟩

theorem ks_K3 (hd : 1 ≤ d) (hn : 2 ≤ n) : (anchorPar kStar d n).epsTwo ≤ 1 / 5 := by
  obtain ⟨y0, y1, b0, b1, k0, k1, n0, n1⟩ := ks_eps hd hn
  show (anchorPar kStar d n).epsB * (1 + (anchorPar kStar d n).ybar) +
    (anchorPar kStar d n).kap * (anchorPar kStar d n).lam / d +
    0.97 * (anchorPar kStar d n).n * (anchorPar kStar d n).kap * (anchorPar kStar d n).lam *
      (anchorPar kStar d n).Dmax * (anchorPar kStar d n).ybar ≤ 1 / 5
  have := mul_le_mul b1 (show 1 + (anchorPar kStar d n).ybar ≤ 1 + 1 / 1000 by linarith) (by linarith)
    (by norm_num)
  linarith

set_option linter.constructorNameAsVariable false in
-- the linter's walk over this proof term exceeds the default recursion depth
theorem ks_K4 (hd : 1 ≤ d) (hn : 2 ≤ n) : (anchorPar kStar d n).epsS ≤ 1 / 10 := by
  obtain ⟨y0, y1, b0, b1, k0, k1, n0, n1⟩ := ks_eps hd hn
  have h2 := ks_K3 hd hn
  have hexp : exp (anchorPar kStar d n).epsTwo ≤ 3 :=
    (exp_le_exp.2 (h2.trans (by norm_num))).trans ((Real.exp_one_lt_d9).le.trans (by norm_num))
  have hO : (anchorPar kStar d n).epsOne ≤ 9 / 1000 := by
    show exp (anchorPar kStar d n).epsTwo *
      (2 * (anchorPar kStar d n).epsB + (anchorPar kStar d n).kap * (anchorPar kStar d n).lam / d) ≤ _
    have h3 : 2 * (anchorPar kStar d n).epsB + (anchorPar kStar d n).kap * (anchorPar kStar d n).lam / d ≤
      3 / 1000 := by linarith
    have := mul_le_mul hexp h3 (by linarith) (by norm_num)
    linarith
  have hO0 : 0 ≤ (anchorPar kStar d n).epsOne := mul_nonneg (exp_pos _).le (by linarith)
  have hM := two_le_MM (d := d) (n := n)
  have hSq := sqrt_SIM_le (n := n) hd
  have hS := SIM_le (n := n) hd
  have hS0 : 0 ≤ (anchorPar kStar d n).SigInvMax := by rw [ks_SIM hd]; positivity
  have hg3 := pow_gap' hM 3 2 400 (by norm_num)
  have hg6 := pow_gap' hM 6 10 400 (by norm_num)
  norm_num at hg3 hg6
  have hs2 : √(2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hP : 0 < (anchorPar kStar d n).cP := by rw [ks_cP]; positivity
  have hr : √2 * √(anchorPar kStar d n).SigInvMax / (anchorPar kStar d n).cP ≤ 1 / 2 := by
    rw [ks_cP, div_le_iff₀ (by positivity)]
    have := mul_le_mul hs2 hSq (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have hr0 : 0 ≤ √2 * √(anchorPar kStar d n).SigInvMax / (anchorPar kStar d n).cP := by positivity
  have hq : 8 * (anchorPar kStar d n).SigInvMax / (anchorPar kStar d n).cP ≤ 1 / 100 := by
    rw [ks_cP, div_le_iff₀ (by positivity)]
    have h6 : 0 ≤ MM d n ^ 6 := by positivity
    linarith
  show (anchorPar kStar d n).epsOne * (1 + √2 * √(anchorPar kStar d n).SigInvMax / (anchorPar kStar d n).cP) ^ 2 +
    8 * (anchorPar kStar d n).SigInvMax / (anchorPar kStar d n).cP ≤ 1 / 10
  have hsq : (1 + √2 * √(anchorPar kStar d n).SigInvMax / (anchorPar kStar d n).cP) ^ 2 ≤ (3 / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have := mul_le_mul hO hsq (by positivity) (by norm_num)
  linarith

/-! ## (P-c) -/

set_option linter.constructorNameAsVariable false in
-- the linter's walk over this proof term exceeds the default recursion depth
theorem Pc_final {d n M P L lam F κ s τ R b E1 E2 T : ℝ} (hd : 1 ≤ d) (hdM : d ≤ M) (hn : 1 ≤ n)
    (hnM : n ≤ M) (hM : 2 ≤ M) (hP : M ^ 3 * 2 ^ 29 ≤ P) (hL : 1 ≤ L) (hLM : L ≤ 400 * M) (hlam0 : 0 < lam)
    (hlamF : lam * F = 1000 * d * L) (hκ : κ ≤ 2 * lam) (hs0 : 0 ≤ s) (hs : s ≤ 2)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 * P⁻¹) (hR0 : 0 ≤ R) (hR : R ≤ 22 * F) (hb0 : 0 ≤ b) (hb : b ≤ 2 / lam)
    (hE10 : 0 ≤ E1) (hE20 : 0 ≤ E2) (hE : E1 * E2 ≤ P⁻¹) (hT : 1 ≤ T) :
    κ * s * (τ / 2 * (R + b * d) + 8 * E1 * E2 * (R / T + b)) ≤ 2 / n := by
  have hd0 : 0 < d := by linarith
  have hn0 : 0 < n := by linarith
  have hM0 : 0 < M := by linarith
  have hL0 : 0 < L := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hI0 : 0 < P⁻¹ := inv_pos.2 hP0
  have hRT : R / T ≤ R := div_le_self hR0 hT
  have hRT0 : 0 ≤ R / T := div_nonneg hR0 (by linarith)
  have hlb : lam * b ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left hb hlam0.le
    have e : lam * (2 / lam) = 2 := by field_simp
    linarith
  have hlR : lam * R ≤ 22000 * d * L := by
    have := mul_le_mul_of_nonneg_left hR hlam0.le
    linarith
  have h1 : lam * (R + b * d) ≤ 22000 * d * L + 2 * d := by
    have := mul_le_mul_of_nonneg_right hlb hd0.le
    linarith
  have h2 : lam * (R / T + b) ≤ 22000 * d * L + 2 := by
    have := mul_le_mul_of_nonneg_left hRT hlam0.le
    linarith
  have hdl1 : d ≤ d * L := by nlinarith
  have hdL : 1 ≤ d * L := by nlinarith
  have hX0 : 0 ≤ τ / 2 * (R + b * d) + 8 * E1 * E2 * (R / T + b) := by positivity
  have hks : κ * s ≤ 4 * lam := by
    have := mul_le_mul hκ hs hs0 (by linarith : 0 ≤ 2 * lam)
    linarith
  have hA0 : 0 ≤ lam * (R + b * d) := by positivity
  have hB0 : 0 ≤ lam * (R / T + b) := by positivity
  calc κ * s * (τ / 2 * (R + b * d) + 8 * E1 * E2 * (R / T + b))
      ≤ 4 * lam * (τ / 2 * (R + b * d) + 8 * E1 * E2 * (R / T + b)) := mul_le_mul_of_nonneg_right hks hX0
    _ = 2 * τ * (lam * (R + b * d)) + 32 * (E1 * E2) * (lam * (R / T + b)) := by ring
    _ ≤ 2 * (2 * P⁻¹) * (22000 * d * L + 2 * d) + 32 * P⁻¹ * (22000 * d * L + 2) :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hτ (by norm_num)) h1 hA0 (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num)) h2 hB0 (by positivity))
    _ = P⁻¹ * (4 * (22000 * d * L + 2 * d) + 32 * (22000 * d * L + 2)) := by ring
    _ ≤ P⁻¹ * (10 ^ 6 * (d * L)) := mul_le_mul_of_nonneg_left (by linarith) hI0.le
    _ ≤ 2 / n := by
        rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : d * L * n ≤ M * (400 * M) * M :=
          mul_le_mul (mul_le_mul hdM hLM hL0.le hM0.le) hnM hn0.le (by positivity)
        have : 0 ≤ M ^ 3 := by positivity
        linarith

theorem ks_hexpL : exp (anchorPar kStar d n).LP = (MM d n ^ 200) ^ 2 := by
  have hM := two_le_MM (d := d) (n := n)
  rw [ks_LP, show 400 * log (MM d n) = log ((MM d n ^ 200) ^ 2) by rw [Real.log_pow, Real.log_pow]; push_cast; ring,
    Real.exp_log (by positivity)]

theorem ks_hexpL2 : exp ((anchorPar kStar d n).LP / 2) = MM d n ^ 200 := by
  have hM := two_le_MM (d := d) (n := n)
  rw [ks_LP, show 400 * log (MM d n) / 2 = log (MM d n ^ 200) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_log (by positivity)]

theorem ks_exp_half : exp (1 / 2 : ℝ) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have e : exp (1 / 2 : ℝ) * exp (1 / 2) = exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- (P-c) on variables: the focus remainder at the closed forms of `kStar` is at most `2/n`. -/
theorem Pc_gen {d : ℕ} {n M P L lam F D1 sig1 q kap b2 T : ℝ} (hd : 1 ≤ d) (hdM : (d : ℝ) ≤ M) (hn : 1 ≤ n)
    (hnM : n ≤ M) (hM : 2 ≤ M) (hP : M ^ 3 * 2 ^ 29 ≤ P) (hL : 277 ≤ L) (hLM : L ≤ 400 * M)
    (hexpL : exp L = P ^ 2) (hexpL2 : exp (L / 2) = P) (hlam : lam = 1 / (10 ^ 5 * d * L ^ 2))
    (hF : F = 10 ^ 8 * (d : ℝ) ^ 2 * L ^ 3) (hD1 : D1 = √(2 * F)) (hsig : sig1 = √(d : ℝ) / d)
    (hq : q = log 2 ^ 2 / L) (hkap : kap = lam / ((1 - lam) * √(1 / 2))) (hb2 : b2 = (2 - lam) / lam)
    (hT : T = q / (kap ^ 2 * b2)) :
    kap * (√2 * sig1) * (exp (-((log 2 - q / 2) ^ 2 / (2 * q))) / 2 * ((3.31 * D1) ^ 2 + b2 * d) +
      8 * √2 ^ d * exp (-(T / 8)) * ((3.31 * D1) ^ 2 / T + b2)) ≤ 2 / n := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ (by linarith)
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hL0 : 0 < L := by linarith
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ (by linarith)
  have hdL2 : 1 ≤ (d : ℝ) * L ^ 2 := one_le_mul_of_one_le_of_one_le hd1 hL2
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hk0 : lam * (10 ^ 5 * d * L ^ 2) = 1 := by rw [hlam]; exact one_div_mul_cancel (by positivity)
  have hlam1 : lam ≤ 1 / 10 ^ 5 := by
    have := mul_le_mul_of_nonneg_left hdL2 hlam0.le
    linarith
  have hlamF : lam * F = 1000 * d * L := by
    rw [hlam, hF, one_div_mul_eq_div, div_eq_iff (by positivity)]
    ring
  -- the factor `κ = λ/((1 - λ)(1/2)^{1/2})`
  have hs12 : (0.7 : ℝ) ≤ √(1 / 2) := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hden : 1 / 2 ≤ (1 - lam) * √(1 / 2) := by
    have := mul_le_mul (show (0.99 : ℝ) ≤ 1 - lam by linarith) hs12 (by norm_num) (by linarith)
    linarith
  have hκ0 : 0 ≤ kap := by rw [hkap]; exact div_nonneg hlam0.le (by linarith)
  have hκpos : 0 < kap := by rw [hkap]; exact div_pos hlam0 (by linarith)
  have hκ : kap ≤ 2 * lam := by
    rw [hkap, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hden (show (0 : ℝ) ≤ 2 * lam by linarith)
    linarith
  -- the scale `2^{1/2} σ₁ ≤ 2`
  have hs2 : √(2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsd : √(d : ℝ) / d ≤ 1 := by obtain ⟨-, h⟩ := delta_bounds hd; linarith
  have hs0 : 0 ≤ √2 * sig1 := by rw [hsig]; positivity
  have hs : √2 * sig1 ≤ 2 := by
    rw [hsig]
    have := mul_le_mul hs2 hsd (by positivity) (by norm_num)
    linarith
  -- the focus level `q = (log 2)²/L` and the tail `τ_q`
  have ha := Real.log_two_gt_d9
  have ha' := Real.log_two_lt_d9
  have hq0 : 0 < q := by
    rw [hq]
    have : 0 < log 2 := by linarith
    positivity
  have hLq : L * q = log 2 ^ 2 := by rw [hq]; field_simp
  have haq : log 2 * q ≤ q := mul_le_of_le_one_left hq0.le (by linarith)
  have hexpo : L / 2 - 1 / 2 ≤ (log 2 - q / 2) ^ 2 / (2 * q) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [sq_nonneg q]
  have hτ : exp (-((log 2 - q / 2) ^ 2 / (2 * q))) ≤ 2 * P⁻¹ := by
    calc exp (-((log 2 - q / 2) ^ 2 / (2 * q))) ≤ exp (-(L / 2 - 1 / 2)) := exp_le_exp.2 (neg_le_neg hexpo)
      _ = exp (1 / 2) * (exp (L / 2))⁻¹ := by
          rw [← Real.exp_neg, ← Real.exp_add]
          congr 1
          ring
      _ ≤ 2 * P⁻¹ := by
          rw [hexpL2]
          exact mul_le_mul_of_nonneg_right ks_exp_half (by positivity)
  -- the second moment `(3.31 D₁)² ≤ 22 F_max` and `β² ≤ 2/λ`
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hD1sq : D1 ^ 2 = 2 * F := by rw [hD1]; exact Real.sq_sqrt (by linarith)
  have hR : (3.31 * D1) ^ 2 ≤ 22 * F := by
    rw [mul_pow, hD1sq]
    linarith
  have hb0 : 0 ≤ b2 := by rw [hb2]; exact div_nonneg (by linarith) hlam0.le
  have hbpos : 0 < b2 := by rw [hb2]; exact div_pos (by linarith) hlam0
  have hb : b2 ≤ 2 / lam := by rw [hb2]; exact div_le_div_of_nonneg_right (by linarith) hlam0.le
  -- the tail level `T = q/(κ² β²) ≥ 6000 d L`
  have hKB : kap ^ 2 * b2 ≤ 8 * lam := by
    have h1 : kap ^ 2 ≤ (2 * lam) ^ 2 := pow_le_pow_left₀ hκ0 hκ 2
    have h2 := mul_le_mul h1 hb hb0 (by positivity)
    have e : (2 * lam) ^ 2 * (2 / lam) = 8 * lam := by
      field_simp
      ring
    linarith
  have ha2 : 0.48 ≤ log 2 ^ 2 := by
    have := mul_le_mul ha.le ha.le (by norm_num) (by linarith)
    linarith
  have hTge : 6000 * d * L ≤ T := by
    rw [hT]
    calc 6000 * d * L ≤ q / (8 * lam) := by
          rw [le_div_iff₀ (by positivity), hq, le_div_iff₀ hL0]
          linarith
      _ ≤ q / (kap ^ 2 * b2) := div_le_div_of_nonneg_left hq0.le (by positivity) hKB
  have hdl1 : (d : ℝ) ≤ d * L := le_mul_of_one_le_right (by linarith) (by linarith)
  have hdl2 : L ≤ d * L := le_mul_of_one_le_left (by linarith) hd1
  have hE : √(2 : ℝ) ^ d * exp (-(T / 8)) ≤ P⁻¹ := by
    have h1 : √(2 : ℝ) ^ d ≤ exp d := by
      calc √(2 : ℝ) ^ d ≤ (exp 1) ^ d :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) (hs2.trans (by linarith [Real.exp_one_gt_d9])) d
        _ = exp d := by rw [← Real.exp_natCast_mul, mul_one]
    have h2 : exp (-(T / 8)) ≤ exp (-(d + L)) := exp_le_exp.2 (by linarith)
    calc √(2 : ℝ) ^ d * exp (-(T / 8)) ≤ exp d * exp (-(d + L)) :=
          mul_le_mul h1 h2 (exp_pos _).le (exp_pos _).le
      _ = (exp L)⁻¹ := by
          rw [← Real.exp_add, ← Real.exp_neg]
          congr 1
          ring
      _ = (P ^ 2)⁻¹ := by rw [hexpL]
      _ ≤ P⁻¹ := inv_anti₀ hP0 (le_self_pow₀ hP1 (by norm_num))
  exact Pc_final hd1 hdM hn hnM hM hP (by linarith) hLM hlam0 hlamF hκ hs0 hs (exp_pos _).le hτ (sq_nonneg _) hR
    hb0 hb (by positivity) (exp_pos _).le hE (by linarith)

/-- (P-c) at `kStar`. -/
theorem ks_Pc (hd : 1 ≤ d) (hn : 2 ≤ n) :
    (anchorPar kStar d n).focusErr ≤ 2 / (anchorPar kStar d n).n := by
  unfold LGPar.focusErr
  rw [ks_n]
  exact Pc_gen hd d_le_MM (by exact_mod_cast (by omega : 1 ≤ n)) n_le_MM two_le_MM
    (pow_gap' two_le_MM 3 29 200 (by norm_num)) ks_LP_ge ks_LP_le ks_hexpL
    ks_hexpL2 (ks_lam hd) ks_Fmax rfl rfl rfl rfl rfl rfl

/-! ## The horizon -/

/-- The horizon condition on variables, at `C_hor = 2^200`: with `x = 2d/h`, `ℓ = log x`, `Y = C d³ ℓ⁸/h²` and
`Y ≤ N < Y + 1`, the size `M = max(2, N, d, d^{1/2})` is at most `x^214`, so `L = 400 log M ≤ 2^17 ℓ` and
`2^73 d³ L⁷ ≤ h² N`, which gives the three clauses. -/
theorem Hor_gen {d : ℕ} {C h x ℓ Y N M L F D e : ℝ} (hd : 1 ≤ d) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hC : C = 2 ^ 200) (hx : x = 2 * d / h) (hℓ : ℓ = log x) (hY : Y = C * (d : ℝ) ^ 3 * ℓ ^ 8 / h ^ 2)
    (hN : Y ≤ N) (hN' : N < Y + 1) (hM : M = max (max 2 N) (max (d : ℝ) √(d : ℝ))) (hL : L = 400 * log M)
    (hF : F = 10 ^ 8 * (d : ℝ) ^ 2 * L ^ 3) (hD : D = 15 * (1 + √(d : ℝ) / d) * √L)
    (he : e = 1 / 5 / D * min (√((d : ℝ) / N)) (1 / (d * √L))) :
    2 ≤ N ∧ 5 * (F / e) / N ≤ h ∧ 3 * d * L ≤ N := by
  subst hF
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hC0 : 0 < C := by rw [hC]; positivity
  -- `x = 2d/h ≥ 2` dominates `d`, `1/h` and `ℓ = log x ≥ log 2`
  have hx2 : 2 ≤ x := by rw [hx, le_div_iff₀ hh0]; linarith
  have hdx : (d : ℝ) ≤ x := by
    rw [hx, le_div_iff₀ hh0]
    have := mul_le_mul_of_nonneg_left hh1 (by linarith : (0 : ℝ) ≤ d)
    linarith
  have hhx : 1 / h ≤ x := by rw [hx]; exact div_le_div_of_nonneg_right (by linarith) hh0.le
  have ha := Real.log_two_gt_d9
  have hl2 : log 2 ≤ ℓ := by rw [hℓ]; exact Real.log_le_log (by norm_num) hx2
  have hl0 : 1 / 2 ≤ ℓ := by linarith
  have hlog : 0 < ℓ := by linarith
  have hlx : ℓ ≤ x := by rw [hℓ]; linarith [Real.log_le_sub_one_of_pos (show 0 < x by linarith)]
  -- `Y ≥ 2^192 d³`
  have hl8 : (1 / 2 : ℝ) ^ 8 ≤ ℓ ^ 8 := pow_le_pow_left₀ (by norm_num) hl0 8
  have hCl : 2 ^ 192 ≤ C * ℓ ^ 8 := by
    have h1 := mul_le_mul_of_nonneg_left hl8 hC0.le
    have e : C * (1 / 2 : ℝ) ^ 8 = 2 ^ 192 := by rw [hC]; norm_num
    linarith
  have hh2 : h ^ 2 ≤ 1 := pow_le_one₀ hh0.le hh1
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hYh : Y * h ^ 2 = C * (d : ℝ) ^ 3 * ℓ ^ 8 := by rw [hY, div_mul_cancel₀ _ (by positivity)]
  have hYge : C * (d : ℝ) ^ 3 * ℓ ^ 8 ≤ Y := by
    have := mul_le_mul_of_nonneg_left hh2 hY0
    linarith
  have hd3 : (d : ℝ) ≤ d ^ 3 := le_self_pow₀ hd1 (by norm_num)
  have hY192 : 2 ^ 192 * (d : ℝ) ^ 3 ≤ Y := by
    have := mul_le_mul_of_nonneg_right hCl (by positivity : (0 : ℝ) ≤ d ^ 3)
    linarith
  have hY2 : 2 ≤ Y := by linarith
  have hN2 : 2 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  -- `M ≤ x^214`, so `L ≤ 2^17 ℓ`
  have hx1 : 1 ≤ x := by linarith
  have hxx : x ≤ x ^ 214 := le_self_pow₀ hx1 (by norm_num)
  have hsd : √(d : ℝ) ≤ d := by
    rw [Real.sqrt_le_left (by linarith)]
    have := mul_le_mul_of_nonneg_left hd1 (by linarith : (0 : ℝ) ≤ d)
    linarith
  have h2Y : 2 * Y ≤ x ^ 214 := by
    have e : 2 * Y = 2 * C * (d : ℝ) ^ 3 * ℓ ^ 8 * (1 / h) ^ 2 := by rw [hY]; ring
    have h201 : 2 * C ≤ x ^ 201 := by
      rw [hC, ← pow_succ']
      exact pow_le_pow_left₀ (by norm_num) hx2 201
    have h3 : (d : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by linarith) hdx 3
    have h8 : ℓ ^ 8 ≤ x ^ 8 := pow_le_pow_left₀ hlog.le hlx 8
    have hh : (1 / h) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hhx 2
    rw [e, show x ^ 214 = x ^ 201 * x ^ 3 * x ^ 8 * x ^ 2 by ring]
    exact mul_le_mul (mul_le_mul (mul_le_mul h201 h3 (by positivity) (by positivity)) h8 (by positivity)
      (by positivity)) hh (by positivity) (by positivity)
  have hMx : M ≤ x ^ 214 := by
    rw [hM]
    exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  have hM2 : 2 ≤ M := by rw [hM]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hlogM : log M ≤ 214 * ℓ := by
    have := Real.log_le_log (by linarith) hMx
    rw [Real.log_pow, ← hℓ] at this
    exact_mod_cast this
  have hL1 : 277 ≤ L := by
    have := Real.log_le_log (by norm_num) hM2
    rw [hL]
    linarith
  have hL0 : 0 < L := by linarith
  have hLl : L ≤ 2 ^ 17 * ℓ := by
    have e : (2 : ℝ) ^ 17 = 131072 := by norm_num
    rw [hL, e]
    linarith
  -- `2^73 d³ L⁷ ≤ h² N`
  have hL7 : L ^ 7 ≤ (2 ^ 17) ^ 7 * ℓ ^ 7 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hL0.le hLl 7
  have hl7 : ℓ ^ 7 ≤ 2 ^ 8 * ℓ ^ 8 := by
    have h0 : 0 ≤ ℓ ^ 7 := pow_nonneg hlog.le 7
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 ^ 8 * ℓ by linarith) h0
    have e : ℓ ^ 7 * (2 ^ 8 * ℓ) = 2 ^ 8 * ℓ ^ 8 := by ring
    linarith
  have hkey : 2 ^ 73 * L ^ 7 ≤ C * ℓ ^ 8 := by
    have e1 : (2 : ℝ) ^ 73 * (2 ^ 17) ^ 7 = 2 ^ 192 := by norm_num
    have e2 : C = 2 ^ 192 * 2 ^ 8 := by rw [hC]; norm_num
    calc 2 ^ 73 * L ^ 7 ≤ 2 ^ 73 * ((2 ^ 17) ^ 7 * ℓ ^ 7) := mul_le_mul_of_nonneg_left hL7 (by positivity)
      _ = 2 ^ 192 * ℓ ^ 7 := by rw [← e1]; ring
      _ ≤ 2 ^ 192 * (2 ^ 8 * ℓ ^ 8) := mul_le_mul_of_nonneg_left hl7 (by positivity)
      _ = C * ℓ ^ 8 := by rw [e2]; ring
  have hK : 2 ^ 73 * (d : ℝ) ^ 3 * L ^ 7 ≤ h ^ 2 * N := by
    have h1 := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ d ^ 3)
    have h2 := mul_le_mul_of_nonneg_right hN (sq_nonneg h)
    linarith
  -- the clause `3 d L ≤ N`
  have hhN : h ^ 2 * N ≤ N := by
    have := mul_le_mul_of_nonneg_right hh2 hN0.le
    linarith
  have hdL : (d : ℝ) * L ≤ d ^ 3 * L ^ 7 :=
    mul_le_mul hd3 (le_self_pow₀ (by linarith) (by norm_num)) hL0.le (by positivity)
  have hdL0 : 0 ≤ (d : ℝ) * L := by positivity
  refine ⟨hN2, ?_, by linarith⟩
  -- the clause `5 F_max/η ≤ h N`
  have hδ := delta_bounds hd
  have hsL0 : 0 < √L := Real.sqrt_pos.2 hL0
  have hD0 : 0 < D := by
    rw [hD]
    have := hδ.1
    positivity
  have hD30 : D ≤ 30 * √L := by
    rw [hD]
    have := mul_le_mul_of_nonneg_right hδ.2 hsL0.le
    linarith
  have hDsq : D ^ 2 ≤ 900 * L := by
    have := pow_le_pow_left₀ hD0.le hD30 2
    rw [mul_pow, Real.sq_sqrt hL0.le] at this
    linarith
  have hKa : (25 * (10 ^ 8 * (d : ℝ) ^ 2 * L ^ 3) * D) ^ 2 ≤ 2 ^ 73 * (d : ℝ) ^ 4 * L ^ 7 := by
    have h0 : 0 ≤ (d : ℝ) ^ 4 * L ^ 6 := by positivity
    have := mul_le_mul_of_nonneg_left hDsq h0
    have h1 : (0 : ℝ) ≤ d ^ 4 * L ^ 7 := by positivity
    linarith
  have hKb : 25 * (10 ^ 8 * (d : ℝ) ^ 2 * L ^ 3) * D * (d * √L) ≤ 2 ^ 37 * (d : ℝ) ^ 3 * L ^ 4 := by
    have h0 : 0 ≤ (d : ℝ) ^ 3 * L ^ 3 * √L := by positivity
    have := mul_le_mul_of_nonneg_left hD30 h0
    have e : (d : ℝ) ^ 3 * L ^ 3 * √L * (30 * √L) = 30 * (d ^ 3 * L ^ 4) := by
      rw [show (d : ℝ) ^ 3 * L ^ 3 * √L * (30 * √L) = 30 * (d ^ 3 * L ^ 3 * (√L * √L)) by ring,
        Real.mul_self_sqrt hL0.le]
      ring
    have h1 : (0 : ℝ) ≤ d ^ 3 * L ^ 4 := by positivity
    linarith
  obtain ⟨m, hm⟩ : ∃ m, m = min (√((d : ℝ) / N)) (1 / (d * √L)) := ⟨_, rfl⟩
  rw [← hm] at he
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min (Real.sqrt_pos.2 (by positivity)) (by positivity)
  have hK0 : 0 ≤ 25 * (10 ^ 8 * (d : ℝ) ^ 2 * L ^ 3) * D := by positivity
  have ha' : 25 * (10 ^ 8 * (d : ℝ) ^ 2 * L ^ 3) * D / (h * N) ≤ √((d : ℝ) / N) := by
    rw [Real.le_sqrt (by positivity) (by positivity), div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ d)
    have h2 : (25 * (10 ^ 8 * (d : ℝ) ^ 2 * L ^ 3) * D) ^ 2 ≤ d * (h ^ 2 * N) := by linarith
    have := mul_le_mul_of_nonneg_right h2 hN0.le
    linarith
  have hb' : 25 * (10 ^ 8 * (d : ℝ) ^ 2 * L ^ 3) * D / (h * N) ≤ 1 / (d * √L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hL47 : (d : ℝ) ^ 3 * L ^ 4 ≤ d ^ 3 * L ^ 7 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)
    have hd3L4 : (0 : ℝ) ≤ d ^ 3 * L ^ 4 := by positivity
    have hhh : h * h ≤ h * 1 := mul_le_mul_of_nonneg_left hh1 hh0.le
    have hhN' := mul_le_mul_of_nonneg_right hhh hN0.le
    linarith
  have hmin : 25 * (10 ^ 8 * (d : ℝ) ^ 2 * L ^ 3) * D / (h * N) ≤ m := by rw [hm]; exact le_min ha' hb'
  have hmin' := (div_le_iff₀ (by positivity : (0 : ℝ) < h * N)).1 hmin
  rw [he, div_le_iff₀ hN0, mul_div_assoc', div_le_iff₀ (by positivity)]
  have e1 : h * N * (1 / 5 / D * m) = h * N * m / (5 * D) := by ring
  rw [e1, le_div_iff₀ (by positivity)]
  linarith

theorem le_anchorHorizon (k : LGConst) (d : ℕ) (h : ℝ) :
    k.Chor * (d : ℝ) ^ 3 * log (2 * d / h) ^ 8 / h ^ 2 ≤ anchorHorizon k d h :=
  Nat.le_ceil _

theorem anchorHorizon_lt (k : LGConst) (d : ℕ) (h : ℝ) (hk : 0 < k.Chor) :
    (anchorHorizon k d h : ℝ) < k.Chor * (d : ℝ) ^ 3 * log (2 * d / h) ^ 8 / h ^ 2 + 1 :=
  Nat.ceil_lt_add_one (by positivity)

theorem MM_eq : MM d n = max (max 2 (n : ℝ)) (max (d : ℝ) √(d : ℝ)) := rfl

theorem kStar_Chor_pos : 0 < kStar.Chor := by rw [kStar_Chor]; positivity

/-- The horizon condition at `kStar`. -/
theorem kStar_horizonOK : kStar.HorizonOK := by
  intro d hd h hh0 hh1
  have hN := le_anchorHorizon kStar d h
  have hN' := anchorHorizon_lt kStar d h kStar_Chor_pos
  obtain ⟨h1, h2, h3⟩ := Hor_gen (M := MM d (anchorHorizon kStar d h)) hd hh0 hh1 kStar_Chor rfl rfl rfl hN hN'
    MM_eq (ks_LP (d := d) (n := anchorHorizon kStar d h)) ks_Fmax ks_Dmax ks_eta
  exact ⟨by exact_mod_cast h1, h2, h3⟩

/-- **ExistsValid**: the constants `kStar` satisfy `LGConst.Valid`, the size conditions at every `(d, n)` with `d ≥ 1`,
`n ≥ 2`, and the horizon condition. -/
theorem existsValid : ExistsValid :=
  ⟨kStar, kStar_valid, fun d n hd hn => ⟨ks_Pa hd hn, ks_Pb hd hn, ks_Pc hd hn, ks_Pd (n := n) hd,
    ks_K2b (d := d) (n := n), ks_K2c (n := n) hd, ks_K3 hd hn, ks_K4 hd hn⟩, kStar_horizonOK⟩

end BcoDim.Anchor
