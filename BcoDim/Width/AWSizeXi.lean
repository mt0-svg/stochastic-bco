/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.CSPath

@[expose] public section

/-!
# The size of `λ Ξ`

For the block `anchorPar k d n` with `Blk k d n` and `d ≤ n`: `λ (d + 16 F_max + Ξ)/4 ≤ K_X d L_P`, with `Ξ = xiCS`
the remainder of Lemma C.5 of the paper and `K_X = c_λ (1 + 5 C_F^{1/2} + 100 c_η (1 + c_η + C_W²))` (`awKX`),
a constant of `k` alone. Term by term, from `λ = c_λ/(C_F^{1/2} d L_P²)`, `λ D₁ = 2^{1/2} c_λ L_P^{-1/2}`,
`λ F_max = c_λ C_F^{1/2} d L_P`, `η D_max ≤ c_η (d/n)^{1/2}`, (P-a), `ȳ ≤ 1/4`, `ε_S ≤ 1/10`, `ϱ ≤ 1.25` and
`log n ≤ L_P/6`.
-/

open Real
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

/-- `K_X = c_λ (1 + 5 C_F^{1/2} + 100 c_η (1 + c_η + C_W²))`. -/
noncomputable def awKX (k : LGConst) : ℝ := k.clam * (1 + 5 * √k.CF + 100 * k.ceta * (1 + k.ceta + k.CW ^ 2))

/-- `√(C_F d² L³ L) = √C_F d L²`. -/
theorem axi_sqrt_FL (CF d L : ℝ) (hCF : 1 ≤ CF) (hd : 0 ≤ d) :
    √(CF * d ^ 2 * L ^ 3 * L) = √CF * d * L ^ 2 := by
  have h1 : CF * d ^ 2 * L ^ 3 * L = (√CF * d * L ^ 2) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    ring
  rw [h1, Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hd) (sq_nonneg _))]

/-- `c / √(F L) · √(2 F) · √L = √2 c`. -/
theorem axi_key3 (clam F L : ℝ) (hF : 0 < F) (hL : 0 < L) :
    clam / √(F * L) * √(2 * F) * √L = √2 * clam := by
  rw [Real.sqrt_mul hF.le L, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) F]
  have h1 : 0 < √F := Real.sqrt_pos.2 hF
  have h2 : 0 < √L := Real.sqrt_pos.2 hL
  field_simp

/-- `√x ≤ y` from `x ≤ y²`, for `y ≥ 0`. -/
theorem axi_sqrt_le (x y : ℝ) (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := by
  calc √x ≤ √(y ^ 2) := Real.sqrt_le_sqrt h
    _ = y := Real.sqrt_sq hy

/-- The final algebra of `λ N̄_A`: `T = 396 a b c` with `a² L = c_λ²` and `c² ≤ n L/2`, `n b² ≤ c_η² d`. -/
theorem axi_nA_bound (T a b c L n d cc clam : ℝ) (hT : T = 396 * a * b * c) (ha : 0 ≤ a) (hb0 : 0 ≤ b)
    (hc0 : 0 ≤ c) (hc2 : c ^ 2 ≤ n * (L / 2)) (hb2 : n * b ^ 2 ≤ cc ^ 2 * d) (ha2 : a ^ 2 * L = clam ^ 2)
    (hL : 0 ≤ L) (hd : 1 ≤ d) (hcc : 0 ≤ cc) (hclam : 0 ≤ clam) : T ≤ 281 * cc * clam * d := by
  have hd0 : 0 ≤ d := by linarith
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hb0) hc0
  have h1 : b ^ 2 * c ^ 2 ≤ cc ^ 2 * d * L / 2 := by
    have e1 : b ^ 2 * c ^ 2 ≤ b ^ 2 * (n * (L / 2)) := mul_le_mul_of_nonneg_left hc2 (sq_nonneg b)
    have e2 : b ^ 2 * (n * (L / 2)) = (n * b ^ 2) * (L / 2) := by ring
    have e3 : (n * b ^ 2) * (L / 2) ≤ (cc ^ 2 * d) * (L / 2) :=
      mul_le_mul_of_nonneg_right hb2 (by linarith)
    have e4 : (cc ^ 2 * d) * (L / 2) = cc ^ 2 * d * L / 2 := by ring
    linarith
  have h2 : a ^ 2 * (b ^ 2 * c ^ 2) ≤ a ^ 2 * (cc ^ 2 * d * L / 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
  have h3 : a ^ 2 * (cc ^ 2 * d * L / 2) = cc ^ 2 * d * clam ^ 2 / 2 := by
    rw [← ha2]
    ring
  have hT2 : T ^ 2 = 396 ^ 2 * (a ^ 2 * (b ^ 2 * c ^ 2)) := by
    rw [hT]
    ring
  have hQ : (281 * cc * clam * d) ^ 2 = 281 ^ 2 * (cc ^ 2 * clam ^ 2 * d ^ 2) := by ring
  have hd2 : d ≤ d ^ 2 := by nlinarith
  have hw : 0 ≤ cc ^ 2 * clam ^ 2 := by positivity
  have hfin : T ^ 2 ≤ (281 * cc * clam * d) ^ 2 := by
    rw [hT2, hQ]
    have hw2 : cc ^ 2 * clam ^ 2 * d ≤ cc ^ 2 * clam ^ 2 * d ^ 2 := mul_le_mul_of_nonneg_left hd2 hw
    have h4 : 396 ^ 2 * (a ^ 2 * (b ^ 2 * c ^ 2)) ≤ 396 ^ 2 * (cc ^ 2 * d * clam ^ 2 / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith
    nlinarith
  have hQ0 : 0 ≤ 281 * cc * clam * d := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcc) hclam) hd0
  nlinarith [hfin, hT0, hQ0]

/-- `(√2 √d √L)² = 2 d L`. -/
theorem axi_sq3 (d L : ℝ) (hd : 0 ≤ d) (hL : 0 ≤ L) : (√2 * √d * √L) ^ 2 = 2 * d * L := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sq_sqrt hd, Real.sq_sqrt hL]

/-- `(13 c √d)² = 169 c² d`. -/
theorem axi_sq13 (c d : ℝ) (hd : 0 ≤ d) : (13 * c * √d) ^ 2 = 169 * (c ^ 2 * d) := by
  rw [mul_pow, mul_pow, Real.sq_sqrt hd]
  ring

/-- The first factor of `U_mart`: `2 log n + d log(1 + S/d²) ≤ 2 d L` for `S ≤ (n d + d n²/4 + n)²`. -/
theorem axi_A1 (n d L S : ℝ) (hn : 2 ≤ n) (hd : 1 ≤ d) (hL : 0 ≤ L) (hlogn : log n ≤ L / 6)
    (hS0 : 0 ≤ S) (hS : S ≤ (n * d + d * n ^ 2 / 4 + n) ^ 2) :
    2 * log n + d * log (1 + S / d ^ 2) ≤ 2 * d * L := by
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hdpos : (0 : ℝ) < d ^ 2 := by positivity
  have hdn1 : (0 : ℝ) ≤ d * n - d - 1 := by nlinarith
  have hX : n * d + d * n ^ 2 / 4 + n ≤ 5 / 4 * d * n ^ 2 := by nlinarith [mul_nonneg hn0.le hdn1]
  have hX0 : (0 : ℝ) ≤ n * d + d * n ^ 2 / 4 + n := by positivity
  have hS2 : S ≤ 25 / 16 * d ^ 2 * n ^ 4 := by
    have h := mul_le_mul hX hX hX0 (by positivity)
    calc S ≤ (n * d + d * n ^ 2 / 4 + n) ^ 2 := hS
      _ = (n * d + d * n ^ 2 / 4 + n) * (n * d + d * n ^ 2 / 4 + n) := sq _
      _ ≤ 5 / 4 * d * n ^ 2 * (5 / 4 * d * n ^ 2) := h
      _ = 25 / 16 * d ^ 2 * n ^ 4 := by ring
  have h4 : (4 : ℝ) ≤ n ^ 2 := by nlinarith
  have h16 : (16 : ℝ) ≤ n ^ 4 := by nlinarith [mul_le_mul h4 h4 (by norm_num) (by positivity)]
  have h5 : 2 * n ^ 4 ≤ n ^ 5 := by
    have e : n ^ 5 = n * n ^ 4 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  have hratio : 1 + S / d ^ 2 ≤ n ^ 5 := by
    have h6 : S / d ^ 2 ≤ 25 / 16 * n ^ 4 := by
      rw [div_le_iff₀ hdpos]
      linarith
    linarith
  have hlogB : log (1 + S / d ^ 2) ≤ 5 * log n := by
    have hpos : 0 < 1 + S / d ^ 2 := by
      have := div_nonneg hS0 hdpos.le
      linarith
    calc log (1 + S / d ^ 2) ≤ log (n ^ 5) := Real.log_le_log hpos hratio
      _ = 5 * log n := by rw [Real.log_pow]; norm_num
  have h1 : d * log (1 + S / d ^ 2) ≤ d * (5 * log n) := mul_le_mul_of_nonneg_left hlogB hd0
  have h2 : (2 + 5 * d) * log n ≤ (2 + 5 * d) * (L / 6) := mul_le_mul_of_nonneg_left hlogn (by linarith)
  have h3 : 0 ≤ L * (7 * d - 2) := mul_nonneg hL (by linarith)
  linarith

/-- `√(2 log(2 n³)) ≤ √2 √L` from `log n ≤ L/6` and `2 ≤ n`. -/
theorem axi_sJ (n L : ℝ) (hn : 2 ≤ n) (hL : 0 ≤ L) (hlogn : log n ≤ L / 6) :
    √(2 * log (2 * n ^ 3)) ≤ √2 * √L := by
  refine axi_sqrt_le _ _ (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sq_sqrt hL]
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : 2 * n ^ 3 ≤ n ^ 4 := by
    have e : n ^ 4 = n * n ^ 3 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  have h2 : log (2 * n ^ 3) ≤ log (n ^ 4) := Real.log_le_log (by positivity) h1
  have h3 : log (n ^ 4) = 4 * log n := by
    rw [Real.log_pow]
    norm_num
  linarith

/-- The bounds on `a₁ + b₁` (the sum of `aOne` and `bOne` in the form of `hSeq`). -/
theorem axi_S_le (η D l D1 s W clam : ℝ) (hη : 0 ≤ η) (hD : 0 ≤ D) (hl : 0 ≤ l) (hD1 : 0 ≤ D1) (hs : 0 ≤ s)
    (hls : l * D1 * s ≤ 2 * clam) (hclam : clam ≤ 1 / 10) (hy0 : 0 ≤ η / 8 * l * D * (W ^ 2 + 1))
    (hy : η / 8 * l * D * (W ^ 2 + 1) ≤ 1 / 4) :
    0 ≤ D * η + D * η / 4 * (l * D1 * s) + η * D * (η / 8 * l * D * (W ^ 2 + 1)) ∧
      D * η + D * η / 4 * (l * D1 * s) + η * D * (η / 8 * l * D * (W ^ 2 + 1)) ≤ 13 / 10 * (η * D) := by
  have hDη : 0 ≤ D * η := mul_nonneg hD hη
  have hq : 0 ≤ D * η / 4 := div_nonneg hDη (by norm_num)
  have hX : 0 ≤ l * D1 * s := mul_nonneg (mul_nonneg hl hD1) hs
  have hηD : 0 ≤ η * D := mul_nonneg hη hD
  have h1 : D * η / 4 * (l * D1 * s) ≤ D * η / 4 * (2 * clam) := mul_le_mul_of_nonneg_left hls hq
  have h2 : D * η / 4 * (2 * clam) ≤ D * η / 4 * (1 / 5) := mul_le_mul_of_nonneg_left (by linarith) hq
  have h3 : η * D * (η / 8 * l * D * (W ^ 2 + 1)) ≤ η * D * (1 / 4) := mul_le_mul_of_nonneg_left hy hηD
  have h4 : 0 ≤ D * η / 4 * (l * D1 * s) := mul_nonneg hq hX
  have h5 : 0 ≤ η * D * (η / 8 * l * D * (W ^ 2 + 1)) := mul_nonneg hηD hy0
  constructor
  · linarith
  · linarith

/-- The bound `2 ϱ γ_U n ≤ 169 Q` from `a₁ + b₁ ≤ 13/10 P`, `ϱ ≤ 5/4` and `n P² ≤ Q`. -/
theorem axi_A2_le (ϱ S P n Q : ℝ) (_hϱ0 : 0 ≤ ϱ) (hϱ : ϱ ≤ 5 / 4) (hS0 : 0 ≤ S) (hS : S ≤ 13 / 10 * P)
    (hn : 0 ≤ n) (hP : n * P ^ 2 ≤ Q) : 2 * ϱ * (40 * S ^ 2) * n ≤ 169 * Q := by
  have hS2 : S ^ 2 ≤ (13 / 10 * P) ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul hS hS hS0 (by linarith)
  have h1 : 2 * ϱ * (40 * S ^ 2) ≤ 2 * (5 / 4) * (40 * S ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : 2 * ϱ * (40 * S ^ 2) * n ≤ 2 * (5 / 4) * (40 * S ^ 2) * n := mul_le_mul_of_nonneg_right h1 hn
  have h3 : 2 * (5 / 4) * (40 * S ^ 2) * n ≤ 2 * (5 / 4) * (40 * (13 / 10 * P) ^ 2) * n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS2 (by norm_num))
      (by norm_num)) hn
  have h4 : 2 * (5 / 4) * (40 * (13 / 10 * P) ^ 2) * n = 169 * (n * P ^ 2) := by ring
  linarith

/-- `√ϱ ≤ 1.12` from `ϱ ≤ 5/4`. -/
theorem axi_sqrt_rho (x : ℝ) (h : x ≤ 5 / 4) : √x ≤ 1.12 :=
  axi_sqrt_le _ _ (by norm_num) (by norm_num; linarith)

/-- The bound `X̄ ≤ c_η (5/4 W + (W² + 1)/80)` in the form `P (W(1 + y) + (λD₁/8)(W² + 1))`. -/
theorem axi_xbar (P W y l D1 clam cc : ℝ) (hP : P ≤ cc) (hP0 : 0 ≤ P) (hW0 : 0 ≤ W) (hy0 : 0 ≤ y)
    (hy : y ≤ 1 / 4) (hl : 0 ≤ l) (hD1 : 0 ≤ D1) (hlD1 : l * D1 ≤ clam) (hclam : clam ≤ 1 / 10) (hcc : 0 ≤ cc) :
    0 ≤ P * (W * (1 + y) + (l * D1 / 8) * (W ^ 2 + 1)) ∧
      P * (W * (1 + y) + (l * D1 / 8) * (W ^ 2 + 1)) ≤ cc * (5 / 4 * W + 1 / 80 * (W ^ 2 + 1)) := by
  have hlD0 : 0 ≤ l * D1 := mul_nonneg hl hD1
  have hB0 : 0 ≤ W * (1 + y) + (l * D1 / 8) * (W ^ 2 + 1) := by
    have e1 : 0 ≤ W ^ 2 + 1 := by positivity
    have e2 : 0 ≤ (l * D1 / 8) * (W ^ 2 + 1) := mul_nonneg (div_nonneg hlD0 (by norm_num)) e1
    have e3 : 0 ≤ W * (1 + y) := mul_nonneg hW0 (by linarith)
    linarith
  have hB : W * (1 + y) + (l * D1 / 8) * (W ^ 2 + 1) ≤ 5 / 4 * W + 1 / 80 * (W ^ 2 + 1) := by
    have h1 : W * (1 + y) ≤ W * (5 / 4) := mul_le_mul_of_nonneg_left (by linarith) hW0
    have h2 : (l * D1 / 8) * (W ^ 2 + 1) ≤ (1 / 80) * (W ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  constructor
  · exact mul_nonneg hP0 hB0
  · calc P * (W * (1 + y) + (l * D1 / 8) * (W ^ 2 + 1))
        ≤ cc * (W * (1 + y) + (l * D1 / 8) * (W ^ 2 + 1)) := mul_le_mul_of_nonneg_right hP hB0
      _ ≤ cc * (5 / 4 * W + 1 / 80 * (W ^ 2 + 1)) := mul_le_mul_of_nonneg_left hB hcc

/-- The cubic-free part of the `U_J` bound: `0.7 W + 0.007 (W² + 1) ≤ (C_W + C_W² + 1) d L`. -/
theorem axi_hin (W CW dL : ℝ) (hCW : 3 ≤ CW) (hdL : 1 ≤ dL) (hW : W ≤ CW * dL) (hW2 : W ^ 2 = CW ^ 2 * dL) :
    0.7 * W + 0.007 * (W ^ 2 + 1) ≤ (CW + CW ^ 2 + 1) * dL := by
  have h0 : 0 ≤ dL := by linarith
  rw [hW2]
  linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ CW) h0, mul_nonneg (sq_nonneg CW) h0]

/-- A term of `Ξ` times `λ`: if `c ≤ K l/n` and `l f ≤ c_λ c_η`, then `λ n f c ≤ K c_λ² c_η` (with `l ≤ c_λ`). -/
theorem axi_cterm (l n f c clam cc K : ℝ) (hn : 0 < n) (hl : 0 ≤ l) (hf : 0 ≤ f) (hK : 0 ≤ K)
    (hc : c ≤ K * l / n) (hlclam : l ≤ clam) (hlf : l * f ≤ clam * cc) (hclam : 0 ≤ clam) (_hcc : 0 ≤ cc) :
    l * (n * (f * c)) ≤ K * clam * (clam * cc) := by
  have hnf : n * (f * (K * l / n)) = K * (l * f) * (n / n) := by ring
  have h1 : n * (f * c) ≤ K * (l * f) := by
    calc n * (f * c) ≤ n * (f * (K * l / n)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hf) hn.le
      _ = K * (l * f) := by rw [hnf, div_self hn.ne', mul_one]
  have h2 : l * (n * (f * c)) ≤ l * (K * (l * f)) := mul_le_mul_of_nonneg_left h1 hl
  have h4 : l * (l * f) ≤ clam * (clam * cc) := mul_le_mul hlclam hlf (mul_nonneg hl hf) hclam
  have h5 : K * (l * (l * f)) ≤ K * (clam * (clam * cc)) := mul_le_mul_of_nonneg_left h4 hK
  calc l * (n * (f * c)) ≤ l * (K * (l * f)) := h2
    _ = K * (l * (l * f)) := by ring
    _ ≤ K * (clam * (clam * cc)) := h5
    _ = K * clam * (clam * cc) := by ring

/-- The assembly of `λ (d + 16 F_max + Ξ)/4 ≤ K_X d L_P` from the bounds of its terms, over real variables. -/
theorem axi_xi_final (l F e n d L s cc clam CW D1 ε ϱ b c1 c2 nA' thrB' uM uJ uN : ℝ)
    (hd1 : 1 ≤ d) (hL4 : 4 ≤ L) (hl : 0 ≤ l) (hcc : 0 ≤ cc) (hclam : 0 ≤ clam) (hclam1 : clam ≤ 1 / 10)
    (hs1 : 1 ≤ s) (hCW : 3 ≤ CW) (he0 : 0 ≤ e) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 10)
    (hϱ0 : 0 ≤ ϱ) (hϱ : ϱ ≤ 5 / 4) (hD1sq : D1 ^ 2 = 2 * F) (hB : n * F * b ≤ l / 2) (hlclam : l ≤ clam)
    (A0 : l * d ≤ clam) (A1 : l * F = clam * s * d * L) (A2 : l * (n * (e / n)) = l * e)
    (A3 : l * e ≤ clam * cc) (A4 : l * (n * (e * c1)) ≤ 3.31 * clam * (clam * cc))
    (A5 : l * (n * (e / 8 / 2 * c2)) ≤ 10.9561 * clam * (clam * cc))
    (A6 : l * nA' ≤ 281 * cc * clam * d) (A7 : l * (n * thrB') ≤ 31 * cc ^ 2 * clam * d)
    (A8 : l * (2 * D1 * uM) ≤ 52 * clam * cc * d)
    (A9 : l * (2 * D1 * uJ) ≤ clam * cc * (CW + CW ^ 2 + 1) * (d * L))
    (A10 : l * (2 * D1 * uN) ≤ clam ^ 2 * cc ^ 2 * d) :
    l / 4 * (d + 16 * F + (n * (e / n + e * c1 + e / 8 / 2 * c2) + nA' + n * thrB' +
      2 * D1 * (uM + uJ + uN) + 2 * ε * D1 ^ 2 + 2 * (e / 8) * n * ϱ * D1 ^ 2 * b)) ≤
      clam * (1 + 5 * s + 100 * cc * (1 + cc + CW ^ 2)) * (d * L) := by
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hdL1 : 1 ≤ d * L := by nlinarith
  have hdle : d ≤ d * L := by nlinarith
  have hdL0 : 0 ≤ d * L := by linarith
  have hcc' : 0 ≤ clam * cc := mul_nonneg hclam hcc
  have hclam1' : clam ≤ 1 := by linarith
  have hX : 0 ≤ clam * s * d * L := mul_nonneg (mul_nonneg (mul_nonneg hclam (by linarith)) hd0) (by linarith)
  have A11 : l * (2 * ε * D1 ^ 2) ≤ 0.4 * clam * s * d * L := by
    have e11 : l * (2 * ε * D1 ^ 2) = 4 * ε * (l * F) := by
      rw [hD1sq]
      ring
    rw [e11, A1]
    linarith [mul_nonneg (sub_nonneg.2 hε1) hX]
  have ϱe : 0 ≤ ϱ * e * l / 2 := div_nonneg (mul_nonneg (mul_nonneg hϱ0 he0) hl) (by norm_num)
  have A12 : l * (2 * (e / 8) * n * ϱ * D1 ^ 2 * b) ≤ clam * cc := by
    have e12 : l * (2 * (e / 8) * n * ϱ * D1 ^ 2 * b) = (ϱ * e * l / 2) * (n * F * b) := by
      rw [hD1sq]
      ring
    have f1 : (ϱ * e * l / 2) * (n * F * b) ≤ (ϱ * e * l / 2) * (l / 2) := mul_le_mul_of_nonneg_left hB ϱe
    have f2 : ϱ * e * (l * l) ≤ 5 / 4 * e * (l * l) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hϱ he0) (mul_nonneg hl hl)
    have f3 : l * (l * e) ≤ clam * (clam * cc) := mul_le_mul hlclam A3 (mul_nonneg hl he0) hclam
    have f4 : clam * (clam * cc) ≤ clam * cc := by
      have := mul_le_mul_of_nonneg_left hclam1' hcc'
      linarith
    rw [e12]
    linarith
  have F0 : clam ≤ clam * (d * L) := le_mul_of_one_le_right hclam hdL1
  have F2 : clam * cc ≤ clam * cc * (d * L) := le_mul_of_one_le_right hcc' hdL1
  have F1 : clam * cc * d ≤ clam * cc * (d * L) := mul_le_mul_of_nonneg_left hdle hcc'
  have F3 : clam * (clam * cc) ≤ clam * cc * (d * L) := by
    have f4 : clam * (clam * cc) ≤ clam * cc := by
      have := mul_le_mul_of_nonneg_left hclam1' hcc'
      linarith
    linarith
  have F4 : cc ^ 2 * clam * d ≤ cc ^ 2 * clam * (d * L) :=
    mul_le_mul_of_nonneg_left hdle (mul_nonneg (sq_nonneg cc) hclam)
  have F5 : clam ^ 2 * cc ^ 2 * d ≤ clam * cc ^ 2 * (d * L) := by
    have g1 : clam ^ 2 * cc ^ 2 * d ≤ clam * cc ^ 2 * d := by
      have := mul_le_mul_of_nonneg_left hclam1' (mul_nonneg (mul_nonneg hclam (sq_nonneg cc)) hd0)
      linarith
    have g2 : clam * cc ^ 2 * d ≤ clam * cc ^ 2 * (d * L) :=
      mul_le_mul_of_nonneg_left hdle (mul_nonneg hclam (sq_nonneg cc))
    linarith
  have F8 : clam * cc * CW * (d * L) ≤ clam * cc * CW ^ 2 * (d * L) := by
    have hc2 : CW ≤ CW ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 hcc') hdL0
  have N1 : 0 ≤ clam * (d * L) := mul_nonneg hclam hdL0
  have N3 : 0 ≤ clam * cc * (d * L) := mul_nonneg hcc' hdL0
  have N4 : 0 ≤ clam * cc ^ 2 * (d * L) := mul_nonneg (mul_nonneg hclam (sq_nonneg cc)) hdL0
  have N5 : 0 ≤ clam * cc * CW ^ 2 * (d * L) := mul_nonneg (mul_nonneg hcc' (sq_nonneg CW)) hdL0
  linarith

namespace Blk

variable {k : LGConst} {d n : ℕ} (hb : Blk k d n)
include hb

/-! ## The block -/


/-- `λ = c_λ / (√C_F d L_P²)`. -/
theorem axi_lam_eq : (anchorPar k d n).lam = k.clam / (√k.CF * d * (anchorPar k d n).LP ^ 2) := by
  have hCF := hb.valid.pos.2.2
  have hd := hb.d_pos
  have hL := hb.LP_pos
  unfold LGPar.lam LGPar.Fmax
  simp only [anchorPar_k]
  rw [axi_sqrt_FL k.CF (d : ℝ) _ hCF hd.le]

/-- `λ d ≤ c_λ`: `λ = c_λ/(F_max L_P)^{1/2}` and `F_max L_P = C_F d² L_P⁴ ≥ d²`. -/
theorem lam_mul_d_le : (anchorPar k d n).lam * d ≤ k.clam := by
  have hCF := hb.valid.pos.2.2
  have hd := hb.one_le_d_real
  have hL := hb.four_le_LP
  have hclam := hb.clam_pos
  have hs1 : 1 ≤ √k.CF := Real.one_le_sqrt.2 hCF
  have hx : 1 ≤ √k.CF * (anchorPar k d n).LP ^ 2 := by nlinarith
  have hy : (d : ℝ) ≤ √k.CF * d * (anchorPar k d n).LP ^ 2 := by
    calc (d : ℝ) = 1 * d := by ring
      _ ≤ (√k.CF * (anchorPar k d n).LP ^ 2) * d := mul_le_mul_of_nonneg_right hx (by linarith)
      _ = √k.CF * d * (anchorPar k d n).LP ^ 2 := by ring
  have hpos : 0 < √k.CF * d * (anchorPar k d n).LP ^ 2 := by linarith
  rw [axi_lam_eq hb, div_mul_eq_mul_div, div_le_iff₀ hpos]
  exact mul_le_mul_of_nonneg_left hy hclam.le

/-- `λ d L_P² ≤ c_λ` (`λ d L_P² C_F^{1/2} = c_λ`, `C_F ≥ 1`). -/
theorem lam_mul_d_mul_LP_sq_le : (anchorPar k d n).lam * (d * (anchorPar k d n).LP ^ 2) ≤ k.clam := by
  have hCF := hb.valid.pos.2.2
  have hd := hb.one_le_d_real
  have hL := hb.four_le_LP
  have hclam := hb.clam_pos
  have hs1 : 1 ≤ √k.CF := Real.one_le_sqrt.2 hCF
  have hL2 : 0 < (anchorPar k d n).LP ^ 2 := by nlinarith
  have hpos : 0 < √k.CF * d * (anchorPar k d n).LP ^ 2 := by
    have : 0 < √k.CF := by linarith
    positivity
  rw [axi_lam_eq hb, div_mul_eq_mul_div, div_le_iff₀ hpos]
  have hy : (d : ℝ) * (anchorPar k d n).LP ^ 2 ≤ √k.CF * d * (anchorPar k d n).LP ^ 2 := by
    have h0 : 0 ≤ (d : ℝ) * (anchorPar k d n).LP ^ 2 := by positivity
    nlinarith
  exact mul_le_mul_of_nonneg_left hy hclam.le

/-- `λ D₁ L_P^{1/2} = 2^{1/2} c_λ`. -/
theorem lam_mul_D1_mul_sqrt_LP :
    (anchorPar k d n).lam * (anchorPar k d n).D1 * √(anchorPar k d n).LP = √2 * k.clam := by
  have := axi_key3 k.clam (anchorPar k d n).Fmax (anchorPar k d n).LP hb.Fmax_pos hb.LP_pos
  unfold LGPar.lam LGPar.D1
  simp only [anchorPar_k]
  exact this

/-- `λ F_max = c_λ C_F^{1/2} d L_P`. -/
theorem lam_mul_Fmax :
    (anchorPar k d n).lam * (anchorPar k d n).Fmax = k.clam * √k.CF * d * (anchorPar k d n).LP := by
  have hCF := hb.valid.pos.2.2
  have hsq : √k.CF * √k.CF = k.CF := Real.mul_self_sqrt (by linarith)
  rw [axi_lam_eq hb]
  unfold LGPar.Fmax
  simp only [anchorPar_k]
  have hne : √k.CF * d * (anchorPar k d n).LP ^ 2 ≠ 0 := by
    have hd := hb.d_pos
    have hL := hb.LP_pos
    have : 0 < √k.CF := Real.sqrt_pos.2 (by linarith)
    positivity
  rw [div_mul_eq_mul_div, div_eq_iff hne]
  linear_combination (-(k.clam * (d : ℝ) ^ 2 * (anchorPar k d n).LP ^ 3)) * hsq

/-- `λ D₁ ≤ c_λ`, from `√L_P ≥ 2` and `√2 ≤ 2`. -/
theorem axi_lam_D1_le : (anchorPar k d n).lam * (anchorPar k d n).D1 ≤ k.clam := by
  have hL := hb.four_le_LP
  have hlam := hb.lam_pos
  have hD1 := hb.D1_pos
  have hclam := hb.clam_pos
  have h := hb.lam_mul_D1_mul_sqrt_LP
  have h2L : (2 : ℝ) ≤ √(anchorPar k d n).LP := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h4]
    exact Real.sqrt_le_sqrt hL
  have h22 : √2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hp : 0 ≤ (anchorPar k d n).lam * (anchorPar k d n).D1 := mul_nonneg hlam.le hD1.le
  have h3 : (anchorPar k d n).lam * (anchorPar k d n).D1 * 2 ≤
      (anchorPar k d n).lam * (anchorPar k d n).D1 * √(anchorPar k d n).LP :=
    mul_le_mul_of_nonneg_left h2L hp
  have h4 : √2 * k.clam ≤ 2 * k.clam := mul_le_mul_of_nonneg_right h22 hclam.le
  linarith

/-- `η ≤ c_η`: the second branch of the minimum in `η`, with `D_max ≥ 1`. -/
theorem eta_le_ceta : (anchorPar k d n).eta ≤ k.ceta := by
  have hD := hb.one_le_Dmax
  have hd := hb.one_le_d_real
  have hL := hb.four_le_LP
  have h2 : (2 : ℝ) ≤ √(anchorPar k d n).LP := by
    have : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt hL
  have hm1 : min (√((d : ℝ) / n)) (1 / (d * √(anchorPar k d n).LP)) ≤ 1 := by
    refine (min_le_right _ _).trans ?_
    rw [div_le_one (by nlinarith)]
    nlinarith
  have hm0 : 0 ≤ min (√((d : ℝ) / n)) (1 / (d * √(anchorPar k d n).LP)) := by
    refine le_min (Real.sqrt_nonneg _) ?_
    have := hb.d_pos
    positivity
  have hc := hb.ceta_pos.le
  have hD0 : 0 ≤ k.ceta / (anchorPar k d n).Dmax := div_nonneg hc (by linarith)
  have hcD : k.ceta / (anchorPar k d n).Dmax ≤ k.ceta := div_le_self hc hD
  show k.ceta / (anchorPar k d n).Dmax * min (√((d : ℝ) / n)) (1 / (d * √(anchorPar k d n).LP)) ≤ k.ceta
  calc k.ceta / (anchorPar k d n).Dmax * min (√((d : ℝ) / n)) (1 / (d * √(anchorPar k d n).LP))
      ≤ k.ceta / (anchorPar k d n).Dmax * 1 := mul_le_mul_of_nonneg_left hm1 hD0
    _ ≤ k.ceta := by linarith

/-- `n (η D_max)² ≤ c_η² d`. -/
theorem n_mul_eta_Dmax_sq_le :
    (n : ℝ) * ((anchorPar k d n).eta * (anchorPar k d n).Dmax) ^ 2 ≤ k.ceta ^ 2 * d := by
  have hx : 0 ≤ (anchorPar k d n).eta * (anchorPar k d n).Dmax :=
    mul_nonneg hb.eta_pos.le hb.Dmax_pos.le
  have h := hb.eta_mul_Dmax_le
  have hsq : ((anchorPar k d n).eta * (anchorPar k d n).Dmax) ^ 2 ≤ (k.ceta * √((d : ℝ) / n)) ^ 2 := by
    nlinarith
  have hs : (k.ceta * √((d : ℝ) / n)) ^ 2 = k.ceta ^ 2 * ((d : ℝ) / n) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hb.d_pos.le hb.n_pos.le)]
  have hn := hb.n_pos
  calc (n : ℝ) * ((anchorPar k d n).eta * (anchorPar k d n).Dmax) ^ 2
      ≤ n * (k.ceta ^ 2 * ((d : ℝ) / n)) := by
        rw [← hs]
        exact mul_le_mul_of_nonneg_left hsq hn.le
    _ = k.ceta ^ 2 * d := by field_simp

/-- `log M ≤ L_P/6` for the base `M = max(2, n, d, d^{1/2})` of `c_P`. -/
theorem log_base_le_LP :
    log (max (max 2 (n : ℝ)) (max (d : ℝ) √(d : ℝ))) ≤ (anchorPar k d n).LP / 6 := by
  have h1 : (anchorPar k d n).LP = k.m * log (max (max 2 (n : ℝ)) (max (d : ℝ) √(d : ℝ))) := by
    rw [LGPar.LP, cP_eq, log_pow]
  have hM := base_ge_two (d := d) (n := n)
  have hlog : 0 ≤ log (max (max 2 (n : ℝ)) (max (d : ℝ) √(d : ℝ))) := Real.log_nonneg (by linarith)
  have hm : (6 : ℝ) ≤ k.m := by exact_mod_cast hb.m_ge
  rw [h1]
  nlinarith

/-- `log n ≤ L_P/6`: `L_P = m log max(2, n, d, d^{1/2})` and `m ≥ 6`. -/
theorem log_n_le_LP : log n ≤ (anchorPar k d n).LP / 6 := by
  refine le_trans ?_ hb.log_base_le_LP
  apply Real.log_le_log hb.n_pos
  exact le_trans (le_max_right _ _) (le_max_left _ _)

/-! ## The terms of `Ξ` -/

/-- `c₁ ≤ 3.31 λ/n`, from (P-a) and `D₁ = (2 F_max)^{1/2} ≤ (2 (1 + 9.9) F_max)^{1/2}`. -/
theorem cOne_le : cOne (anchorPar k d n) ≤ 3.31 * (anchorPar k d n).lam / n := by
  have hs := hb.size.Pa
  have hF := hb.Fmax_pos
  have hD1 : (anchorPar k d n).D1 ≤ √(2 * (1 + 9.9) * (anchorPar k d n).Fmax) := by
    unfold LGPar.D1
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hc : 0 ≤ (anchorPar k d n).cP ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hb.cP_pos.le _
  have hDm := hb.Dmax_pos.le
  unfold cOne
  calc 6 * (anchorPar k d n).Dmax * (anchorPar k d n).cP ^ (-(1 / 4 : ℝ)) * (3.31 * (anchorPar k d n).D1)
      = 3.31 * (6 * (anchorPar k d n).Dmax * (anchorPar k d n).D1 * (anchorPar k d n).cP ^ (-(1 / 4 : ℝ))) := by
        ring
    _ ≤ 3.31 * (6 * (anchorPar k d n).Dmax * √(2 * (1 + 9.9) * (anchorPar k d n).Fmax) *
          (anchorPar k d n).cP ^ (-(1 / 4 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_right _ hc
        exact mul_le_mul_of_nonneg_left hD1 (by linarith)
    _ ≤ 3.31 * ((anchorPar k d n).lam / n) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = 3.31 * (anchorPar k d n).lam / n := by ring

/-- `c₂ ≤ 10.9561 λ/n`, from `rate ≤ λ/(2 n F_max)` and `D₁² = 2 F_max`. -/
theorem cTwo_le : cTwo (anchorPar k d n) ≤ 10.9561 * (anchorPar k d n).lam / n := by
  have hF := hb.Fmax_pos
  have hn := hb.n_pos
  have hbias : biasHRate (anchorPar k d n) ≤ (anchorPar k d n).lam / (2 * n * (anchorPar k d n).Fmax) :=
    min_le_left _ _
  have hD2 : (anchorPar k d n).D1 ^ 2 = 2 * (anchorPar k d n).Fmax := by
    unfold LGPar.D1
    rw [Real.sq_sqrt (by linarith)]
  unfold cTwo
  calc (3.31 * (anchorPar k d n).D1) ^ 2 * biasHRate (anchorPar k d n)
      ≤ (3.31 * (anchorPar k d n).D1) ^ 2 * ((anchorPar k d n).lam / (2 * n * (anchorPar k d n).Fmax)) :=
        mul_le_mul_of_nonneg_left hbias (sq_nonneg _)
    _ = 10.9561 * (anchorPar k d n).lam / n := by
        rw [mul_pow, hD2]
        field_simp
        ring

/-- `λ N̄_A ≤ 281 c_η c_λ d`: `log(n(n + 1)) ≤ 3 log n ≤ L_P/2`. -/
theorem lam_nA_le : (anchorPar k d n).lam * nA (anchorPar k d n) ≤ 281 * k.ceta * k.clam * d := by
  have hn := hb.two_le_n_real
  have hnpos := hb.n_pos
  have hd := hb.one_le_d_real
  have hL := hb.four_le_LP
  have hF := hb.Fmax_pos
  have hLpos := hb.LP_pos
  have hlam := hb.lam_pos
  have hclam := hb.clam_pos
  have hceta := hb.ceta_pos
  have hF1 : (anchorPar k d n).lam * √(anchorPar k d n).Fmax * √(anchorPar k d n).LP = k.clam := by
    rw [mul_assoc, ← Real.sqrt_mul hF.le]
    have hne : √((anchorPar k d n).Fmax * (anchorPar k d n).LP) ≠ 0 :=
      (Real.sqrt_pos.2 (mul_pos hF hLpos)).ne'
    show k.clam / √((anchorPar k d n).Fmax * (anchorPar k d n).LP) *
      √((anchorPar k d n).Fmax * (anchorPar k d n).LP) = k.clam
    exact div_mul_cancel₀ _ hne
  have hlog : log ((n : ℝ) * ((n : ℝ) + 1)) ≤ (anchorPar k d n).LP / 2 := by
    have h5 : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    have h3 : (n : ℝ) * ((n : ℝ) + 1) ≤ (n : ℝ) ^ 3 := by
      calc (n : ℝ) * ((n : ℝ) + 1) ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h5 hnpos.le
        _ = (n : ℝ) ^ 3 := by ring
    have hlog3 : log ((n : ℝ) * ((n : ℝ) + 1)) ≤ 3 * log n := by
      rw [show 3 * log (n : ℝ) = log ((n : ℝ) ^ 3) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by positivity) h3
    have := hb.log_n_le_LP
    linarith
  have hlogpos : 0 ≤ log ((n : ℝ) * ((n : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
  have hc2 : (√((n : ℝ) * log ((n : ℝ) * ((n : ℝ) + 1)))) ^ 2 ≤ (n : ℝ) * ((anchorPar k d n).LP / 2) := by
    rw [Real.sq_sqrt (mul_nonneg hnpos.le hlogpos)]
    exact mul_le_mul_of_nonneg_left hlog hnpos.le
  have hT : (anchorPar k d n).lam * nA (anchorPar k d n) = 396 * ((anchorPar k d n).lam * √(anchorPar k d n).Fmax) *
      ((anchorPar k d n).eta * (anchorPar k d n).Dmax) * √((n : ℝ) * log ((n : ℝ) * ((n : ℝ) + 1))) := by
    unfold nA alA
    simp only [anchorPar_n]
    ring
  have ha2 : ((anchorPar k d n).lam * √(anchorPar k d n).Fmax) ^ 2 * (anchorPar k d n).LP = k.clam ^ 2 := by
    have hsq : ((anchorPar k d n).lam * √(anchorPar k d n).Fmax * √(anchorPar k d n).LP) ^ 2 =
        ((anchorPar k d n).lam * √(anchorPar k d n).Fmax) ^ 2 * (anchorPar k d n).LP := by
      rw [mul_pow (((anchorPar k d n).lam * √(anchorPar k d n).Fmax)) (√(anchorPar k d n).LP),
        Real.sq_sqrt hLpos.le]
    rw [← hsq, hF1]
  exact axi_nA_bound _ _ _ _ _ _ _ _ _ hT (mul_nonneg hlam.le (Real.sqrt_nonneg _))
    (mul_nonneg hb.eta_pos.le hb.Dmax_pos.le) (Real.sqrt_nonneg _) hc2 hb.n_mul_eta_Dmax_sq_le ha2
    hLpos.le hd hceta.le hclam.le

/-- `λ n B̄₁ ≤ 31 c_η² c_λ d`. -/
theorem lam_n_thrB_le : (anchorPar k d n).lam * (n * thrB (anchorPar k d n)) ≤ 31 * k.ceta ^ 2 * k.clam * d := by
  have hb2 := hb.n_mul_eta_Dmax_sq_le
  have hL := hb.four_le_LP
  have hd := hb.one_le_d_real
  have hlam := hb.lam_mul_d_mul_LP_sq_le
  have hlamp := hb.lam_pos
  have hLpos := hb.LP_pos
  have hdL : (anchorPar k d n).lam * (d * (anchorPar k d n).LP) ≤ k.clam := by
    have hL1 : (d : ℝ) * (anchorPar k d n).LP ≤ d * (anchorPar k d n).LP ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    calc (anchorPar k d n).lam * (d * (anchorPar k d n).LP)
        ≤ (anchorPar k d n).lam * (d * (anchorPar k d n).LP ^ 2) := mul_le_mul_of_nonneg_left hL1 hlamp.le
      _ ≤ k.clam := hlam
  have h1 : (n : ℝ) * thrB (anchorPar k d n) ≤ 31 * d * (anchorPar k d n).LP * (k.ceta ^ 2 * d) := by
    unfold thrB
    calc (n : ℝ) * (31 * d * (anchorPar k d n).eta ^ 2 * (anchorPar k d n).Dmax ^ 2 * (anchorPar k d n).LP)
        = 31 * d * (anchorPar k d n).LP * ((n : ℝ) * ((anchorPar k d n).eta * (anchorPar k d n).Dmax) ^ 2) := by
          ring
      _ ≤ 31 * d * (anchorPar k d n).LP * (k.ceta ^ 2 * d) := by
          apply mul_le_mul_of_nonneg_left hb2
          have h0 : (0 : ℝ) ≤ 31 * d := by linarith
          exact mul_nonneg h0 hLpos.le
  calc (anchorPar k d n).lam * (n * thrB (anchorPar k d n))
      ≤ (anchorPar k d n).lam * (31 * d * (anchorPar k d n).LP * (k.ceta ^ 2 * d)) :=
        mul_le_mul_of_nonneg_left h1 hlamp.le
    _ = 31 * k.ceta ^ 2 * d * ((anchorPar k d n).lam * (d * (anchorPar k d n).LP)) := by ring
    _ ≤ 31 * k.ceta ^ 2 * d * k.clam := mul_le_mul_of_nonneg_left hdL (by
        have := hb.ceta_pos
        have : (0 : ℝ) ≤ d := by linarith
        positivity)
    _ = 31 * k.ceta ^ 2 * k.clam * d := by ring

/-- `ϱ ≤ 5/4` (the value `1.25` of `rhoS_le`). -/
theorem axi_rho : rhoS (anchorPar k d n) ≤ 5 / 4 := by
  have h := hb.rhoS_le
  linarith

/-- `ȳ' = (η/8) λ D (W² + 1) ≤ 1/4`. -/
theorem axi_y_le : (anchorPar k d n).eta / 8 * (anchorPar k d n).lam * (anchorPar k d n).Dmax *
    ((anchorPar k d n).Wmax ^ 2 + 1) ≤ 1 / 4 := by
  have h := hb.ybar_le_quarter
  unfold LGPar.ybar LGPar.kap at h
  simp only [anchorPar_theta0] at h
  linarith

theorem axi_y_nonneg : 0 ≤ (anchorPar k d n).eta / 8 * (anchorPar k d n).lam * (anchorPar k d n).Dmax *
    ((anchorPar k d n).Wmax ^ 2 + 1) := by
  have h1 := hb.eta_pos
  have h2 := hb.lam_pos
  have h3 := hb.Dmax_pos
  positivity

/-- `η D_max ≤ c_η` when `d ≤ n`. -/
theorem axi_P_le (hdn : (d : ℝ) ≤ n) : (anchorPar k d n).eta * (anchorPar k d n).Dmax ≤ k.ceta := by
  have hdn1 : (d : ℝ) / n ≤ 1 := (div_le_one hb.n_pos).2 hdn
  have hs : √((d : ℝ) / n) ≤ 1 := axi_sqrt_le _ _ zero_le_one (by rw [one_pow]; exact hdn1)
  exact le_trans hb.eta_mul_Dmax_le (mul_le_of_le_one_right hb.ceta_pos.le hs)

/-- `W_max ≤ C_W d L_P`. -/
theorem axi_W_le : (anchorPar k d n).Wmax ≤ k.CW * (d * (anchorPar k d n).LP) := by
  have hd1 := hb.one_le_d_real
  have hL4 := hb.four_le_LP
  have hdL1 : (1 : ℝ) ≤ d * (anchorPar k d n).LP := by nlinarith
  have hdL0 : (0 : ℝ) ≤ d * (anchorPar k d n).LP := by linarith
  have hsq : √((d : ℝ) * (anchorPar k d n).LP) ≤ (d : ℝ) * (anchorPar k d n).LP :=
    axi_sqrt_le _ _ hdL0 (by nlinarith)
  have hCW0 : (0 : ℝ) ≤ k.CW := by linarith [hb.valid.R1]
  show k.CW * √((d : ℝ) * (anchorPar k d n).LP) ≤ k.CW * (d * (anchorPar k d n).LP)
  exact mul_le_mul_of_nonneg_left hsq hCW0

/-- `W_max² = C_W² d L_P`. -/
theorem axi_W_sq : (anchorPar k d n).Wmax ^ 2 = k.CW ^ 2 * (d * (anchorPar k d n).LP) := by
  have hdL0 : (0 : ℝ) ≤ d * (anchorPar k d n).LP := mul_nonneg hb.d_pos.le hb.LP_pos.le
  show (k.CW * √((d : ℝ) * (anchorPar k d n).LP)) ^ 2 = k.CW ^ 2 * (d * (anchorPar k d n).LP)
  rw [mul_pow, Real.sq_sqrt hdL0]

/-- `1 ≤ d L_P`. -/
theorem axi_dL_one : (1 : ℝ) ≤ d * (anchorPar k d n).LP := by
  have hd1 := hb.one_le_d_real
  have hL4 := hb.four_le_LP
  nlinarith

/-- `λ D₁ sJ ≤ 2 c_λ`. -/
theorem axi_lam_sJ : (anchorPar k d n).lam * (anchorPar k d n).D1 * sJ (anchorPar k d n).n ≤ 2 * k.clam := by
  have hL := hb.four_le_LP
  have hLpos : (0 : ℝ) ≤ (anchorPar k d n).LP := by linarith
  have hn2 := hb.two_le_n_real
  have hlam := hb.lam_pos
  have hD1 := hb.D1_pos
  have hlogn := hb.log_n_le_LP
  have hsJ : sJ (anchorPar k d n).n ≤ √2 * √(anchorPar k d n).LP := by
    unfold sJ
    simp only [anchorPar_n]
    exact axi_sJ (n : ℝ) (anchorPar k d n).LP hn2 hLpos hlogn
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc (anchorPar k d n).lam * (anchorPar k d n).D1 * sJ (anchorPar k d n).n
      ≤ (anchorPar k d n).lam * (anchorPar k d n).D1 * (√2 * √(anchorPar k d n).LP) :=
        mul_le_mul_of_nonneg_left hsJ (mul_nonneg hlam.le hD1.le)
    _ = √2 * ((anchorPar k d n).lam * (anchorPar k d n).D1 * √(anchorPar k d n).LP) := by ring
    _ = √2 * (√2 * k.clam) := by rw [hb.lam_mul_D1_mul_sqrt_LP]
    _ = 2 * k.clam := by linear_combination k.clam * h22

omit hb in
/-- `a₁ + b₁` in closed form, with `κ = η/8`. -/
theorem axi_hSeq : aOne (anchorPar k d n) + bOne (anchorPar k d n) =
    (anchorPar k d n).Dmax * (anchorPar k d n).eta +
      (anchorPar k d n).Dmax * (anchorPar k d n).eta / 4 *
        ((anchorPar k d n).lam * (anchorPar k d n).D1 * sJ (anchorPar k d n).n) +
      (anchorPar k d n).eta * (anchorPar k d n).Dmax *
        ((anchorPar k d n).eta / 8 * (anchorPar k d n).lam * (anchorPar k d n).Dmax *
          ((anchorPar k d n).Wmax ^ 2 + 1)) := by
  unfold aOne bOne
  rw [kap_eq]
  ring

/-- The first factor `√(2 log n + d log(1 + Σ/d²)) ≤ √2 √d √L`. -/
theorem axi_uMart_A1 : √(2 * log (n : ℝ) + d * log (1 + (anchorPar k d n).SigInvMax / (d : ℝ) ^ 2)) ≤
    √2 * √(d : ℝ) * √(anchorPar k d n).LP := by
  have hd1 := hb.one_le_d_real
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hn2 := hb.two_le_n_real
  have hLpos : (0 : ℝ) ≤ (anchorPar k d n).LP := by linarith [hb.four_le_LP]
  refine axi_sqrt_le _ _ (by positivity) ?_
  rw [axi_sq3 _ _ hd0 hLpos]
  exact axi_A1 (n : ℝ) (d : ℝ) _ _ hn2 hd1 hLpos hb.log_n_le_LP hb.SigInvMax_pos.le
    (hb.SigInvMax_eq).le

/-- The second factor `√(2 ϱ γ_U n) ≤ 13 c_η √d`. -/
theorem axi_uMart_A2 : √(2 * rhoS (anchorPar k d n) * gamU (anchorPar k d n) * (n : ℝ)) ≤
    13 * k.ceta * √(d : ℝ) := by
  have hd0 : (0 : ℝ) ≤ d := by linarith [hb.one_le_d_real]
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hsJ0 : 0 ≤ (anchorPar k d n).eta * (anchorPar k d n).Dmax := mul_nonneg hb.eta_pos.le hb.Dmax_pos.le
  have hS := axi_S_le (anchorPar k d n).eta (anchorPar k d n).Dmax (anchorPar k d n).lam
    (anchorPar k d n).D1 (sJ (anchorPar k d n).n) (anchorPar k d n).Wmax k.clam hb.eta_pos.le
    hb.Dmax_pos.le hb.lam_pos.le hb.D1_pos.le (by unfold sJ; exact Real.sqrt_nonneg _) hb.axi_lam_sJ
    hb.valid.R5 hb.axi_y_nonneg hb.axi_y_le
  have hSb : 0 ≤ aOne (anchorPar k d n) + bOne (anchorPar k d n) ∧
      aOne (anchorPar k d n) + bOne (anchorPar k d n) ≤ 13 / 10 * ((anchorPar k d n).eta * (anchorPar k d n).Dmax) := by
    rw [axi_hSeq]
    exact ⟨hS.1, hS.2⟩
  have h := axi_A2_le (rhoS (anchorPar k d n)) (aOne (anchorPar k d n) + bOne (anchorPar k d n))
    ((anchorPar k d n).eta * (anchorPar k d n).Dmax) (n : ℝ) (k.ceta ^ 2 * d) (rhoS_nonneg _)
    hb.axi_rho hSb.1 hSb.2 hn0 hb.n_mul_eta_Dmax_sq_le
  have hA2 : 2 * rhoS (anchorPar k d n) * gamU (anchorPar k d n) * (n : ℝ) ≤ 169 * (k.ceta ^ 2 * d) := by
    unfold gamU
    exact h
  refine axi_sqrt_le _ _ (mul_nonneg (mul_nonneg (by norm_num) hb.ceta_pos.le) (Real.sqrt_nonneg _)) ?_
  rw [axi_sq13 k.ceta d hd0]
  exact hA2

/-- `λ 2 D₁ U_mart ≤ 52 c_λ c_η d`: `2 log n + d log(1 + Σ_max⁻¹/d²) ≤ 2 d L_P`, `a₁ + b₁ ≤ 1.3 η D_max`
(`s_J² ≤ 2 L_P`, `ȳ ≤ 1/4`), so `2 ϱ γ_U n ≤ 169 c_η² d`. -/
theorem lam_D1_uMart_le :
    (anchorPar k d n).lam * (2 * (anchorPar k d n).D1 * uMart (anchorPar k d n)) ≤ 52 * k.clam * k.ceta * d := by
  have hd0 : (0 : ℝ) ≤ d := by linarith [hb.one_le_d_real]
  have hLpos : (0 : ℝ) ≤ (anchorPar k d n).LP := by linarith [hb.four_le_LP]
  have hU : uMart (anchorPar k d n) ≤ √2 * √(d : ℝ) * √(anchorPar k d n).LP * (13 * k.ceta * √(d : ℝ)) := by
    unfold uMart
    simp only [anchorPar_n]
    exact mul_le_mul hb.axi_uMart_A1 hb.axi_uMart_A2 (Real.sqrt_nonneg _) (by positivity)
  have h2D1 : 0 ≤ 2 * (anchorPar k d n).D1 := by linarith [hb.D1_pos]
  have hdd : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt hd0
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc (anchorPar k d n).lam * (2 * (anchorPar k d n).D1 * uMart (anchorPar k d n))
      ≤ (anchorPar k d n).lam * (2 * (anchorPar k d n).D1 *
          (√2 * √(d : ℝ) * √(anchorPar k d n).LP * (13 * k.ceta * √(d : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU h2D1) hb.lam_pos.le
    _ = 26 * √2 * k.ceta * d * ((anchorPar k d n).lam * (anchorPar k d n).D1 * √(anchorPar k d n).LP) := by
        linear_combination (26 * √2 * k.ceta * (anchorPar k d n).lam * (anchorPar k d n).D1 *
          √(anchorPar k d n).LP) * hdd
    _ = 26 * √2 * k.ceta * d * (√2 * k.clam) := by rw [hb.lam_mul_D1_mul_sqrt_LP]
    _ = 52 * k.clam * k.ceta * d := by linear_combination (26 * k.ceta * d * k.clam) * h22

/-- `λ 2 D₁ U_J ≤ c_λ c_η (C_W + C_W² + 1) d L_P` when `d ≤ n`:
`X̄ = η D_max (W_max (1 + ȳ) + (λ D₁/8)(W_max² + 1))`. -/
theorem lam_D1_uJ_le (hdn : (d : ℝ) ≤ n) :
    (anchorPar k d n).lam * (2 * (anchorPar k d n).D1 * uJ (anchorPar k d n)) ≤
      k.clam * k.ceta * (k.CW + k.CW ^ 2 + 1) * (d * (anchorPar k d n).LP) := by
  have hd1 := hb.one_le_d_real
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hnpos := hb.n_pos
  have hLpos : (0 : ℝ) ≤ (anchorPar k d n).LP := by linarith [hb.four_le_LP]
  have hceta := hb.ceta_pos
  have hclam := hb.clam_pos
  have hlam := hb.lam_pos
  have hD1 := hb.D1_pos
  have hCW : 3 ≤ k.CW := hb.valid.R1
  have hxB : xBar (anchorPar k d n) = (anchorPar k d n).eta * (anchorPar k d n).Dmax *
      ((anchorPar k d n).Wmax * (1 + (anchorPar k d n).eta / 8 * (anchorPar k d n).lam *
        (anchorPar k d n).Dmax * ((anchorPar k d n).Wmax ^ 2 + 1)) +
        ((anchorPar k d n).lam * (anchorPar k d n).D1 / 8) * ((anchorPar k d n).Wmax ^ 2 + 1)) := by
    unfold xBar
    rw [kap_eq]
    ring
  obtain ⟨hxnn, hxle⟩ := axi_xbar ((anchorPar k d n).eta * (anchorPar k d n).Dmax) (anchorPar k d n).Wmax
    ((anchorPar k d n).eta / 8 * (anchorPar k d n).lam * (anchorPar k d n).Dmax *
      ((anchorPar k d n).Wmax ^ 2 + 1))
    (anchorPar k d n).lam (anchorPar k d n).D1 k.clam k.ceta (hb.axi_P_le hdn)
    (mul_nonneg hb.eta_pos.le hb.Dmax_pos.le) hb.Wmax_pos.le hb.axi_y_nonneg hb.axi_y_le hlam.le hD1.le
    hb.axi_lam_D1_le hb.valid.R5 hceta.le
  have hxB0 : 0 ≤ xBar (anchorPar k d n) := by
    rw [hxB]
    exact hxnn
  have hxBle : xBar (anchorPar k d n) ≤
      k.ceta * (5 / 4 * (anchorPar k d n).Wmax + 1 / 80 * ((anchorPar k d n).Wmax ^ 2 + 1)) := by
    rw [hxB]
    exact hxle
  have h112 : √(rhoS (anchorPar k d n)) ≤ 1.12 := axi_sqrt_rho _ hb.axi_rho
  have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [hb.two_le_n_real]
  have huJ : uJ (anchorPar k d n) ≤ 0.28 * xBar (anchorPar k d n) := by
    unfold uJ
    simp only [anchorPar_n]
    rw [div_le_iff₀ (pow_pos hnpos 2)]
    have h1 : √(rhoS (anchorPar k d n)) * xBar (anchorPar k d n) ≤ 1.12 * xBar (anchorPar k d n) :=
      mul_le_mul_of_nonneg_right h112 hxB0
    have h2 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.28) hxB0)
    linarith
  have hin := axi_hin ((anchorPar k d n).Wmax) k.CW ((d : ℝ) * (anchorPar k d n).LP) hCW hb.axi_dL_one
    hb.axi_W_le hb.axi_W_sq
  have hl2 : 0 ≤ 2 * (anchorPar k d n).D1 := by linarith
  have hclam' : 0 ≤ k.clam := hclam.le
  calc (anchorPar k d n).lam * (2 * (anchorPar k d n).D1 * uJ (anchorPar k d n))
      ≤ (anchorPar k d n).lam * (2 * (anchorPar k d n).D1 * (0.28 * xBar (anchorPar k d n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huJ hl2) hlam.le
    _ = 0.56 * ((anchorPar k d n).lam * (anchorPar k d n).D1) * xBar (anchorPar k d n) := by ring
    _ ≤ 0.56 * k.clam * xBar (anchorPar k d n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.axi_lam_D1_le (by norm_num)) hxB0
    _ ≤ 0.56 * k.clam * (k.ceta * (5 / 4 * (anchorPar k d n).Wmax + 1 / 80 * ((anchorPar k d n).Wmax ^ 2 + 1))) :=
        mul_le_mul_of_nonneg_left hxBle (mul_nonneg (by norm_num) hclam')
    _ = k.clam * k.ceta * (0.7 * (anchorPar k d n).Wmax + 0.007 * ((anchorPar k d n).Wmax ^ 2 + 1)) := by ring
    _ ≤ k.clam * k.ceta * ((k.CW + k.CW ^ 2 + 1) * ((d : ℝ) * (anchorPar k d n).LP)) :=
        mul_le_mul_of_nonneg_left hin (mul_nonneg hclam' hceta.le)
    _ = k.clam * k.ceta * (k.CW + k.CW ^ 2 + 1) * (d * (anchorPar k d n).LP) := by ring

/-- `λ 2 D₁ U_mean ≤ c_λ² c_η² d`. -/
theorem lam_D1_uMn_le :
    (anchorPar k d n).lam * (2 * (anchorPar k d n).D1 * uMn (anchorPar k d n)) ≤ k.clam ^ 2 * k.ceta ^ 2 * d := by
  have hd0 : (0 : ℝ) ≤ d := by linarith [hb.one_le_d_real]
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hlam := hb.lam_pos
  have hclam := hb.clam_pos
  have hceta := hb.ceta_pos
  have hnb := hb.n_mul_eta_Dmax_sq_le
  have hld := hb.lam_mul_d_le
  have hsq := axi_sqrt_rho _ hb.axi_rho
  have huMn : uMn (anchorPar k d n) = √(rhoS (anchorPar k d n)) *
      ((n : ℝ) * ((anchorPar k d n).eta * (anchorPar k d n).Dmax) ^ 2) * ((anchorPar k d n).lam * d) / 4 := by
    unfold uMn
    simp only [anchorPar_n]
    rw [kap_eq]
    ring
  have hX0 : 0 ≤ (n : ℝ) * ((anchorPar k d n).eta * (anchorPar k d n).Dmax) ^ 2 := by positivity
  have hY : √(rhoS (anchorPar k d n)) * ((n : ℝ) * ((anchorPar k d n).eta * (anchorPar k d n).Dmax) ^ 2) ≤
      1.12 * (k.ceta ^ 2 * d) :=
    mul_le_mul hsq hnb hX0 (by norm_num)
  have h1 : √(rhoS (anchorPar k d n)) * ((n : ℝ) * ((anchorPar k d n).eta * (anchorPar k d n).Dmax) ^ 2) *
      ((anchorPar k d n).lam * d) ≤ 1.12 * (k.ceta ^ 2 * d) * k.clam :=
    mul_le_mul hY hld (mul_nonneg hlam.le hd0) (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hd0))
  have hU2 : uMn (anchorPar k d n) ≤ 1.12 * (k.ceta ^ 2 * d) * k.clam / 4 := by
    rw [huMn]
    linarith
  have h2D1 : 0 ≤ 2 * (anchorPar k d n).D1 := by linarith [hb.D1_pos]
  have hpos : 0 ≤ k.clam ^ 2 * k.ceta ^ 2 * d := by positivity
  calc (anchorPar k d n).lam * (2 * (anchorPar k d n).D1 * uMn (anchorPar k d n))
      ≤ (anchorPar k d n).lam * (2 * (anchorPar k d n).D1 * (1.12 * (k.ceta ^ 2 * d) * k.clam / 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU2 h2D1) hlam.le
    _ = 2 * ((anchorPar k d n).lam * (anchorPar k d n).D1) * (1.12 * (k.ceta ^ 2 * d) * k.clam / 4) := by ring
    _ ≤ 2 * k.clam * (1.12 * (k.ceta ^ 2 * d) * k.clam / 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.axi_lam_D1_le (by norm_num))
          (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hd0)) hclam.le)
            (by norm_num))
    _ ≤ k.clam ^ 2 * k.ceta ^ 2 * d := by linarith

/-- **The size of `λ Ξ`.** `λ (d + 16 F_max + Ξ)/4 ≤ K_X d L_P` when `d ≤ n`. -/
theorem lam_xiCS_le (hdn : (d : ℝ) ≤ n) :
    (anchorPar k d n).lam / 4 * (d + 16 * (anchorPar k d n).Fmax + xiCS (anchorPar k d n)) ≤
      awKX k * (d * (anchorPar k d n).LP) := by
  have hd1 := hb.one_le_d_real
  have hL4 := hb.four_le_LP
  have hl := hb.lam_pos.le
  have hcc := hb.ceta_pos.le
  have hclam := hb.clam_pos.le
  have hclam1 : k.clam ≤ 1 / 10 := hb.valid.R5
  have hs1 : 1 ≤ √k.CF := Real.one_le_sqrt.2 hb.valid.pos.2.2
  have hCW : 3 ≤ k.CW := hb.valid.R1
  have he0 := hb.eta_pos.le
  have hε0 := hb.epsS_nonneg
  have hε1 : (anchorPar k d n).epsS ≤ 1 / 10 := hb.size.K4
  have hϱ0 := rhoS_nonneg (anchorPar k d n)
  have hϱ := hb.axi_rho
  have hF := hb.Fmax_pos
  have hD1sq : (anchorPar k d n).D1 ^ 2 = 2 * (anchorPar k d n).Fmax := by
    unfold LGPar.D1
    rw [Real.sq_sqrt (by linarith)]
  have hnpos := hb.n_pos
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hbias : biasHRate (anchorPar k d n) ≤ (anchorPar k d n).lam / (2 * n * (anchorPar k d n).Fmax) :=
    min_le_left _ _
  have hB : (n : ℝ) * (anchorPar k d n).Fmax * biasHRate (anchorPar k d n) ≤ (anchorPar k d n).lam / 2 := by
    have hFne : (anchorPar k d n).Fmax ≠ 0 := hF.ne'
    calc (n : ℝ) * (anchorPar k d n).Fmax * biasHRate (anchorPar k d n)
        ≤ (n : ℝ) * (anchorPar k d n).Fmax * ((anchorPar k d n).lam / (2 * n * (anchorPar k d n).Fmax)) :=
          mul_le_mul_of_nonneg_left hbias (mul_nonneg hnpos.le hF.le)
      _ = (anchorPar k d n).lam / 2 := by
          field_simp
  have hlclam : (anchorPar k d n).lam ≤ k.clam :=
    le_trans (le_mul_of_one_le_right hb.lam_pos.le hd1) hb.lam_mul_d_le
  have hne : (n : ℝ) * ((anchorPar k d n).eta / n) = (anchorPar k d n).eta := by
    field_simp
  have A2 : (anchorPar k d n).lam * ((n : ℝ) * ((anchorPar k d n).eta / n)) =
      (anchorPar k d n).lam * (anchorPar k d n).eta := by
    rw [hne]
  have A3 : (anchorPar k d n).lam * (anchorPar k d n).eta ≤ k.clam * k.ceta :=
    le_trans (mul_le_mul_of_nonneg_left hb.eta_le_ceta hl) (mul_le_mul_of_nonneg_right hlclam hcc)
  have hfe : (anchorPar k d n).lam * ((anchorPar k d n).eta / 8 / 2) ≤ k.clam * k.ceta := by
    linarith [A3, mul_nonneg hl he0]
  have A4 := axi_cterm (anchorPar k d n).lam (n : ℝ) (anchorPar k d n).eta (cOne (anchorPar k d n))
    k.clam k.ceta 3.31 hnpos hl he0 (by norm_num) hb.cOne_le hlclam A3 hclam hcc
  have A5 := axi_cterm (anchorPar k d n).lam (n : ℝ) ((anchorPar k d n).eta / 8 / 2)
    (cTwo (anchorPar k d n)) k.clam k.ceta 10.9561 hnpos hl (div_nonneg (div_nonneg he0 (by norm_num))
      (by norm_num)) (by norm_num) hb.cTwo_le hlclam hfe hclam hcc
  have key := axi_xi_final (anchorPar k d n).lam (anchorPar k d n).Fmax (anchorPar k d n).eta (n : ℝ) (d : ℝ)
    (anchorPar k d n).LP (√k.CF) k.ceta k.clam k.CW (anchorPar k d n).D1 (anchorPar k d n).epsS
    (rhoS (anchorPar k d n)) (biasHRate (anchorPar k d n)) (cOne (anchorPar k d n)) (cTwo (anchorPar k d n))
    (nA (anchorPar k d n)) (thrB (anchorPar k d n)) (uMart (anchorPar k d n)) (uJ (anchorPar k d n))
    (uMn (anchorPar k d n)) hd1 hL4 hl hcc hclam hclam1 hs1 hCW he0 hε0 hε1 hϱ0 hϱ hD1sq hB hlclam
    hb.lam_mul_d_le hb.lam_mul_Fmax A2 A3 A4 A5 hb.lam_nA_le hb.lam_n_thrB_le hb.lam_D1_uMart_le
    (hb.lam_D1_uJ_le hdn) hb.lam_D1_uMn_le
  unfold xiCS
  rw [kap_eq]
  simp only [anchorPar_n]
  unfold awKX
  linarith [key]

end Blk

end BcoDim.Width
