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
# The anchor's horizon and depth
-/

open Real

namespace BcoDim.Main.Orders

/-- The horizon at real arguments: `⌈X⌉₊` with `X = c n³ L⁸/h₁²` and `L = log(2n/h₁)` is at least two and has
logarithm at most `20 ℓ`. -/
theorem depth_horizon_real (c C1 hDen G n h1 ℓ : ℝ) (hc : 0 < c) (hC1 : 0 < C1) (hD : 0 < hDen) (hG : 0 < G)
    (hn : 1 ≤ n) (hcn : 128 ≤ c * n) (hlow : C1 * G / (2 * hDen) ≤ h1) (hup : h1 ≤ 1 / 2)
    (hℓ : ℓ = log (n / G)) (hlogn : log n ≤ ℓ) (hL1 : 1 ≤ ℓ)
    (hL2 : ℓ / 2 ≤ log (2 * n / h1)) (hL3 : log (2 * n / h1) ≤ 2 * ℓ)
    (hC0 : log 2 + log c - 2 * log C1 + 2 * log (2 * hDen) ≤ ℓ) :
    2 ≤ ⌈c * n ^ 3 * log (2 * n / h1) ^ 8 / h1 ^ 2⌉₊ ∧
      log (⌈c * n ^ 3 * log (2 * n / h1) ^ 8 / h1 ^ 2⌉₊ : ℝ) ≤ 20 * ℓ := by
  have hn0 : 0 < n := by linarith
  have hh1 : 0 < h1 := lt_of_lt_of_le (div_pos (mul_pos hC1 hG) (by linarith)) hlow
  have hT0' : 0 < c * n ^ 3 := mul_pos hc (pow_pos hn0 3)
  have hn3 : n ≤ n ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hn0.le (sub_nonneg.2 hn)) (by linarith : (0:ℝ) ≤ n + 1)]
  have hT : 128 ≤ c * n ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hn3 hc.le]
  have hh2 : h1 ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_le_mul hup hup hh1.le (by norm_num : (0:ℝ) ≤ 1 / 2)]
  set L := log (2 * n / h1) with hLdef
  have hL0 : 0 < L := by linarith
  have hL8 : (1 / 256 : ℝ) ≤ L ^ 8 := by
    have h12 : (1 / 2 : ℝ) ≤ L := by linarith
    calc (1 / 256 : ℝ) = (1 / 2) ^ 8 := by norm_num
      _ ≤ L ^ 8 := pow_le_pow_left₀ (by norm_num) h12 8
  set X := c * n ^ 3 * L ^ 8 / h1 ^ 2 with hXdef
  have hX2 : 2 ≤ X := by
    rw [hXdef, le_div_iff₀ (pow_pos hh1 2)]
    have h8 := mul_le_mul_of_nonneg_left hL8 hT0'.le
    nlinarith
  have hX0 : 0 ≤ X := by linarith
  have hXpos : (0:ℝ) < X := by linarith
  have hceil2 : 2 ≤ ⌈X⌉₊ := by
    have h : (2:ℝ) ≤ (⌈X⌉₊ : ℝ) := hX2.trans (Nat.le_ceil X)
    exact_mod_cast h
  have hceilR : (2:ℝ) ≤ (⌈X⌉₊ : ℝ) := by exact_mod_cast hceil2
  refine ⟨hceil2, ?_⟩
  have hup2 : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
    have h := Nat.ceil_lt_add_one hX0
    linarith
  have hlogX1 : log (⌈X⌉₊ : ℝ) ≤ log 2 + log X := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hXpos.ne']
    exact Real.log_le_log (by linarith) hup2
  have hlogXeq : log X = log c + 3 * log n + 8 * log L - 2 * log h1 := by
    have hcn3 : c * n ^ 3 ≠ 0 := (mul_pos hc (pow_pos hn0 3)).ne'
    have hL8ne : L ^ 8 ≠ 0 := (pow_pos hL0 8).ne'
    rw [hXdef, Real.log_div (mul_ne_zero hcn3 hL8ne) (pow_pos hh1 2).ne',
      Real.log_mul hcn3 hL8ne, Real.log_mul hc.ne' (pow_pos hn0 3).ne', Real.log_pow, Real.log_pow,
      Real.log_pow]
    push_cast
    ring
  have hlogL : log L ≤ 2 * ℓ := by
    have := Real.log_le_sub_one_of_pos hL0
    linarith
  have hlogh1 : -2 * log h1 ≤ -2 * log C1 + 2 * ℓ - 2 * log n + 2 * log (2 * hDen) := by
    have hb : log (C1 * G / (2 * hDen)) ≤ log h1 :=
      Real.log_le_log (div_pos (mul_pos hC1 hG) (by linarith)) hlow
    have hbeq : log (C1 * G / (2 * hDen)) = log C1 + log G - log (2 * hDen) := by
      rw [Real.log_div (mul_pos hC1 hG).ne' (mul_pos (by norm_num : (0:ℝ) < 2) hD).ne',
        Real.log_mul hC1.ne' hG.ne']
    have hG' : log G = log n - ℓ := by
      rw [hℓ, Real.log_div hn0.ne' hG.ne']
      ring
    linarith
  linarith

/-- The depth at real arguments: `n ≤ D₁ ≤ c n ℓ²` with `D₁ = (2 C_F n² L_P³)^{1/2}`, `L_P = log(M^m)`, `M` the
maximum of `2`, `N₁`, `n` and `√n`, and `c = (16000 C_F m³)^{1/2}`. -/
theorem depth_depth_real (CF : ℝ) (mA : ℕ) (n ℓ N1 : ℝ) (hCF : 0 < CF) (hm : 1 ≤ mA) (hn : 1 ≤ n)
    (hℓ : 1 ≤ ℓ) (hlogn : log n ≤ ℓ) (hTn : max 1 (1 / (2 * CF)) ≤ log n) (hN1 : 2 ≤ N1)
    (hN1l : log N1 ≤ 20 * ℓ) :
    n ≤ √(2 * (CF * n ^ 2 * log (max (max 2 N1) (max n √n) ^ mA) ^ 3)) ∧
      √(2 * (CF * n ^ 2 * log (max (max 2 N1) (max n √n) ^ mA) ^ 3)) ≤
        √(16000 * CF * (mA : ℝ) ^ 3) * n * ℓ ^ 2 := by
  have hmR : (1 : ℝ) ≤ mA := by exact_mod_cast hm
  have hn0 : 0 < n := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hsq : √n ≤ n := by
    calc √n ≤ √(n ^ 2) := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hn0.le (sub_nonneg.2 hn)])
      _ = n := Real.sqrt_sq hn0.le
  have hnexp : n ≤ exp (20 * ℓ) := (Real.log_le_iff_le_exp hn0).1 (by linarith)
  have hlog2 : log 2 ≤ 20 * ℓ := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have h2exp : (2:ℝ) ≤ exp (20 * ℓ) := (Real.log_le_iff_le_exp (by norm_num)).1 hlog2
  have hN1exp : N1 ≤ exp (20 * ℓ) := (Real.log_le_iff_le_exp (by linarith)).1 hN1l
  set M := max (max 2 N1) (max n √n) with hMdef
  have hM2 : (2:ℝ) ≤ M := le_trans (le_max_left 2 N1) (le_max_left _ _)
  have hMn : n ≤ M := le_trans (le_max_left n √n) (le_max_right _ _)
  have hM0 : 0 < M := by linarith
  have hMexp : M ≤ exp (20 * ℓ) :=
    max_le (max_le h2exp hN1exp) (max_le hnexp (hsq.trans hnexp))
  have hlogM : log M ≤ 20 * ℓ := (Real.log_le_iff_le_exp hM0).2 hMexp
  have hlogM0 : 0 ≤ log M := le_trans (Real.log_nonneg hn) (Real.log_le_log hn0 hMn)
  have hLPeq : log (M ^ mA) = (mA : ℝ) * log M := Real.log_pow M mA
  set LP := log (M ^ mA) with hLPdef
  have hlogn_M : log n ≤ log M := Real.log_le_log hn0 hMn
  have hmul : log M ≤ (mA : ℝ) * log M := le_mul_of_one_le_left hlogM0 hmR
  have hLP_lo : log n ≤ LP := by
    rw [hLPeq]
    linarith
  have hLP_hi : LP ≤ (mA : ℝ) * (20 * ℓ) := by
    rw [hLPeq]
    exact mul_le_mul_of_nonneg_left hlogM (by linarith)
  have hLP0 : 0 ≤ LP := le_trans (Real.log_nonneg hn) hLP_lo
  obtain ⟨hT1, hT2⟩ := max_le_iff.1 hTn
  have hLP1 : 1 ≤ LP := le_trans hT1 hLP_lo
  have hLP2 : 1 / (2 * CF) ≤ LP := le_trans hT2 hLP_lo
  have hcrit : 1 ≤ LP * (2 * CF) := (div_le_iff₀ (by linarith)).1 hLP2
  have hLP3 : LP ≤ LP ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hLP0 (sub_nonneg.2 hLP1)) (by linarith : (0:ℝ) ≤ LP + 1)]
  have h4 : 1 ≤ 2 * CF * LP ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hLP3 (by linarith : (0:ℝ) ≤ 2 * CF)]
  have hD1lo : n ≤ √(2 * (CF * n ^ 2 * LP ^ 3)) := by
    calc n = √(n ^ 2) := (Real.sqrt_sq hn0.le).symm
      _ ≤ √(2 * (CF * n ^ 2 * LP ^ 3)) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg n)])
  set c := √(16000 * CF * (mA : ℝ) ^ 3) with hcdef
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 16000 * CF * (mA : ℝ) ^ 3 :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hCF.le) (pow_nonneg (by linarith) 3))
  have hR0 : 0 ≤ c * n * ℓ ^ 2 := mul_nonneg (mul_nonneg hc0 hn0.le) (sq_nonneg ℓ)
  have hLP3' : LP ^ 3 ≤ 8000 * (mA : ℝ) ^ 3 * ℓ ^ 4 := by
    have a1 : LP ^ 3 ≤ ((mA : ℝ) * (20 * ℓ)) ^ 3 := pow_le_pow_left₀ hLP0 hLP_hi 3
    have a2 : ℓ ^ 3 ≤ ℓ ^ 4 := by
      nlinarith [mul_nonneg (pow_nonneg hℓ0 3) (sub_nonneg.2 hℓ)]
    have a3 : ((mA : ℝ) * (20 * ℓ)) ^ 3 = 8000 * (mA : ℝ) ^ 3 * ℓ ^ 3 := by ring
    have a4 : 8000 * (mA : ℝ) ^ 3 * ℓ ^ 3 ≤ 8000 * (mA : ℝ) ^ 3 * ℓ ^ 4 :=
      mul_le_mul_of_nonneg_left a2 (by positivity)
    linarith
  have hkey : 2 * (CF * n ^ 2 * LP ^ 3) ≤ (c * n * ℓ ^ 2) ^ 2 := by
    have e : (c * n * ℓ ^ 2) ^ 2 = c ^ 2 * (n ^ 2 * ℓ ^ 4) := by ring
    rw [e, hc2]
    have h5 := mul_le_mul_of_nonneg_left hLP3'
      (mul_nonneg (by linarith : (0:ℝ) ≤ 2 * CF) (sq_nonneg n))
    nlinarith [h5]
  refine ⟨hD1lo, ?_⟩
  calc √(2 * (CF * n ^ 2 * LP ^ 3)) ≤ √((c * n * ℓ ^ 2) ^ 2) := Real.sqrt_le_sqrt hkey
    _ = c * n * ℓ ^ 2 := Real.sqrt_sq hR0

/-- The horizon: `2 ≤ n₁` and `log n₁ ≤ 20 ℓ`. -/
theorem horizonSpec (hL : LevelSpec) (hA : AnchorLogSpec) : HorizonSpec := by
  intro I hI
  have hg : (0:ℝ) ≤ I.E.g := hI.g_pos.le
  have hc : 0 < I.Chor := hI.Chor_pos
  have hC1 : 0 < I.A.C1 := hI.abs.C1_pos
  have hD : 0 < I.A.hDen := hI.abs.hDen_pos
  have hC0 := Inputs.eventually_ell_ge (I := I) hg
    (log 2 + log I.Chor - 2 * log I.A.C1 + 2 * log (2 * I.A.hDen))
  obtain ⟨n0, h0⟩ := (((hL I hI).and (hA I hI)).and hC0).and
    (Inputs.eventually_n_ge (I := I) (⌈128 / I.Chor⌉₊ + 1))
  refine ⟨n0, fun n hn G hG => ?_⟩
  obtain ⟨⟨⟨⟨-, hCh⟩, ⟨hℓ1, hL2, hL3⟩⟩, hC0'⟩, hNn⟩ := h0 n hn G hG
  have hNn' : ⌈128 / I.Chor⌉₊ + 1 ≤ n := hNn
  have hn1 : 1 ≤ n := by omega
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hcast : (⌈128 / I.Chor⌉₊ : ℝ) ≤ n := by
    exact_mod_cast (show ⌈128 / I.Chor⌉₊ ≤ n by omega)
  have hcn : 128 ≤ I.Chor * n := by
    have h1 : 128 / I.Chor ≤ (n:ℝ) := (Nat.le_ceil _).trans hcast
    have h2 := (div_le_iff₀ hc).1 h1
    linarith
  have hκ : (1:ℝ) ≤ (n:ℝ) ^ (I.E.k : ℝ) := Real.one_le_rpow hnR (by linarith [hI.k_pos])
  have hlow : I.A.C1 * G / (2 * I.A.hDen) ≤ Point.h1 ⟨I, n, G⟩ := by
    show I.A.C1 * G / (2 * I.A.hDen) ≤ I.A.C1 * ((n:ℝ) ^ (I.E.k : ℝ) * G / I.A.hDen) / 2
    have e : I.A.C1 * ((n:ℝ) ^ (I.E.k : ℝ) * G / I.A.hDen) / 2
        = I.A.C1 * G / (2 * I.A.hDen) * (n:ℝ) ^ (I.E.k : ℝ) := by ring
    rw [e]
    exact le_mul_of_one_le_right (div_pos (mul_pos hC1 hG.G_pos) (by linarith)).le hκ
  have hup : Point.h1 ⟨I, n, G⟩ ≤ 1 / 2 := by
    show I.A.C1 * Point.h ⟨I, n, G⟩ / 2 ≤ 1 / 2
    have hCh' : I.A.C1 * Point.h ⟨I, n, G⟩ ≤ 1 := hCh
    linarith
  have hlogn : log (n:ℝ) ≤ Point.ell ⟨I, n, G⟩ := by
    have h := hG.le_ell hn1
    have hl0 : 0 ≤ log (n:ℝ) := Real.log_nonneg hnR
    show log (n:ℝ) ≤ log ((n:ℝ) / G)
    nlinarith [mul_nonneg hg hl0]
  have hℓ1' : 1 ≤ Point.ell ⟨I, n, G⟩ := hℓ1
  have hL2' : Point.ell ⟨I, n, G⟩ / 2 ≤ log (2 * (n:ℝ) / Point.h1 ⟨I, n, G⟩) := hL2
  have hL3' : log (2 * (n:ℝ) / Point.h1 ⟨I, n, G⟩) ≤ 2 * Point.ell ⟨I, n, G⟩ := hL3
  have hC0'' : log 2 + log I.Chor - 2 * log I.A.C1 + 2 * log (2 * I.A.hDen) ≤
      Point.ell ⟨I, n, G⟩ := hC0'
  exact depth_horizon_real I.Chor I.A.C1 I.A.hDen G n (Point.h1 ⟨I, n, G⟩) (Point.ell ⟨I, n, G⟩)
    hc hC1 hD hG.G_pos hnR hcn hlow hup rfl hlogn hℓ1' hL2' hL3' hC0''

/-- The depth: `n ≤ D₁ ≤ c n ℓ²` for the constant `c = (16000 C_F m³)^{1/2}`. -/
theorem depthSpec (hA : AnchorLogSpec) (hH : HorizonSpec) : DepthSpec := by
  intro I hI
  have hCF : 0 < I.CF := hI.CF_pos
  have hm : (1 : ℝ) ≤ I.mA := by exact_mod_cast hI.mA_pos
  refine ⟨√(16000 * I.CF * (I.mA : ℝ) ^ 3),
    Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) hCF) (pow_pos (by linarith) 3)), ?_⟩
  have hT := Inputs.eventually_log_ge (I := I) (max 1 (1 / (2 * I.CF)))
  obtain ⟨n0, h0⟩ := (((hA I hI).and (hH I hI)).and hT).and (Inputs.eventually_n_ge (I := I) 1)
  refine ⟨n0, fun n hn G hG => ?_⟩
  obtain ⟨⟨⟨⟨hℓ1, -⟩, ⟨hN2, hN2l⟩⟩, hTn⟩, hn1⟩ := h0 n hn G hG
  have hn1' : 1 ≤ n := hn1
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1'
  have hg : (0:ℝ) ≤ I.E.g := hI.g_pos.le
  have hlogn : log (n:ℝ) ≤ Point.ell ⟨I, n, G⟩ := by
    have h := hG.le_ell hn1'
    have hl0 : 0 ≤ log (n:ℝ) := Real.log_nonneg hnR
    show log (n:ℝ) ≤ log ((n:ℝ) / G)
    nlinarith [mul_nonneg hg hl0]
  have hN2' : 2 ≤ Point.n1 ⟨I, n, G⟩ := hN2
  have hN2R : (2:ℝ) ≤ ((Point.n1 ⟨I, n, G⟩ : ℕ) : ℝ) := by exact_mod_cast hN2'
  have hN2lR : log ((Point.n1 ⟨I, n, G⟩ : ℕ) : ℝ) ≤ 20 * Point.ell ⟨I, n, G⟩ := hN2l
  have hℓ1' : 1 ≤ Point.ell ⟨I, n, G⟩ := hℓ1
  have hTn' : max 1 (1 / (2 * I.CF)) ≤ log (n:ℝ) := hTn
  exact depth_depth_real I.CF I.mA (n:ℝ) (Point.ell ⟨I, n, G⟩) ((Point.n1 ⟨I, n, G⟩ : ℕ) : ℝ)
    hCF hI.mA_pos hnR hℓ1' hlogn hTn' hN2R hN2lR

end BcoDim.Main.Orders
