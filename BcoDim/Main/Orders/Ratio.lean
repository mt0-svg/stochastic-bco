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
# The radius constant, the ratio, the number of stages and the relaxation times
-/

open Real

namespace BcoDim.Main.Orders

theorem ratio_K_eq_ceil (P : Point) : P.K = ⌈8 * √2 * P.r⌉₊ := by
  show ⌈8 * √2 * P.D / P.R0⌉₊ = ⌈8 * √2 * (P.D / P.R0)⌉₊
  rw [mul_div_assoc]

theorem ratio_stages_point (P : Point) (h1 : 1 ≤ P.r) :
    8 * √2 * P.r ≤ (P.K : ℝ) ∧ (P.K : ℝ) ≤ 8 * √2 * P.r + 1 := by
  rw [ratio_K_eq_ceil]
  have h0 : 0 ≤ 8 * √2 * P.r := mul_nonneg (by positivity) (by linarith)
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one h0).le⟩

theorem ratio_cR_point (P : Point) (hcR0 : 0 < P.A.cR0) (hCw : 0 ≤ P.Cw) (hl : 1 ≤ P.ell)
    (hL1 : P.ell / 2 ≤ log (2 * P.n / P.h1)) (hL2 : log (2 * P.n / P.h1) ≤ 2 * P.ell) :
    P.A.cR0 ≤ P.cR ∧ P.cR ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw * P.ell ^ P.aw) := by
  have hℓ0 : 0 ≤ P.ell := by linarith
  have hL0 : 0 ≤ log (2 * P.n / P.h1) := by linarith
  have hwn : P.wn = P.Cw * log (2 * P.n / P.h1) ^ P.aw := rfl
  have hw0 : 0 ≤ P.wn := by
    rw [hwn]; exact mul_nonneg hCw (pow_nonneg hL0 _)
  have hX0 : 0 ≤ P.Cw * 2 ^ P.aw * P.ell ^ P.aw :=
    mul_nonneg (mul_nonneg hCw (by positivity)) (pow_nonneg hℓ0 _)
  have hwX : P.wn ≤ P.Cw * 2 ^ P.aw * P.ell ^ P.aw := by
    have hp : log (2 * P.n / P.h1) ^ P.aw ≤ (2 * P.ell) ^ P.aw := pow_le_pow_left₀ hL0 hL2 _
    have hm : (2 * P.ell) ^ P.aw = 2 ^ P.aw * P.ell ^ P.aw := mul_pow _ _ _
    rw [hwn]
    calc P.Cw * log (2 * P.n / P.h1) ^ P.aw ≤ P.Cw * ((2 * P.ell) ^ P.aw) :=
          mul_le_mul_of_nonneg_left hp hCw
      _ = P.Cw * 2 ^ P.aw * P.ell ^ P.aw := by rw [hm]; ring
  have hcR : P.cR = P.A.cR0 * max 1 P.wn := rfl
  rw [hcR]
  constructor
  · exact le_mul_of_one_le_right hcR0.le (le_max_left _ _)
  · refine mul_le_mul_of_nonneg_left ?_ hcR0.le
    exact max_le (by linarith) (by linarith)

/-- The radius constant between `c_R0` and `c_R0 (1 + C_w 2^{a_w} ℓ^{a_w})`. -/
theorem radiusConstSpec (hA : AnchorLogSpec) : RadiusConstSpec := by
  intro I hI
  obtain ⟨n0, h0⟩ := hA I hI
  refine ⟨n0, fun n hn G hG => ?_⟩
  obtain ⟨hl, hL1, hL2⟩ := h0 n hn G hG
  exact ratio_cR_point ⟨I, n, G⟩ hI.abs.cR0_pos hI.Cw_nonneg hl hL1 hL2

theorem ratio_r_point (P : Point) (hn : 1 ≤ P.n) (hℓ : 1 ≤ P.ell) (hρo : 0 < P.A.ρo)
    (hcR0 : 0 < P.A.cR0) (hcR1 : P.A.cR0 ≤ P.cR)
    (hcR2 : P.cR ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw * P.ell ^ P.aw))
    (hD1 : (P.n : ℝ) ≤ P.D1)
    (h1 : 2 * P.A.cR0 * (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.ell ^ 0 ≤ (P.n : ℝ) ^ (1 / 2 : ℝ))
    (h2 : 2 * (P.A.cR0 * P.Cw * 2 ^ P.aw) * (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.ell ^ P.aw
      ≤ (P.n : ℝ) ^ (1 / 2 : ℝ)) :
    P.r = √(P.C0 * P.n) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR) ∧ 1 ≤ P.r := by
  have hnR : (1 : ℝ) ≤ P.n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < P.n := by linarith
  have hD1pos : 0 < P.D1 := by linarith
  have hDdef : P.D = (1 + P.A.ρo) * P.D1 := rfl
  have hDpos : 0 < P.D := by
    rw [hDdef]; exact mul_pos (by linarith) hD1pos
  have hC0def : P.C0 = 25 * P.ell := rfl
  have hC0ge : 1 ≤ P.C0 := by rw [hC0def]; linarith
  have hC0pos : 0 < P.C0 := by linarith
  have hsn : 0 < P.C0 * P.n := mul_pos hC0pos hnpos
  have hs : 0 < √(P.C0 * P.n) := Real.sqrt_pos.2 hsn
  have hnρ : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hcRpos : 0 < P.cR := lt_of_lt_of_le hcR0 hcR1
  have hrdef : P.r = P.D / P.R0 := rfl
  have hR0def : P.R0 = (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR * P.D / √(P.C0 * P.n) := rfl
  have hrval : P.r = √(P.C0 * P.n) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR) := by
    rw [hrdef, hR0def]
    field_simp
  refine ⟨hrval, ?_⟩
  rw [hrval]
  refine (one_le_div₀ (mul_pos hnρ hcRpos)).2 ?_
  have hnC : (P.n : ℝ) ≤ P.C0 * P.n := le_mul_of_one_le_left hnpos.le hC0ge
  have hsq : √(P.n : ℝ) ≤ √(P.C0 * P.n) := Real.sqrt_le_sqrt hnC
  have hsqe : √(P.n : ℝ) = (P.n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hc : (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR
      ≤ (P.n : ℝ) ^ (P.E.ρ : ℝ) * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw * P.ell ^ P.aw)) :=
    mul_le_mul_of_nonneg_left hcR2 hnρ.le
  have hmain : (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR ≤ (P.n : ℝ) ^ (1 / 2 : ℝ) := by
    simp only [pow_zero, mul_one] at h1
    linarith [hc, h1, h2]
  calc (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR ≤ (P.n : ℝ) ^ (1 / 2 : ℝ) := hmain
    _ = √(P.n : ℝ) := hsqe.symm
    _ ≤ √(P.C0 * P.n) := hsq

/-- The ratio `r = (C₀ n)^{1/2}/(n^ρ c_R) ≥ 1`. -/
theorem ratioSpec (hA : AnchorLogSpec) (hR : RadiusConstSpec) (hD : DepthSpec) : RatioSpec := by
  intro I hI
  obtain ⟨_, _, hDE⟩ := hD I hI
  have hp1 : I.Eventually fun P => 2 * I.A.cR0 * (P.n : ℝ) ^ (I.E.ρ : ℝ) * log (P.n / P.G) ^ 0
      ≤ (P.n : ℝ) ^ (1 / 2 : ℝ) :=
    Inputs.eventually_polylog_le hI.c1_pos hI.g_pos.le (2 * I.A.cR0) (I.E.ρ : ℝ) (1 / 2 : ℝ) 0 (by
      have hk : 0 ≤ I.c1 * (4 * (I.aw : ℝ) + 40) := mul_nonneg hI.c1_pos.le (by positivity)
      have := hI.ρ_pos
      have := hI.ρ_lt
      push_cast
      linarith)
  have hp2 : I.Eventually fun P => 2 * (I.A.cR0 * I.Cw * 2 ^ I.aw) * (P.n : ℝ) ^ (I.E.ρ : ℝ)
      * log (P.n / P.G) ^ I.aw ≤ (P.n : ℝ) ^ (1 / 2 : ℝ) :=
    Inputs.eventually_polylog_le hI.c1_pos hI.g_pos.le (2 * (I.A.cR0 * I.Cw * 2 ^ I.aw))
      (I.E.ρ : ℝ) (1 / 2 : ℝ) I.aw (by
      have hk : 0 ≤ (I.aw : ℝ) * I.c1 := mul_nonneg (by positivity) hI.c1_pos.le
      have hk2 : 0 ≤ I.c1 * (4 * (I.aw : ℝ) + 40) := mul_nonneg hI.c1_pos.le (by positivity)
      have := hI.ρ_pos
      have := hI.ρ_lt
      have := hI.c1_pos
      linarith)
  have hE := (hA I hI).and ((Inputs.eventually_n_ge (I := I) 1).and
    ((hR I hI).and (hDE.and (hp1.and hp2))))
  obtain ⟨n0, h0⟩ := hE
  refine ⟨n0, fun n hn G hG => ?_⟩
  obtain ⟨⟨hℓ, -⟩, hN, ⟨hcR1, hcR2⟩, ⟨hD1, -⟩, hq1, hq2⟩ := h0 n hn G hG
  exact ratio_r_point ⟨I, n, G⟩ hN hℓ (div_pos (mul_pos hI.abs.dTest_pos hI.abs.C1_pos) hI.abs.cp_pos)
    hI.abs.cR0_pos hcR1 hcR2 hD1 hq1 hq2

/-- The number of stages: `8√2 r ≤ K ≤ 8√2 r + 1`. -/
theorem stagesSpec (hr : RatioSpec) : StagesSpec := by
  intro I hI
  obtain ⟨n0, h0⟩ := hr I hI
  exact ⟨n0, fun n hn G hG => ratio_stages_point ⟨I, n, G⟩ (h0 n hn G hG).2⟩

theorem ratio_ceil_le {y z : ℝ} (hy : y ≤ z - 1) (hz : 0 ≤ z) : (⌈y⌉₊ : ℝ) ≤ z := by
  rcases le_or_gt 0 y with h | h
  · have := Nat.ceil_lt_add_one h
    linarith
  · have h0 : ⌈y⌉₊ = 0 := Nat.ceil_eq_zero.2 h.le
    rw [h0]
    simpa using hz

theorem ratio_log_sqrt_le (P : Point) (hℓ : 1 ≤ P.ell) (hlogn : log (P.n : ℝ) ≤ P.ell)
    (hnpos : (0 : ℝ) < P.n) :
    log (√(P.C0 * P.n)) ≤ P.ell + log 25 / 2 := by
  have hC0def : P.C0 = 25 * P.ell := rfl
  have hℓpos : 0 < P.ell := by linarith
  have hC0pos : 0 < P.C0 := by rw [hC0def]; linarith
  have hlogℓ : log P.ell ≤ P.ell - 1 := Real.log_le_sub_one_of_pos hℓpos
  have hC0log : log P.C0 = log 25 + log P.ell := by
    rw [hC0def]; exact Real.log_mul (by norm_num) hℓpos.ne'
  have hsq : log (√(P.C0 * P.n)) = (log P.C0 + log (P.n : ℝ)) / 2 := by
    rw [Real.log_sqrt (mul_pos hC0pos hnpos).le, Real.log_mul hC0pos.ne' hnpos.ne']
  rw [hsq, hC0log]
  linarith

theorem ratio_relax_point (P : Point) (kap : ℝ) (hn : 1 ≤ P.n) (hℓ2 : 2 ≤ P.ell)
    (hℓκ : kap + 1 ≤ P.ell) (hlogn : log (P.n : ℝ) ≤ P.ell) (hρ : 0 ≤ (P.E.ρ : ℝ))
    (hr : P.r = √(P.C0 * P.n) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR)) (hr1 : 1 ≤ P.r)
    (hcR0 : 0 < P.A.cR0) (hcR1 : P.A.cR0 ≤ P.cR)
    (hκA : log (40000 / P.A.cR0) + log 25 / 2 ≤ kap)
    (hκB : log (4.07 / (30 * √2)) + log 25 / 2 ≤ kap) :
    6 ≤ P.Mb ∧ log (40000 * P.r) ≤ P.Mb ∧ 4.07 * √(P.C0 * P.n) / (30 * √2) ≤ exp (P.Mb : ℝ) ∧
      (P.Mb : ℝ) ≤ 3 * P.ell := by
  have hnR : (1 : ℝ) ≤ P.n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < P.n := by linarith
  have hC0def : P.C0 = 25 * P.ell := rfl
  have hC0pos : 0 < P.C0 := by rw [hC0def]; linarith
  have hu : 0 < √(P.C0 * P.n) := Real.sqrt_pos.2 (mul_pos hC0pos hnpos)
  have hlogu := ratio_log_sqrt_le P (by linarith) hlogn hnpos
  have hden : P.A.cR0 ≤ (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR := by
    have hpow : 1 ≤ (P.n : ℝ) ^ (P.E.ρ : ℝ) := Real.one_le_rpow hnR hρ
    have hcRnn : 0 ≤ P.cR := hcR0.le.trans hcR1
    exact hcR1.trans (le_mul_of_one_le_left hcRnn hpow)
  have hr_le : P.r ≤ √(P.C0 * P.n) / P.A.cR0 := by
    rw [hr]; exact div_le_div_of_nonneg_left hu.le hcR0 hden
  have hA_le : 40000 * P.r ≤ (40000 / P.A.cR0) * √(P.C0 * P.n) := by
    calc 40000 * P.r ≤ 40000 * (√(P.C0 * P.n) / P.A.cR0) :=
          mul_le_mul_of_nonneg_left hr_le (by norm_num)
      _ = (40000 / P.A.cR0) * √(P.C0 * P.n) := by ring
  have hA_log : log (40000 * P.r) ≤ P.ell + kap := by
    have hpos : 0 < 40000 * P.r := by linarith
    have hK : (0 : ℝ) < 40000 / P.A.cR0 := div_pos (by norm_num) hcR0
    calc log (40000 * P.r) ≤ log ((40000 / P.A.cR0) * √(P.C0 * P.n)) :=
          Real.log_le_log hpos hA_le
      _ = log (40000 / P.A.cR0) + log (√(P.C0 * P.n)) := Real.log_mul hK.ne' hu.ne'
      _ ≤ P.ell + kap := by linarith
  have hK_B : (0 : ℝ) < 4.07 / (30 * √2) :=
    div_pos (by norm_num) (mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num)))
  have hB_log : log (4.07 * √(P.C0 * P.n) / (30 * √2)) ≤ P.ell + kap := by
    have heq : 4.07 * √(P.C0 * P.n) / (30 * √2) = (4.07 / (30 * √2)) * √(P.C0 * P.n) := by ring
    rw [heq, Real.log_mul hK_B.ne' hu.ne']
    linarith
  have hMb : P.Mb = max (max 6 ⌈log (40000 * P.r)⌉₊) ⌈log (4.07 * √(P.C0 * P.n) / (30 * √2))⌉₊ := rfl
  have hA_nat : ⌈log (40000 * P.r)⌉₊ ≤ P.Mb := by
    rw [hMb]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hB_nat : ⌈log (4.07 * √(P.C0 * P.n) / (30 * √2))⌉₊ ≤ P.Mb := by
    rw [hMb]; exact le_max_right _ _
  have hA3 : (⌈log (40000 * P.r)⌉₊ : ℝ) ≤ 3 * P.ell :=
    ratio_ceil_le (by linarith) (by linarith)
  have hB3 : (⌈log (4.07 * √(P.C0 * P.n) / (30 * √2))⌉₊ : ℝ) ≤ 3 * P.ell :=
    ratio_ceil_le (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMb]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (Nat.le_ceil _) (by exact_mod_cast hA_nat)
  · have hpos : 0 < 4.07 * √(P.C0 * P.n) / (30 * √2) :=
      div_pos (mul_pos (by norm_num) hu) (mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num)))
    calc 4.07 * √(P.C0 * P.n) / (30 * √2)
        = exp (log (4.07 * √(P.C0 * P.n) / (30 * √2))) := (Real.exp_log hpos).symm
      _ ≤ exp (P.Mb : ℝ) :=
          Real.exp_le_exp.2 (le_trans (Nat.le_ceil _) (by exact_mod_cast hB_nat))
  · rw [hMb]
    push_cast
    exact max_le (max_le (by linarith) hA3) hB3

/-- The relaxation times: `6 ≤ M`, `log(4·10⁴ r) ≤ M`, the burn-in floor and `M ≤ 3ℓ`. -/
theorem relaxSpec (hR : RadiusConstSpec) (hr : RatioSpec) : RelaxSpec := by
  intro I hI
  obtain ⟨kap, hκA, hκB⟩ : ∃ kap : ℝ, log (40000 / I.A.cR0) + log 25 / 2 ≤ kap ∧
      log (4.07 / (30 * √2)) + log 25 / 2 ≤ kap :=
    ⟨max (log (40000 / I.A.cR0) + log 25 / 2) (log (4.07 / (30 * √2)) + log 25 / 2),
      le_max_left _ _, le_max_right _ _⟩
  have hE := (Inputs.eventually_n_ge (I := I) 1).and
    ((Inputs.eventually_ell_ge hI.g_pos.le 2).and
      ((Inputs.eventually_ell_ge hI.g_pos.le (kap + 1)).and ((hr I hI).and (hR I hI))))
  obtain ⟨n0, h0⟩ := hE
  refine ⟨n0, fun n hn G hG => ?_⟩
  obtain ⟨hN, hℓ2, hℓκ, ⟨hr0, hr1⟩, ⟨hcR1, hcR2⟩⟩ := h0 n hn G hG
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hN
  have hlogn0 : 0 ≤ log (n : ℝ) := Real.log_nonneg hnR
  have hle := hG.le_ell hN
  have hgl : 0 ≤ (I.E.g : ℝ) * log (n : ℝ) := mul_nonneg hI.g_pos.le hlogn0
  have hlogn : log (n : ℝ) ≤ log (n / G) := by linarith
  exact ratio_relax_point ⟨I, n, G⟩ kap hN hℓ2 hℓκ hlogn hI.ρ_pos.le hr0 hr1 hI.abs.cR0_pos hcR1
    hκA hκB

end BcoDim.Main.Orders
