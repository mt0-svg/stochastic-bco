/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.PMain.Params.Valid
public import BcoDim.PMain.TopDef

/-!
# The failure of the run by route PS at the point, at every large dimension

`eventually12_failF`: `(psPointAtF D G).topFail12 ≤ 4/5` at every large `D`, uniformly in `G` in the middle range.
With `topFail12 = p₁ + p_ref + ε_run + p_fin` (BcoDim/PMain/TopDef.lean):

* `p_fin = (1.06 c_out + 0.006675)/0.46 ≤ 0.4602` at the table's constants (`c_out = 5.995/31`), `topPFin_le_of`;
* `ε_run ≤ N p_st + 1/80` (`epsRun_le_of`): Chebyshev's `N c_s/(K (C_v - v_max)²)`, Kolmogorov's
  `N c̄² K³ c_s (1 + 3c_s/K)/a_Y² ≤ 0.0112` and Markov's `N q/a_Y`, at `N ≤ 28 K`, `v_max ≤ 25`;
* `N p_st ≤ 1/10`: item 3's failure is `Λ_q²⁴/(12¹² D⁴)` (`item3Fail_eq`), `3 δ' = 3/D²`, and the noise event's
  `180/(B₀ b) + 20 B₀/b` with `b ≥ 2 M R² C₀ κ²/G² ≥ 300 D` gives at most `28/D + 2 D G²/κ² ≤ 28/D + 2 D^{-1/6}`;
* `p₁ = C_w/n₁ + G²/D⁴` with `n₁ ≥ D`, and `p_ref = e^{-J_ref/8} ≤ G²/D⁴`.

The constants of `D` absorbed (`FailAbs`): `100 C_w ≤ D`, `1000 Λ_q²⁴ ≤ D`, `100 ≤ D^{1/6}`.

Junk values: none; `n₁ ≥ D ≥ 1`, `K ≥ 1` and `C_v - v_max ≥ 5` under `Base` and `Absorb`.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

open BcoDim.Anchor BcoDim.PRun

namespace PSAtF

/-- `p_fin ≤ 0.4602` at the table's constants. -/
theorem topPFin_le_of {P : PRun.PSParams} (hcA : P.cA = 4) (hck : P.ck = 1) (hCrun : P.Crun = 27)
    (hx : P.x = 1 / 10) (hJub : P.Jub = 9 / 200) (hJxi0 : P.Jxi0 = 209 / 200) :
    (1.06 * P.cout + 0.006675) / 0.46 ≤ 4602 / 10000 := by
  simp only [PRun.PSParams.cout, hcA, hck, hCrun, hx, hJub, hJxi0]
  norm_num

/-- `ε_run ≤ N p_st + 1/80` at the table's constants, `K ≥ 1`, `N ≤ 27 K + 1`, `v_max ≤ 25`. -/
theorem epsRun_le_of {P : PRun.PSParams} (hcA : P.cA = 4) (hck : P.ck = 1) (hCrun : P.Crun = 27)
    (hx : P.x = 1 / 10) (haAb : P.aAb = 12) (hCv : P.Cv = 30) (hcs : P.cs = 1 / 10 ^ 11) (hK : 1 ≤ P.K)
    (hN : (P.N : ℝ) ≤ 27 * P.K + 1) (hvmax : P.vmax ≤ 25) :
    P.epsRun ≤ P.N * P.pst + 1 / 80 := by
  have hK0 : 0 < P.K := by linarith
  have hN28 : (P.N : ℝ) ≤ 28 * P.K := by linarith
  have hN0 : (0 : ℝ) ≤ P.N := Nat.cast_nonneg _
  have hdv : 5 ≤ P.dv := by unfold PRun.PSParams.dv; linarith
  have hcbar : P.cbar = 210 := by
    simp only [PRun.PSParams.cbar, PRun.PSParams.amax, hcA, hck, hCrun, haAb]; norm_num
  have hamax : P.amax = 32 := by simp only [PRun.PSParams.amax, hcA, hck, hCrun]; norm_num
  have haY : P.aY = P.K ^ 2 / 30 := by simp only [PRun.PSParams.aY, hx]; ring
  -- Chebyshev on the solve's abort
  have h1 : (P.N : ℝ) * P.pcheb ≤ 28 / 10 ^ 12 := by
    unfold PRun.PSParams.pcheb
    rw [hcs]
    have hdv2 : 25 ≤ P.dv ^ 2 := by nlinarith
    calc (P.N : ℝ) * (1 / 10 ^ 11 / (P.K * P.dv ^ 2)) ≤ 28 * P.K * (1 / 10 ^ 11 / (P.K * 25)) := by
          apply mul_le_mul hN28 _ (by positivity) (by positivity)
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact mul_le_mul_of_nonneg_left hdv2 hK0.le
      _ = 28 / 10 ^ 12 * (10 / 25) := by field_simp
      _ ≤ 28 / 10 ^ 12 := by norm_num
  -- Kolmogorov on the solve terms
  have h2 : (P.N : ℝ) * P.kolW / P.aY ^ 2 ≤ 112 / 10 ^ 4 := by
    unfold PRun.PSParams.kolW
    rw [haY, hcbar, hcs]
    have hfac : 1 + 3 * (1 / 10 ^ 11) / P.K ≤ 1 + 3 / 10 ^ 11 := by
      have : 3 * (1 / 10 ^ 11) / P.K ≤ 3 * (1 / 10 ^ 11) := div_le_self (by norm_num) hK
      linarith
    have e : (P.N : ℝ) * (210 ^ 2 * P.K ^ 3 * (1 / 10 ^ 11) * (1 + 3 * (1 / 10 ^ 11) / P.K)) / (P.K ^ 2 / 30) ^ 2 =
        (P.N / P.K) * (210 ^ 2 * 900 / 10 ^ 11) * (1 + 3 * (1 / 10 ^ 11) / P.K) := by
      field_simp
      ring
    rw [e]
    have hNK : (P.N : ℝ) / P.K ≤ 28 := by rw [div_le_iff₀ hK0]; linarith
    have hNK0 : (0 : ℝ) ≤ P.N / P.K := by positivity
    have hf0 : 0 ≤ 1 + 3 * (1 / 10 ^ 11) / P.K := by positivity
    calc (P.N / P.K) * (210 ^ 2 * 900 / 10 ^ 11) * (1 + 3 * (1 / 10 ^ 11) / P.K)
        ≤ 28 * (210 ^ 2 * 900 / 10 ^ 11) * (1 + 3 / 10 ^ 11) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hNK (by norm_num)) hfac hf0 (by norm_num)
      _ ≤ 112 / 10 ^ 4 := by norm_num
  -- Markov on the squares
  have h3 : (P.N : ℝ) * P.mrkQ / P.aY ≤ 1 / 10 ^ 6 := by
    unfold PRun.PSParams.mrkQ
    rw [haY, hamax, hcs]
    have e : (P.N : ℝ) * (3 / 4 * 32 * P.K * (1 / 10 ^ 11)) / (P.K ^ 2 / 30) =
        (P.N / P.K) * (3 / 4 * 32 * 30 / 10 ^ 11) := by
      field_simp
    rw [e]
    have hNK : (P.N : ℝ) / P.K ≤ 28 := by rw [div_le_iff₀ hK0]; linarith
    have hNK0 : (0 : ℝ) ≤ P.N / P.K := by positivity
    calc (P.N / P.K) * (3 / 4 * 32 * 30 / 10 ^ 11) ≤ 28 * (3 / 4 * 32 * 30 / 10 ^ 11) :=
          mul_le_mul_of_nonneg_right hNK (by norm_num)
      _ ≤ 1 / 10 ^ 6 := by norm_num
  unfold PRun.PSParams.epsRun
  have e : (P.N : ℝ) * (P.pst + P.pcheb) = P.N * P.pst + P.N * P.pcheb := by ring
  rw [e]
  have : (28 : ℝ) / 10 ^ 12 + 112 / 10 ^ 4 + 1 / 10 ^ 6 ≤ 1 / 80 := by norm_num
  linarith

/-- The constants of `D` that the failure absorbs. -/
structure FailAbs (D : ℕ) : Prop where
  Cw_le : 100 * Cw ≤ D
  Λq_le : 1000 * Λq ^ 24 ≤ D
  kap_ge : 100 ≤ kap D

theorem eventually12_failAbs : Eventually12 fun D _ => FailAbs D := by
  obtain ⟨D1, h1⟩ := Asymp.eventually_le_rpow (100 * Cw) (ε := 1) (by norm_num)
  obtain ⟨D2, h2⟩ := Asymp.eventually_le_rpow (1000 * Λq ^ 24) (ε := 1) (by norm_num)
  obtain ⟨D3, h3⟩ := Asymp.eventually_le_rpow 100 (ε := 1 / 6) (by norm_num)
  refine Eventually12.of_dim ⟨max D1 (max D2 D3), fun D hD => ?_⟩
  have a1 := h1 D (le_trans (le_max_left _ _) hD)
  have a2 := h2 D (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD)
  have a3 := h3 D (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD)
  rw [Real.rpow_one] at a1 a2
  exact ⟨a1, a2, a3⟩

variable {D : ℕ} {G : ℝ}

namespace Shares

variable (B : Base D G) (A : Absorb D G)
include B

/-- Link 1's horizon is at least `D`. -/
theorem n1_ge_D : (D : ℝ) ≤ n1 D G := by
  rw [n1_eq]
  refine le_trans ?_ (Nat.le_ceil _)
  have hD := B.D_pos
  have hh := B.h_pos
  have hh1 := B.h_le
  have hL1 : 1 ≤ L1 D G := by
    unfold L1
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith [B.D_ge]
  have hL8 : 1 ≤ L1 D G ^ 8 := one_le_pow₀ hL1
  have hC : (1 : ℝ) ≤ kStar.Chor := by rw [kStar_Chor]; norm_num
  have hh2 : (h D G / 2) ^ 2 ≤ 1 := by nlinarith
  have hD3 : (D : ℝ) ≤ (D : ℝ) ^ 3 := le_self_pow₀ B.one_le_D (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  have e : log (2 * D / (h D G / 2)) = L1 D G := rfl
  rw [e]
  have a1 : (D : ℝ) ^ 3 ≤ kStar.Chor * (D : ℝ) ^ 3 := le_mul_of_one_le_left (by positivity) hC
  have a2 : kStar.Chor * (D : ℝ) ^ 3 ≤ kStar.Chor * (D : ℝ) ^ 3 * L1 D G ^ 8 :=
    le_mul_of_one_le_right (by positivity) hL8
  have a3 := mul_le_mul_of_nonneg_left hh2 hD.le
  linarith

/-- Link 1's failure: `p₁ ≤ C_w/D + 1/D⁴`. -/
theorem topP1_le : (psPointAtF D G).topP1 ≤ Cw / D + 1 / (D : ℝ) ^ 4 := by
  have hD := B.D_pos
  have hG := B.G_pos
  have hG1 := B.G_le_one
  have hn := n1_ge_D B
  show Cw / (n1 D G : ℝ) + G ^ 2 / (D : ℝ) ^ 4 ≤ _
  have h1 : Cw / (n1 D G : ℝ) ≤ Cw / D := div_le_div_of_nonneg_left Cw_nonneg hD hn
  have h2 : G ^ 2 / (D : ℝ) ^ 4 ≤ 1 / (D : ℝ) ^ 4 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  linarith

/-- The reference value's failure: `p_ref ≤ G²/D⁴ ≤ 1/D⁴`. -/
theorem topPRef_le : (psPointAtF D G).topPRef ≤ 1 / (D : ℝ) ^ 4 := by
  have hD := B.D_pos
  have hG := B.G_pos
  have hG1 := B.G_le_one
  show exp (-((⌈8 * log ((D : ℝ) ^ 4 / G ^ 2)⌉₊ : ℕ) : ℝ) / 8) ≤ _
  have hX : 0 < (D : ℝ) ^ 4 / G ^ 2 := by positivity
  have hJ := Nat.le_ceil (8 * log ((D : ℝ) ^ 4 / G ^ 2))
  have h1 : exp (-((⌈8 * log ((D : ℝ) ^ 4 / G ^ 2)⌉₊ : ℕ) : ℝ) / 8) ≤ exp (-log ((D : ℝ) ^ 4 / G ^ 2)) :=
    Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_neg, Real.exp_log hX, inv_div] at h1
  refine h1.trans ?_
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- Item 3's failure at the point: `Λ_q²⁴/(12 κ²)¹²`. -/
theorem item3Fail_eq : (stage D G).item3Fail = (Λq ^ 2 / (12 * kap D ^ 2)) ^ 12 := by
  have hD := B.D_pos
  have hG := B.G_pos
  have hκ := B.kap_pos
  have hR := Scales.R_pos B
  have hD1 := Scales.D1_pos B
  have hcR := (Base.cR_pos (D := D) (G := G))
  have hC0 := B.C0_pos
  have hκo := stage_κ D G
  have hm3 : (stage D G).m3 ^ 2 = 150 * R D G ^ 2 / (C0 D G * kap D ^ 2 * D) := by
    show √(75 * √2 ^ 2 * (G / (C0 D G * (stage D G).κ ^ 2 * D)) * (R D G ^ 2 / G)) ^ 2 = _
    rw [hκo, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
    field_simp
    ring
  have hb3 : (stage D G).b3 = 30 * (√2 / cR D G) := by
    show 30 * (stage D G).b4 = _
    rw [b4_eq B]
  have hsq : (cR D G * D1 D G) ^ 2 = C0 D G * D * R D G ^ 2 := by
    rw [← sqrtC0D_mul_R B, mul_pow, Real.sq_sqrt (Scales.C0D_pos B).le]
  show ((stage D G).Λq * (stage D G).m3 / ((stage D G).b3 * ((stage D G).γ * G / D1 D G))) ^ 24 = _
  rw [show (24 : ℕ) = 2 * 12 from rfl, pow_mul]
  congr 1
  rw [div_pow, mul_pow, hm3, hb3, stage_γ]
  show Λq ^ 2 * (150 * R D G ^ 2 / (C0 D G * kap D ^ 2 * D)) / (30 * (√2 / cR D G) * (R D G ^ 2 / G * G / D1 D G)) ^ 2 =
    Λq ^ 2 / (12 * kap D ^ 2)
  have e2 : (30 * (√2 / cR D G) * (R D G ^ 2 / G * G / D1 D G)) ^ 2 =
      1800 * R D G ^ 4 / (cR D G * D1 D G) ^ 2 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring
  rw [e2, hsq]
  field_simp
  ring

/-- The burn-in steps: `b ≥ 2 M R² C₀ κ²/G²`. -/
theorem burn_ge : 2 * (M D G : ℝ) * R D G ^ 2 * C0 D G * kap D ^ 2 / G ^ 2 ≤ ((stage D G).burn : ℝ) := by
  have hD := B.D_pos
  have hG := B.G_pos
  have hκ := B.kap_pos
  have hC0 := B.C0_pos
  have hT : (stage D G).T = R D G ^ 2 * C0 D G * kap D ^ 2 * D / G ^ 2 := by
    show R D G ^ 2 / G / (G / (C0 D G * (stage D G).κ ^ 2 * D)) = _
    rw [stage_κ]
    field_simp
  show 2 * (M D G : ℝ) * R D G ^ 2 * C0 D G * kap D ^ 2 / G ^ 2 ≤ ((M D G * ⌈2 * (stage D G).T / D⌉₊ : ℕ) : ℝ)
  push_cast
  have hc := Nat.le_ceil (2 * (stage D G).T / D)
  have e : 2 * (stage D G).T / D = 2 * R D G ^ 2 * C0 D G * kap D ^ 2 / G ^ 2 := by
    rw [hT]
    field_simp
  rw [e] at hc
  rw [e]
  have hM : (0 : ℝ) ≤ M D G := Nat.cast_nonneg _
  calc 2 * (M D G : ℝ) * R D G ^ 2 * C0 D G * kap D ^ 2 / G ^ 2 = (M D G : ℝ) * (2 * R D G ^ 2 * C0 D G * kap D ^ 2 / G ^ 2) := by
        ring
    _ ≤ (M D G : ℝ) * (⌈2 * R D G ^ 2 * C0 D G * kap D ^ 2 / G ^ 2⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hc hM

include A

/-- **The stages' failures along the run**: `N p_st ≤ 1/10`. -/
theorem N_pst_le (F : FailAbs D) : ((count D G).N : ℝ) * (stage D G).pst ≤ 1 / 10 := by
  have hD := B.D_pos
  have hD6 := B.D_ge
  have hG := B.G_pos
  have hG1 := B.G_le_one
  have hκ := B.kap_pos
  have hκ1 := B.kap_ge_one
  have hC0 := B.C0_pos
  have hR := Scales.R_pos B
  have hK := one_le_K B A
  have hKD := Scales.K_le_D B A
  have hN : ((count D G).N : ℝ) ≤ 28 * D := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 27 * (K D G : ℝ))).le
    show ((⌈27 * (K D G : ℝ)⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have hN0 : (0 : ℝ) ≤ (count D G).N := Nat.cast_nonneg _
  have hM := M_ge150 B
  have hRC : (D : ℝ) ≤ R D G ^ 2 * C0 D G := by
    have h := Scales.R_sq_ge B
    rwa [div_le_iff₀ hC0] at h
  -- item 3
  have hi3 : (stage D G).item3Fail ≤ Λq ^ 24 / (D : ℝ) ^ 4 := by
    rw [item3Fail_eq B]
    have hk24 : (kap D ^ 2) ^ 12 = (D : ℝ) ^ 4 := by
      unfold kap
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hD.le]
      norm_num
    rw [div_pow, mul_pow, hk24, ← pow_mul]
    have hq0 : 0 ≤ Λq ^ 24 := by positivity
    apply div_le_div_of_nonneg_left hq0 (by positivity)
    have : (1 : ℝ) ≤ 12 ^ 12 := by norm_num
    nlinarith [pow_pos hD 4]
  have hi3' : ((count D G).N : ℝ) * (stage D G).item3Fail ≤ 28 / 1000 := by
    have hq := F.Λq_le
    calc ((count D G).N : ℝ) * (stage D G).item3Fail ≤ 28 * D * (Λq ^ 24 / (D : ℝ) ^ 4) :=
          mul_le_mul hN hi3 (by rw [item3Fail_eq B]; positivity) (by positivity)
      _ = 28 * (Λq ^ 24 / (D : ℝ) ^ 3) := by field_simp
      _ ≤ 28 * (1 / 1000) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (D : ℝ) ≤ (D : ℝ) ^ 3 := le_self_pow₀ B.one_le_D (by norm_num)
          nlinarith
      _ = 28 / 1000 := by norm_num
  -- the confidence of item 6
  have hδ : ((count D G).N : ℝ) * (3 * ((D : ℝ) ^ 2)⁻¹) ≤ 1 / 1000 := by
    calc ((count D G).N : ℝ) * (3 * ((D : ℝ) ^ 2)⁻¹) ≤ 28 * D * (3 * ((D : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
      _ = 84 / D := by field_simp; ring
      _ ≤ 1 / 1000 := by rw [div_le_div_iff₀ hD (by norm_num)]; linarith
  -- the noise event
  have hb := burn_ge B
  have hb300 : 300 * (D : ℝ) ≤ (stage D G).burn := by
    refine le_trans ?_ hb
    rw [le_div_iff₀ (by positivity)]
    have h1 : 1 ≤ kap D ^ 2 := one_le_pow₀ hκ1
    have h2 : G ^ 2 ≤ 1 := by nlinarith
    have h3 : 300 * (D : ℝ) ≤ 2 * (M D G : ℝ) * (R D G ^ 2 * C0 D G) := by nlinarith
    have h4 : 0 ≤ 2 * (M D G : ℝ) * (R D G ^ 2 * C0 D G) := by positivity
    nlinarith
  have hbpos : (0 : ℝ) < (stage D G).burn := by linarith
  have hGk : (D : ℝ) * G ^ 2 / kap D ^ 2 ≤ 1 / 100 := by
    -- `D G²/κ² ≤ D^{-1/6} = 1/κ ≤ 1/100`
    have hG2 : G ^ 2 ≤ ((D : ℝ) ^ (-(5 / 12 : ℝ))) ^ 2 := pow_le_pow_left₀ hG.le B.G_le 2
    have ea : ((D : ℝ) ^ (-(5 / 12 : ℝ))) ^ 2 = (D : ℝ) ^ (-(5 / 6 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]
      norm_num
    have eb : kap D ^ 2 = (D : ℝ) ^ (1 / 3 : ℝ) := by
      unfold kap
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]
      norm_num
    have ec : (D : ℝ) * (D : ℝ) ^ (-(5 / 6 : ℝ)) = (D : ℝ) ^ (1 / 6 : ℝ) := by
      calc (D : ℝ) * (D : ℝ) ^ (-(5 / 6 : ℝ)) = (D : ℝ) ^ (1 : ℝ) * (D : ℝ) ^ (-(5 / 6 : ℝ)) := by
            rw [Real.rpow_one]
        _ = (D : ℝ) ^ (1 + -(5 / 6 : ℝ)) := by rw [← Real.rpow_add hD]
        _ = (D : ℝ) ^ (1 / 6 : ℝ) := by norm_num
    have ed : (D : ℝ) ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 6 : ℝ) = (D : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hD]
      norm_num
    have e : (D : ℝ) * ((D : ℝ) ^ (-(5 / 12 : ℝ))) ^ 2 / kap D ^ 2 = 1 / kap D := by
      rw [ea, eb, ec]
      unfold kap
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ed]
    have h1 : (D : ℝ) * G ^ 2 / kap D ^ 2 ≤ (D : ℝ) * ((D : ℝ) ^ (-(5 / 12 : ℝ))) ^ 2 / kap D ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hG2 hD.le
    rw [e] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ hκ (by norm_num)]
    linarith [F.kap_ge]
  have hnoise : ((count D G).N : ℝ) * (stage D G).noiseFail ≤ 1 / 20 := by
    show ((count D G).N : ℝ) * (180 / ((D : ℝ) * (stage D G).burn) + 20 * (D : ℝ) / (stage D G).burn) ≤ _
    have ha : 180 / ((D : ℝ) * (stage D G).burn) ≤ 180 / ((D : ℝ) * (300 * D)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hb300 hD.le)
    have hb' : 20 * (D : ℝ) / (stage D G).burn ≤ 10 * G ^ 2 / (M D G * kap D ^ 2) := by
      rw [div_le_div_iff₀ hbpos (by positivity)]
      have h := hb
      rw [div_le_iff₀ (by positivity)] at h
      have hMk : 0 ≤ 2 * (M D G : ℝ) * kap D ^ 2 := by positivity
      have h5 := mul_le_mul_of_nonneg_left hRC hMk
      nlinarith
    have hK2 : ((count D G).N : ℝ) ≤ 28 * K D G := by
      have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 27 * (K D G : ℝ))).le
      show ((⌈27 * (K D G : ℝ)⌉₊ : ℕ) : ℝ) ≤ _
      linarith
    have hX1 : ((count D G).N : ℝ) * (180 / ((D : ℝ) * (300 * D))) ≤ 1 / 100 := by
      calc ((count D G).N : ℝ) * (180 / ((D : ℝ) * (300 * D))) ≤ 28 * D * (180 / ((D : ℝ) * (300 * D))) :=
            mul_le_mul_of_nonneg_right hN (by positivity)
        _ = 84 / 5 / D := by field_simp; ring
        _ ≤ 1 / 100 := by rw [div_le_div_iff₀ hD (by norm_num)]; linarith
    have hX2 : ((count D G).N : ℝ) * (10 * G ^ 2 / (M D G * kap D ^ 2)) ≤ 1 / 50 := by
      calc ((count D G).N : ℝ) * (10 * G ^ 2 / (M D G * kap D ^ 2)) ≤ 28 * D * (10 * G ^ 2 / (150 * kap D ^ 2)) := by
            apply mul_le_mul hN _ (by positivity) (by positivity)
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hM (by positivity)
        _ = 28 / 15 * ((D : ℝ) * G ^ 2 / kap D ^ 2) := by field_simp; ring
        _ ≤ 28 / 15 * (1 / 100) := mul_le_mul_of_nonneg_left hGk (by norm_num)
        _ ≤ 1 / 50 := by norm_num
    have e : ((count D G).N : ℝ) * (180 / ((D : ℝ) * (stage D G).burn) + 20 * (D : ℝ) / (stage D G).burn) =
        ((count D G).N : ℝ) * (180 / ((D : ℝ) * (stage D G).burn)) +
          ((count D G).N : ℝ) * (20 * (D : ℝ) / (stage D G).burn) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left ha hN0
    have := mul_le_mul_of_nonneg_left hb' hN0
    linarith
  show ((count D G).N : ℝ) * ((stage D G).item3Fail + 3 * ((D : ℝ) ^ 2)⁻¹ + (stage D G).noiseFail) ≤ 1 / 10
  have e : ((count D G).N : ℝ) * ((stage D G).item3Fail + 3 * ((D : ℝ) ^ 2)⁻¹ + (stage D G).noiseFail) =
      ((count D G).N : ℝ) * (stage D G).item3Fail + ((count D G).N : ℝ) * (3 * ((D : ℝ) ^ 2)⁻¹) +
        ((count D G).N : ℝ) * (stage D G).noiseFail := by ring
  rw [e]
  linarith

/-- **The field stages' failures along the run**: `N p^F_st ≤ 1/10`, item 3's `Λ_q²⁴/(12¹² D⁴)` and `7δ' = 7/D²`. -/
theorem N_pstF_le (F : FailAbs D) : ((count D G).N : ℝ) * (stage D G).pstF ≤ 1 / 10 := by
  have hD := B.D_pos
  have hD6 := B.D_ge
  have hK := one_le_K B A
  have hKD := Scales.K_le_D B A
  have hN : ((count D G).N : ℝ) ≤ 28 * D := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 27 * (K D G : ℝ))).le
    show ((⌈27 * (K D G : ℝ)⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have hN0 : (0 : ℝ) ≤ (count D G).N := Nat.cast_nonneg _
  have hi3 : (stage D G).item3Fail ≤ Λq ^ 24 / (D : ℝ) ^ 4 := by
    rw [item3Fail_eq B]
    have hk24 : (kap D ^ 2) ^ 12 = (D : ℝ) ^ 4 := by
      unfold kap
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hD.le]
      norm_num
    rw [div_pow, mul_pow, hk24, ← pow_mul]
    have hq0 : 0 ≤ Λq ^ 24 := by positivity
    apply div_le_div_of_nonneg_left hq0 (by positivity)
    have : (1 : ℝ) ≤ 12 ^ 12 := by norm_num
    nlinarith [pow_pos hD 4]
  have hi3' : ((count D G).N : ℝ) * (stage D G).item3Fail ≤ 28 / 1000 := by
    have hq := F.Λq_le
    calc ((count D G).N : ℝ) * (stage D G).item3Fail ≤ 28 * D * (Λq ^ 24 / (D : ℝ) ^ 4) :=
          mul_le_mul hN hi3 (by rw [item3Fail_eq B]; positivity) (by positivity)
      _ = 28 * (Λq ^ 24 / (D : ℝ) ^ 3) := by field_simp
      _ ≤ 28 * (1 / 1000) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (D : ℝ) ≤ (D : ℝ) ^ 3 := le_self_pow₀ B.one_le_D (by norm_num)
          nlinarith
      _ = 28 / 1000 := by norm_num
  have hδ : ((count D G).N : ℝ) * (7 * ((D : ℝ) ^ 2)⁻¹) ≤ 1 / 1000 := by
    calc ((count D G).N : ℝ) * (7 * ((D : ℝ) ^ 2)⁻¹) ≤ 28 * D * (7 * ((D : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
      _ = 196 / D := by field_simp; ring
      _ ≤ 1 / 1000 := by rw [div_le_div_iff₀ hD (by norm_num)]; linarith
  show ((count D G).N : ℝ) * ((stage D G).item3Fail + 7 * ((D : ℝ) ^ 2)⁻¹) ≤ 1 / 10
  have e : ((count D G).N : ℝ) * ((stage D G).item3Fail + 7 * ((D : ℝ) ^ 2)⁻¹) =
      ((count D G).N : ℝ) * (stage D G).item3Fail + ((count D G).N : ℝ) * (7 * ((D : ℝ) ^ 2)⁻¹) := by ring
  rw [e]
  linarith

/-- The count fails along the run with probability at most `1/10`: `N max(p_st, p^F_st) ≤ 1/10`. -/
theorem N_pstmax_le (F : FailAbs D) : ((count D G).N : ℝ) * (count D G).pst ≤ 1 / 10 := by
  show ((count D G).N : ℝ) * max (stage D G).pst (stage D G).pstF ≤ 1 / 10
  rcases le_total (stage D G).pst (stage D G).pstF with h | h
  · rw [max_eq_right h]
    exact N_pstF_le B A F
  · rw [max_eq_left h]
    exact N_pst_le B A F

/-- **The failure of the run at the point**, under `Base`, `Absorb` and `FailAbs`. -/
theorem fail_le (F : FailAbs D) : (psPointAtF D G).topFail12 ≤ 4 / 5 := by
  have hD := B.D_pos
  have hD6 := B.D_ge
  have hK := one_le_K B A
  have h1 := topP1_le B
  have h2 := topPRef_le B
  have h3 := epsRun_le_of (P := count D G) rfl rfl rfl rfl rfl rfl rfl hK
    (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 27 * (K D G : ℝ))).le (vmax_le hK)
  have h4 := topPFin_le_of (P := count D G) rfl rfl rfl rfl rfl rfl
  have h5 := N_pstmax_le B A F
  have hCw : Cw / D ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hD (by norm_num)]
    linarith [F.Cw_le]
  have hD4 : 1 / (D : ℝ) ^ 4 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ D := by linarith
    have : (D : ℝ) ≤ (D : ℝ) ^ 4 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1) (by linarith : (1:ℝ) ≤ D) 3]
    linarith
  show (psPointAtF D G).topP1 + (psPointAtF D G).topPRef + (count D G).epsRun +
    (1.06 * (count D G).cout + 0.006675) / 0.46 ≤ 4 / 5
  linarith

end Shares

end PSAtF

/-- **The failure of the run by route PS is at most `4/5`** at every large `D`, uniformly in `G` in the range. -/
theorem eventually12_failF : Eventually12 fun D G => (psPointAtF D G).topFail12 ≤ 4 / 5 :=
  ((PSAtF.eventually12_base.and PSAtF.eventually12_absorb).and PSAtF.eventually12_failAbs).mono
    fun _ _ h => PSAtF.Shares.fail_le h.1.1 h.1.2 h.2

end BcoDim.PMain
