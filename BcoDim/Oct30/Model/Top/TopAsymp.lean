/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Top.Stage
public import BcoDim.Oct30.Model.Top.TopSmall
public import BcoDim.Oct30.Model.Top.TopBillA

@[expose] public section

/-!
# The facts of large `D` of the top octave

`TopAsympAt` (Model/Top/TopBill.lean) for `D` beyond an explicit threshold on the range
`exp(-D^{c₁}) ≤ G < D^{-7/15}`, `c₁ ≤ 1/(200(a+3))`, with `s = 2a + c + 12`: the small quantities come from
Model/Top/TopSmall.lean, the bill from the bounds of its pieces (Model/Top/TopBillA.lean and the bounds of the octave,
taken here as hypotheses `bO`, `bM`). Each phase off its good event bills at most `2` per play over the rest of the
run, `X ≤ N_r + n₂ + M_b` plays, with probability at most `K G D^{4/15}/D³`; since `G² X ≲ D^{28/5}` polylog, this
is `D^{43/15}` polylog.
-/

open Real

namespace BcoDim.Oct30.TopOct

open BcoDim.Oct30.Anchor BcoDim.Oct30.Count

variable {k : LGConst} {C : ℝ} {a : ℕ} {Co Cb : ℝ} {cF : ℕ}

lemma off_le {G Y X p q : ℝ} (hG : 0 ≤ G) (hY : 0 ≤ Y) (hYX : Y ≤ X) (hp : 0 ≤ p) (hpq : p ≤ q) :
    G * Y * 2 * p ≤ G * X * 2 * q := by
  have hX : 0 ≤ X := hY.trans hYX
  have h1 : G * Y * 2 ≤ G * X * 2 := by nlinarith
  calc G * Y * 2 * p ≤ G * X * 2 * p := mul_le_mul_of_nonneg_right h1 hp
    _ ≤ G * X * 2 * q := mul_le_mul_of_nonneg_left hpq (by positivity)

/-- **The bill of the exit times `G`** from the bounds of its pieces. -/
lemma bill_exit_le {D : ℕ} {G : ℝ} (hD : 2 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) {s : ℕ} (hs : 12 ≤ s)
    {KL KV KF KO Kp KN KM KE : ℝ} (hKp : 0 ≤ Kp)
    (bL : G * topBL k C D G ≤ KL * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ 10)
    (bV : G * topBV D G ≤ KV * log (2 * D / G))
    (bF : G * topBF k C D G ≤ KF * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ 10)
    (bO : G * topBO k C a Co cF D G ≤ KO * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ s)
    (bpL : topPL k C D G ≤ Kp * G * (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3)
    (bpF : topPF k C D G ≤ Kp * G * (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3)
    (bδ : topDelta D G ≤ Kp * G * (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3)
    (bN : G ^ 2 * ((topNr D G : ℝ) + topF2b k C D G) ≤ KN * (D : ℝ) ^ 3 * log (2 * D / G) ^ 8)
    (bM : G ^ 2 * topMb k C a Cb cF D G ≤ KM * (D : ℝ) ^ (28 / 5 : ℝ) * log (2 * D / G) ^ s)
    (bE : (exitM G : ℝ) ≤ KE * log (2 * D / G)) :
    G * topExitR k C a Co Cb cF D G ≤
      20 * (|KL| + |KV| + |KF| + |KO| + 3 * (2 * Kp * (|KN| + |KM|)) + 200000 * |KE|) *
        (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ s := by
  have hD1 : 1 ≤ D := by omega
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hD0 : (0 : ℝ) < D := by linarith
  have hℓ : 1 ≤ log (2 * D / G) := one_le_ell hD hG hG1
  set ℓ := log (2 * D / G) with hℓdef
  set P := (D : ℝ) ^ (44 / 15 : ℝ) with hPdef
  have hP : 1 ≤ P := Real.one_le_rpow hDr (by norm_num)
  have hP0 : 0 ≤ P := by linarith
  set Ls := ℓ ^ s with hLsdef
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hLs1 : 1 ≤ Ls := one_le_pow₀ hℓ
  have hLs0 : 0 ≤ Ls := by linarith
  have hl10 : ℓ ^ 10 ≤ Ls := pow_le_pow_right₀ hℓ (by omega)
  have hl8 : ℓ ^ 8 ≤ Ls := pow_le_pow_right₀ hℓ (by omega)
  have hl1 : ℓ ≤ Ls := by
    have := pow_le_pow_right₀ hℓ (show 1 ≤ s by omega)
    rwa [pow_one] at this
  have hlP : ℓ ≤ P * Ls := hl1.trans (le_mul_of_one_le_left hLs0 hP)
  have absK : ∀ K x : ℝ, 0 ≤ x → x ≤ Ls → K * P * x ≤ |K| * P * Ls := fun K x hx0 hx =>
    calc K * P * x ≤ |K| * P * x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) hP0) hx0
      _ ≤ |K| * P * Ls := mul_le_mul_of_nonneg_left hx (by positivity)
  have absl : ∀ K : ℝ, K * ℓ ≤ |K| * P * Ls := fun K =>
    calc K * ℓ ≤ |K| * ℓ := mul_le_mul_of_nonneg_right (le_abs_self K) hℓ0
      _ ≤ |K| * (P * Ls) := mul_le_mul_of_nonneg_left hlP (abs_nonneg K)
      _ = |K| * P * Ls := by ring
  have tL : G * topBL k C D G ≤ |KL| * P * Ls := bL.trans (absK KL _ (by positivity) hl10)
  have tF : G * topBF k C D G ≤ |KF| * P * Ls := bF.trans (absK KF _ (by positivity) hl10)
  have tO : G * topBO k C a Co cF D G ≤ |KO| * P * Ls := bO.trans (absK KO _ hLs0 le_rfl)
  have tV : G * topBV D G ≤ |KV| * P * Ls := bV.trans (absl KV)
  have tE : (exitM G : ℝ) ≤ |KE| * P * Ls := bE.trans (absl KE)
  -- the plays of the rest of the run times `G²`
  have hF20 := topF2b_nonneg (k := k) (C := C) (D := D) (G := G)
  have hMb0 := topMb_nonneg (k := k) (C := C) (a := a) (Cb := Cb) (cF := cF) hD1 hG hG1
  have hNr0 : (0 : ℝ) ≤ topNr D G := Nat.cast_nonneg _
  have hX1 : G ^ 2 * ((topNr D G : ℝ) + (topF2b k C D G + topMb k C a Cb cF D G)) ≤
      (|KN| + |KM|) * (D : ℝ) ^ (28 / 5 : ℝ) * Ls := by
    have h3 : (D : ℝ) ^ 3 ≤ (D : ℝ) ^ (28 / 5 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hDr (by norm_num)
    have hN' : KN * (D : ℝ) ^ 3 * ℓ ^ 8 ≤ |KN| * (D : ℝ) ^ (28 / 5 : ℝ) * Ls :=
      calc KN * (D : ℝ) ^ 3 * ℓ ^ 8 ≤ |KN| * (D : ℝ) ^ 3 * ℓ ^ 8 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self KN) (by positivity)) (by positivity)
        _ ≤ |KN| * (D : ℝ) ^ (28 / 5 : ℝ) * Ls :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 (abs_nonneg KN)) hl8 (by positivity) (by positivity)
    have hM' : KM * (D : ℝ) ^ (28 / 5 : ℝ) * Ls ≤ |KM| * (D : ℝ) ^ (28 / 5 : ℝ) * Ls :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self KM) (by positivity)) hLs0
    have e : G ^ 2 * ((topNr D G : ℝ) + (topF2b k C D G + topMb k C a Cb cF D G)) =
        G ^ 2 * ((topNr D G : ℝ) + topF2b k C D G) + G ^ 2 * topMb k C a Cb cF D G := by ring
    have e2 : (|KN| + |KM|) * (D : ℝ) ^ (28 / 5 : ℝ) * Ls =
        |KN| * (D : ℝ) ^ (28 / 5 : ℝ) * Ls + |KM| * (D : ℝ) ^ (28 / 5 : ℝ) * Ls := by ring
    rw [e, e2]
    linarith [bN.trans hN', bM.trans hM']
  have hpow : (D : ℝ) ^ (28 / 5 : ℝ) * (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3 = (D : ℝ) ^ (43 / 15 : ℝ) := by
    rw [← Real.rpow_add hD0, ← Real.rpow_natCast, ← Real.rpow_sub hD0]
    norm_num
  have h43 : (D : ℝ) ^ (43 / 15 : ℝ) ≤ P := Real.rpow_le_rpow_of_exponent_le hDr (by norm_num)
  have hT : G * ((topNr D G : ℝ) + (topF2b k C D G + topMb k C a Cb cF D G)) * 2 *
      (Kp * G * (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3) ≤ 2 * Kp * (|KN| + |KM|) * P * Ls := by
    have hE0 : 0 ≤ (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3 := by positivity
    have hW0 : 0 ≤ 2 * Kp * (|KN| + |KM|) * Ls := by positivity
    calc G * ((topNr D G : ℝ) + (topF2b k C D G + topMb k C a Cb cF D G)) * 2 *
          (Kp * G * (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3)
        = 2 * Kp * (G ^ 2 * ((topNr D G : ℝ) + (topF2b k C D G + topMb k C a Cb cF D G))) *
            ((D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3) := by ring
      _ ≤ 2 * Kp * ((|KN| + |KM|) * (D : ℝ) ^ (28 / 5 : ℝ) * Ls) * ((D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX1 (by positivity)) hE0
      _ = 2 * Kp * (|KN| + |KM|) * Ls * ((D : ℝ) ^ (28 / 5 : ℝ) * (D : ℝ) ^ (4 / 15 : ℝ) / (D : ℝ) ^ 3) := by
          ring
      _ = 2 * Kp * (|KN| + |KM|) * Ls * (D : ℝ) ^ (43 / 15 : ℝ) := by rw [hpow]
      _ ≤ 2 * Kp * (|KN| + |KM|) * Ls * P := mul_le_mul_of_nonneg_left h43 hW0
      _ = 2 * Kp * (|KN| + |KM|) * P * Ls := by ring
  -- the three phases off their good events
  have hδ0 := (topDelta_pos hD1 hG).le
  have hPL0 := topPL_nonneg (k := k) (C := C) hD1 hG
  have hPF0 := topPF_nonneg (k := k) (C := C) hD1 hG
  have tA := (off_le hG.le (by positivity) le_rfl hPL0 bpL).trans hT
  have tB := (off_le hG.le (by positivity)
    (show topF2b k C D G + topMb k C a Cb cF D G ≤
      (topNr D G : ℝ) + (topF2b k C D G + topMb k C a Cb cF D G) by linarith) hδ0 bδ).trans hT
  have tC := (off_le hG.le hMb0
    (show topMb k C a Cb cF D G ≤ (topNr D G : ℝ) + (topF2b k C D G + topMb k C a Cb cF D G) by linarith)
    hPF0 bpF).trans hT
  have eG : G * (200000 * (exitM G : ℝ) / G) = 200000 * (exitM G : ℝ) := by field_simp
  have eE : G * topExitR k C a Co Cb cF D G = 20 * (G * topBL k C D G +
      G * ((topNr D G : ℝ) + (topF2b k C D G + topMb k C a Cb cF D G)) * 2 * topPL k C D G + G * topBV D G +
      G * (topF2b k C D G + topMb k C a Cb cF D G) * 2 * topDelta D G + G * topBF k C D G +
      G * topMb k C a Cb cF D G * 2 * topPF k C D G + G * topBO k C a Co cF D G +
      G * (200000 * (exitM G : ℝ) / G)) := by
    unfold topExitR topRunR
    ring
  rw [eE, eG]
  have e3 : 20 * (|KL| + |KV| + |KF| + |KO| + 3 * (2 * Kp * (|KN| + |KM|)) + 200000 * |KE|) * P * Ls =
      20 * (|KL| * P * Ls + |KV| * P * Ls + |KF| * P * Ls + |KO| * P * Ls + 3 * (2 * Kp * (|KN| + |KM|) * P * Ls) +
        200000 * (|KE| * P * Ls)) := by ring
  rw [e3]
  linarith

/-- **The facts of large `D`**: given the bounds `bO` on the bill and `bM` on the length of the octave, `TopAsympAt`
holds with `s = 2a + c + 12` for `D` beyond an explicit threshold. -/
theorem exists_topAsymp (hk : k.Valid) (hH : k.HorizonOK) {c1 : ℝ} (hc1 : 0 < c1)
    (hc1a : c1 ≤ 1 / (200 * (a + 3))) {KO KM : ℝ}
    (bO : ∀ D : ℕ, 2 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → G < (D : ℝ) ^ (-(7 / 15 : ℝ)) →
      topR0 k C a D G ≤ topD1 k D G → ((topP k C a D G).Ntot + 3) * topDelta D G ≤ 1 →
      (topD1 k D G / topR0 k C a D G) ^ 2 * ((topP k C a D G).Ntot * topDelta D G) ≤ 1 →
      G * topBO k C a Co cF D G ≤ KO * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ (2 * a + cF + 12))
    (bM : ∀ D : ℕ, 2 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → G < (D : ℝ) ^ (-(7 / 15 : ℝ)) →
      G ^ 2 * topMb k C a Cb cF D G ≤ KM * (D : ℝ) ^ (28 / 5 : ℝ) * log (2 * D / G) ^ (2 * a + cF + 12)) :
    ∃ (D0 : ℕ) (CS : ℝ), ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → exp (-(D : ℝ) ^ c1) ≤ G →
      G < (D : ℝ) ^ (-(7 / 15 : ℝ)) → TopAsympAt k C a Co Cb cF CS (2 * a + cF + 12) D G := by
  have hc1' : c1 ≤ 1 / 100 := by
    refine hc1a.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith
  obtain ⟨E1, e1⟩ := eventually_h2_le
  obtain ⟨E2, e2⟩ := eventually_rho1 hk hc1 hc1'
  obtain ⟨E3, e3⟩ := eventually_rho2 hk hc1 hc1'
  obtain ⟨E4, e4⟩ := eventually_regime (C := C) (a := a) hk hH hc1 hc1a
  obtain ⟨E5, e5⟩ := eventually_ntot (C := C) (a := a) hk hH hc1 hc1a
  obtain ⟨E6, e6⟩ := eventually_fail (C := C) (a := a) hk hH hc1 hc1a
  obtain ⟨KL, bL⟩ := bill_BL (k := k) (C := C) hH
  obtain ⟨KV, bV⟩ := bill_BV
  obtain ⟨KF, bF⟩ := bill_BF (k := k) (C := C) hH
  obtain ⟨Kp, hKp, bp⟩ := bill_p (k := k) (C := C) hH
  obtain ⟨KN, bN⟩ := bill_Nr_F2b (k := k) (C := C) hH
  obtain ⟨KE, bE⟩ := exitM_le_ell
  refine ⟨max (max (max E1 E2) (max E3 E4)) (max (max E5 E6) 13),
    20 * (|KL| + |KV| + |KF| + |KO| + 3 * (2 * Kp * (|KN| + |KM|)) + 200000 * |KE|),
    fun D hD G hG hG1 hexp hGD => ?_⟩
  simp only [max_le_iff] at hD
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h13⟩ := hD
  have hD2 : 2 ≤ D := by omega
  have hreg := e4 D h4 G hG hG1 hexp hGD
  obtain ⟨hn1, hn2⟩ := e5 D h5 G hG hG1 hexp hGD
  have hδlt : topDelta D G < 1 := by
    unfold topDelta
    have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD2
    have h6' : (1 : ℝ) < (D : ℝ) ^ 6 := one_lt_pow₀ (by linarith) (by norm_num)
    rw [div_lt_one (by linarith)]
    linarith
  obtain ⟨bpL, bpF, bδ⟩ := bp D hD2 G hG hG1 hGD
  exact
    { D_ge := h13
      delta_lt := hδlt
      h2_le := e1 D h1 G hG hGD
      rho1 := e2 D h2 G hG hG1 hexp hGD
      rho2 := e3 D h3 G hG hG1 hexp hGD
      regime := hreg
      fail := e6 D h6 G hG hG1 hexp hGD
      bill := bill_exit_le hD2 hG hG1 (by omega) hKp (bL D hD2 G hG hG1 hGD) (bV D hD2 G hG hG1 hGD)
        (bF D hD2 G hG hG1 hGD) (bO D hD2 G hG hG1 hGD hreg.R_le_D (by linarith) hn2) bpL bpF bδ
        (bN D hD2 G hG hG1 hGD) (bM D hD2 G hG hG1 hGD) (bE D hD2 G hG hG1) }

end BcoDim.Oct30.TopOct
