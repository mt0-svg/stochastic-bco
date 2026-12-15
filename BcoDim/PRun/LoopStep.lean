/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.LoopInv
public import BcoDim.PRun.StepGood

/-!
# One step of the loop on the potential `Ψ̂`, at a reachable state

At a live state `t` of the loop that is reachable (`InvB`) at index `sk t < N`, with the stage's output `a = sa t`
(`‖a‖ ≤ a_ab`), the solve's answer `v` with `‖v‖ ≤ C_v` moves the state to `advance P (t, v)`, and the potential
`Ψ̂ = A_t J(ξ) + ‖s - ū‖²/2` (`psiH`) changes by:

* at most `K² c_{r0} + c_{r1} Ψ̂` on every path (`psiH_advance_crude`, Lemma "One step" (iii) with `‖v‖ ≤ C_v`,
  `‖∇J(y)‖² ≤ 2 J(y)` and `J(y) ≤ 2 J(ξ) + Y_max²`);
* at most `D + ⟪ε, c⟫ + q ‖ε‖²` on the stage's good event (`psiH_advance_good`, Lemma "One step" (ii) pathwise), with
  `D = D_step + k J_ū`, `c = (A₊/2) ∇J(y) - k (ū - s)`, `q = 3 A₊/4`, `ε = v - vOp a s`; and
  `D + ‖c‖ (c_s/K)(1 + 1/δ) + q c_s/K ≤ K μ` there (`drift_consts`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.PRun

variable {Θ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : PSParams} {J : E → ℝ} {gJ : E → E}
  {S : Set E} {ub xi0 : E} {vOp : E → E → E} {θ : Θ}

lemma yAt_mul (t : ℕ) (ξ s : E) (hv : P.Valid) :
    (P.wA t + P.kk) • yAt P t ξ s = P.wA t • ξ + P.kk • s := by
  unfold yAt
  rw [← PSParams.wA_succ, smul_smul, mul_inv_cancel₀ (hv.wA_pos _).ne', one_smul]

lemma psiH_advance (t : PState Θ E) (v : E) :
    psiH P J ub (advance P (t, v)) =
      P.wA (sk t + 1) * J (cen P t + (1 / 2 : ℝ) • v) + 1 / 2 * ‖BcoDim.Lib.clipBall P.K (ss t + P.kk • v) - ub‖ ^ 2 :=
  rfl

/-- The step's weights. -/
lemma step_weights (hv : P.Valid) (t : ℕ) :
    0 < P.wA t ∧ 0 < P.kk ∧ P.kk ^ 2 ≤ (P.wA t + P.kk) / 4 ∧ P.wA (t + 1) = P.wA t + P.kk :=
  ⟨hv.wA_pos t, hv.kk_pos, hv.kk_sq t, PSParams.wA_succ t⟩

/-- The real inequality behind the crude step. -/
lemma crude_real {ck K amax Cv G Jy Jξ psi cA Ymax Jub JU kk Ap N1 N2 N3 : ℝ} (hK : 1 ≤ K) (hck : 0 < ck)
    (hkk : kk = ck * K) (hAp0 : 0 ≤ Ap) (hAp : Ap ≤ amax * K ^ 2) (hamax : 0 < amax) (hCv : 0 ≤ Cv) (hG0 : 0 ≤ G)
    (hN1 : N1 ≤ G + Cv) (hN2 : N2 ≤ 2 * K) (hN20 : 0 ≤ N2) (hN3 : N3 ≤ Cv + G) (hN30 : 0 ≤ N3)
    (hG2 : G ^ 2 ≤ 2 * Jy) (hJy : Jy ≤ 2 * Jξ + Ymax ^ 2) (hJξ : Jξ ≤ psi / (cA * K ^ 2)) (hcA : 0 < cA)
    (hJU : JU ≤ Jub) (hJub : 0 ≤ Jub) :
    kk * N1 * N2 + Ap / 4 * N3 ^ 2 + kk * JU ≤
      K ^ 2 * (2 * ck * (Cv + 1 / 2) + amax * Cv ^ 2 / 2 + (2 * ck + amax) * Ymax ^ 2 + ck * Jub) +
        2 * (2 * ck + amax) / cA * psi := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hKK : K ≤ K ^ 2 := by nlinarith
  have hGJ : G ≤ 1 / 2 + Jy := by nlinarith [sq_nonneg (G - 1)]
  have hJy0 : 0 ≤ Jy := by nlinarith [sq_nonneg G]
  -- the first term
  have e1 : kk * N1 * N2 ≤ 2 * ck * K ^ 2 * (Cv + 1 / 2 + Jy) := by
    have h1 : N1 * N2 ≤ (G + Cv) * (2 * K) := mul_le_mul hN1 hN2 hN20 (by linarith)
    have h2 : kk * N1 * N2 ≤ ck * K * ((G + Cv) * (2 * K)) := by
      rw [hkk, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : ck * K * ((G + Cv) * (2 * K)) ≤ ck * K * ((1 / 2 + Jy + Cv) * (2 * K)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  -- the second term
  have e2 : Ap / 4 * N3 ^ 2 ≤ amax * K ^ 2 / 4 * (2 * Cv ^ 2 + 4 * Jy) := by
    have h1 : N3 ^ 2 ≤ (Cv + G) ^ 2 := pow_le_pow_left₀ hN30 hN3 2
    have h2 : (Cv + G) ^ 2 ≤ 2 * Cv ^ 2 + 4 * Jy := by nlinarith [sq_nonneg (Cv - G)]
    have h3 : 0 ≤ 2 * Cv ^ 2 + 4 * Jy := by positivity
    calc Ap / 4 * N3 ^ 2 ≤ Ap / 4 * (2 * Cv ^ 2 + 4 * Jy) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ ≤ amax * K ^ 2 / 4 * (2 * Cv ^ 2 + 4 * Jy) := mul_le_mul_of_nonneg_right (by linarith) h3
  -- the third term
  have e3 : kk * JU ≤ ck * K ^ 2 * Jub := by
    rw [hkk]
    have h1 : ck * K * JU ≤ ck * K * Jub := mul_le_mul_of_nonneg_left hJU (by positivity)
    have h2 : ck * K * Jub ≤ ck * K ^ 2 * Jub := by
      have := mul_le_mul_of_nonneg_left hKK (mul_nonneg hck.le hJub)
      linarith
    linarith
  -- the level of the centre
  have e4 : (2 * ck + amax) * K ^ 2 * Jy ≤ (2 * ck + amax) * K ^ 2 * Ymax ^ 2 + 2 * (2 * ck + amax) / cA * psi := by
    have hc : 0 ≤ (2 * ck + amax) * K ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hJy.trans (by linarith : 2 * Jξ + Ymax ^ 2 ≤
      2 * (psi / (cA * K ^ 2)) + Ymax ^ 2)) hc
    have h2 : (2 * ck + amax) * K ^ 2 * (2 * (psi / (cA * K ^ 2))) = 2 * (2 * ck + amax) / cA * psi := by
      field_simp
    nlinarith
  nlinarith

/-- The pathwise bound: Lemma "One step" (iii) at a reachable state with `‖v‖ ≤ C_v`. -/
lemma psiH_advance_crude (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) {t : PState Θ E} (hI : InvB P θ ub t)
    (hk : sk t < P.N) {v : E} (hvC : ‖v‖ ≤ P.Cv) :
    psiH P J ub (advance P (t, v)) ≤ psiH P J ub t + (P.K ^ 2 * P.cr0 + P.cr1 * psiH P J ub t) := by
  obtain ⟨hA, hkk, hk2, he⟩ := step_weights hv (sk t)
  have hy := yAt_mul (sk t) (sξ t) (ss t) hv
  have hsp := (BcoDim.Lib.norm_clipBall_le_and_norm_sub_le E P.K (ss t + P.kk • v) ub hv.K_pos.le hF.ub_le).2
  have hc := stepPotCrude E J gJ hF.upper hF.lower (P.wA (sk t)) P.kk ub (ss t) (sξ t) (cen P t) v _ hA hkk hk2
    hy hsp
  have hus : ‖ub - ss t‖ ≤ 2 * P.K := (norm_sub_le _ _).trans (by linarith [hI.s_le, hF.ub_le])
  have h1 : ‖-gJ (cen P t) - v‖ ≤ ‖gJ (cen P t)‖ + P.Cv := (norm_sub_le _ _).trans (by rw [norm_neg]; linarith)
  have h2 : ‖v - -gJ (cen P t)‖ ≤ P.Cv + ‖gJ (cen P t)‖ := by
    rw [sub_neg_eq_add]; exact (norm_add_le _ _).trans (by linarith)
  have hJy : J (cen P t) ≤ 2 * J (sξ t) + P.Ymax ^ 2 := by
    have := hF.J_le_two (sξ t) (cen P t)
    have h4 : ‖cen P t - sξ t‖ ^ 2 ≤ P.Ymax ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (invB_cen_le hv hF hI) 2
    linarith
  have hAk : P.wA (sk t) + P.kk ≤ P.amax * P.K ^ 2 := by rw [← he]; exact hv.wA_le hk
  have hreal := crude_real (ck := P.ck) (K := P.K) (amax := P.amax) (Cv := P.Cv) (G := ‖gJ (cen P t)‖)
    (Jy := J (cen P t)) (Jξ := J (sξ t)) (psi := psiH P J ub t) (cA := P.cA) (Ymax := P.Ymax) (Jub := P.Jub)
    (JU := J ub) (kk := P.kk) (Ap := P.wA (sk t) + P.kk) (N1 := ‖-gJ (cen P t) - v‖) (N2 := ‖ub - ss t‖)
    (N3 := ‖v - -gJ (cen P t)‖) hv.K_ge hv.ck_pos rfl (by linarith) hAk hv.amax_pos hv.Cv_nonneg (norm_nonneg _)
    h1 hus (norm_nonneg _) h2 (norm_nonneg _) (hF.grad_sq _) hJy (J_xi_le_psiH hv hF t)
    hv.cA_pos hF.Jub hv.Jub_nonneg
  rw [psiH_advance, he]
  unfold psiH at hreal ⊢
  unfold PSParams.cr0 PSParams.cr1
  linarith

/-- The good step's constant part. -/
noncomputable def Dst (P : PSParams) (t : ℕ) : ℝ :=
  2 * P.kk * P.blead + 2 * P.kk * (P.bSF + P.bU) +
    P.wA (t + 1) / 2 * ((P.Csg * (P.bSF + 2 * P.bU) + 2 * P.aAb * P.bU) / P.K)

/-- The good step's direction `c = (A₊/2) ∇J(y) - k (ū - s)`. -/
noncomputable def cvec (P : PSParams) (gJ : E → E) (ub : E) (t : PState Θ E) : E :=
  (P.wA (sk t + 1) / 2) • gJ (cen P t) - P.kk • (ub - ss t)

/-- Lemma "One step" (ii) pathwise at a reachable state, on the stage's good event. -/
lemma psiH_advance_good (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) (hV : VOpHyp P S ub vOp)
    {t : PState Θ E} (hI : InvB P θ ub t) (ha : ‖sa t‖ ≤ P.aAb)
    (hG : StageGood P gJ S (cen P t) (ss t) (sa t)) (v : E) :
    psiH P J ub (advance P (t, v)) ≤ psiH P J ub t + (Dst P (sk t) + P.kk * P.Jub) +
      ⟪v - vOp (sa t) (ss t), cvec P gJ ub t⟫ + 3 * P.wA (sk t + 1) / 4 * ‖v - vOp (sa t) (ss t)‖ ^ 2 := by
  obtain ⟨hA, hkk, hk2, he⟩ := step_weights hv (sk t)
  have hy := yAt_mul (sk t) (sξ t) (ss t) hv
  have h := stepGood E P J gJ S ub xi0 vOp hv hF hV (P.wA (sk t)) P.kk (sξ t) (ss t) (cen P t) (sa t) v hA hkk hk2 hy
    hI.s_le ha hG
  rw [psiH_advance]
  unfold psiH cvec Dst
  rw [he]
  have hJ := mul_le_mul_of_nonneg_left hF.Jub hkk.le
  have hv8 : 0 ≤ (P.wA (sk t) + P.kk) / 8 * ‖vOp (sa t) (ss t)‖ ^ 2 := by positivity
  linarith

/-- The good step's constants: `D + ‖c‖ (c_s/K)(1 + 1/δ) + q c_s/K ≤ K μ`. -/
lemma drift_consts (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) {t : PState Θ E} (hI : InvB P θ ub t)
    (hk : sk t < P.N) (ha : ‖sa t‖ ≤ P.aAb) (hG : StageGood P gJ S (cen P t) (ss t) (sa t)) :
    Dst P (sk t) + P.kk * P.Jub + ‖cvec P gJ ub t‖ * (P.cs / P.K) * (1 + 1 / P.dv) +
      3 * P.wA (sk t + 1) / 4 * (P.cs / P.K) ≤ P.K * P.muD := by
  have hK := hv.K_pos
  have hAk : P.wA (sk t + 1) ≤ P.amax * P.K ^ 2 := hv.wA_le hk
  have hA0 := hv.wA_pos (sk t + 1)
  have hcs := hv.cs_nonneg
  have hdv := hv.dv_pos
  -- the force on the good event
  have hg : ‖gJ (cen P t)‖ ≤ P.aAb + 1 := by
    have h3 := hG.2.2
    have : ‖gJ (cen P t)‖ ≤ ‖sa t + gJ (cen P t)‖ + ‖sa t‖ := by
      calc ‖gJ (cen P t)‖ = ‖(sa t + gJ (cen P t)) - sa t‖ := by rw [add_sub_cancel_left]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hus : ‖ub - ss t‖ ≤ 2 * P.K := (norm_sub_le _ _).trans (by linarith [hI.s_le, hF.ub_le])
  have hc : ‖cvec P gJ ub t‖ ≤ P.cbar * P.K ^ 2 := by
    unfold cvec PSParams.cbar
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hA0.le (by norm_num)),
      Real.norm_of_nonneg hv.kk_pos.le]
    have e1 : P.wA (sk t + 1) / 2 * ‖gJ (cen P t)‖ ≤ P.amax * P.K ^ 2 / 2 * (P.aAb + 1) := by
      have : 0 ≤ P.aAb + 1 := by linarith [hv.aAb_ge]
      have hm : 0 ≤ P.amax * P.K ^ 2 / 2 := div_nonneg (mul_nonneg hv.amax_pos.le (sq_nonneg _)) (by norm_num)
      exact mul_le_mul (div_le_div_of_nonneg_right hAk (by norm_num : (0 : ℝ) ≤ 2)) hg (norm_nonneg _) hm
    have e2 : P.kk * ‖ub - ss t‖ ≤ P.kk * (2 * P.K) :=
      mul_le_mul_of_nonneg_left hus hv.kk_pos.le
    have e3 : P.kk * (2 * P.K) = 2 * P.ck * P.K ^ 2 := by unfold PSParams.kk; ring
    have e4 : P.amax * P.K ^ 2 / 2 * (P.aAb + 1) = P.amax * (P.aAb + 1) / 2 * P.K ^ 2 := by ring
    have e5 : (2 * P.ck + P.amax * (P.aAb + 1) / 2) * P.K ^ 2 =
        2 * P.ck * P.K ^ 2 + P.amax * (P.aAb + 1) / 2 * P.K ^ 2 := by ring
    linarith
  -- the three parts
  have hD : Dst P (sk t) ≤ P.K * P.Dc := by
    unfold Dst PSParams.Dc PSParams.kk
    have hX : 0 ≤ (P.Csg * (P.bSF + 2 * P.bU) + 2 * P.aAb * P.bU) / P.K := by
      have := hv.Csg_nonneg; have := hv.bSF_nonneg; have := hv.bU_nonneg; have := hv.aAb_ge; positivity
    have h1 : P.wA (sk t + 1) / 2 * ((P.Csg * (P.bSF + 2 * P.bU) + 2 * P.aAb * P.bU) / P.K) ≤
        P.amax * P.K ^ 2 / 2 * ((P.Csg * (P.bSF + 2 * P.bU) + 2 * P.aAb * P.bU) / P.K) :=
      mul_le_mul_of_nonneg_right (by linarith) hX
    have h2 : P.amax * P.K ^ 2 / 2 * ((P.Csg * (P.bSF + 2 * P.bU) + 2 * P.aAb * P.bU) / P.K) =
        P.K * (P.amax * P.Csg * (P.bSF + 2 * P.bU) / 2 + P.amax * P.aAb * P.bU) := by
      field_simp
    nlinarith
  have hL : ‖cvec P gJ ub t‖ * (P.cs / P.K) * (1 + 1 / P.dv) ≤ P.K * (P.cbar * P.cs * (1 + 1 / P.dv)) := by
    have h1 : 0 ≤ P.cs / P.K * (1 + 1 / P.dv) := by positivity
    have := mul_le_mul_of_nonneg_right hc h1
    have h2 : P.cbar * P.K ^ 2 * (P.cs / P.K * (1 + 1 / P.dv)) = P.K * (P.cbar * P.cs * (1 + 1 / P.dv)) := by
      field_simp
    nlinarith
  have hQ : 3 * P.wA (sk t + 1) / 4 * (P.cs / P.K) ≤ P.K * (3 / 4 * P.amax * P.cs) := by
    have h1 : 0 ≤ P.cs / P.K := by positivity
    have := mul_le_mul_of_nonneg_right (show 3 * P.wA (sk t + 1) / 4 ≤ 3 * (P.amax * P.K ^ 2) / 4 by linarith) h1
    have h2 : 3 * (P.amax * P.K ^ 2) / 4 * (P.cs / P.K) = P.K * (3 / 4 * P.amax * P.cs) := by
      field_simp
    linarith
  have hJ : P.kk * P.Jub = P.K * (P.ck * P.Jub) := by unfold PSParams.kk; ring
  unfold PSParams.muD
  nlinarith

end BcoDim.PRun
