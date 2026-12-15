/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.Spec.Run
public import BcoDim.Lib.Convex.Clip

/-!
# The loop's reachable states and PATH

The bounds that hold at every state the loop reaches (`InvB`): the parameter `θ` unchanged, the index at most `N`,
`‖s‖ ≤ K` (the projection on the ball), `‖ξ - ū‖ ≤ c_{ξ₀} K + (C_v/2) t` (the travel, each step moving `ξ` by at most
`C_v/2` beyond a convex combination of points within `max(‖ξ - ū‖, 2K)` of `ū`). Each update keeps them for every
answer (`invB_initS`, `invB_setA`, `invB_stepUpd`). From them, Lemma "Paths" (b) to (d):
`‖ξ - ū‖ ≤ C_ξ K` (`invB_xi_le`), `‖y - ξ‖ ≤ Y_max` (`invB_cen_le`), `J(y) ≤ C_J K²` (`invB_J_cen`), and the level
`J(ξ) ≤ Ψ̂/(c_A K²)` of the potential `Ψ̂ = A_t J(ξ) + ‖s - ū‖²/2` (`psiH`).

The frame's facts used: `‖∇J‖² ≤ 2J` (`PSFrame.grad_sq`), `J(y) ≤ 2 J(ξ) + ‖y - ξ‖²` (`PSFrame.J_le_two`) and
`J(x) ≤ J_ū + (2 J_ū)^{1/2} ‖x - ū‖ + ‖x - ū‖²/2` (`PSFrame.J_le_ub`), from the first-order inequalities and `J ≥ 0`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.PRun

namespace PSParams

variable {P : PSParams}

lemma Valid.K_pos (h : P.Valid) : 0 < P.K := lt_of_lt_of_le one_pos h.K_ge

lemma Valid.kk_pos (h : P.Valid) : 0 < P.kk := mul_pos h.ck_pos h.K_pos

lemma Valid.wA_ge (h : P.Valid) (t : ℕ) : P.cA * P.K ^ 2 ≤ P.wA t := by
  unfold wA
  have := h.kk_pos.le
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith

lemma Valid.cAK_pos (h : P.Valid) : 0 < P.cA * P.K ^ 2 := mul_pos h.cA_pos (pow_pos h.K_pos 2)

lemma Valid.wA_pos (h : P.Valid) (t : ℕ) : 0 < P.wA t := lt_of_lt_of_le h.cAK_pos (h.wA_ge t)

lemma wA_succ (t : ℕ) : P.wA (t + 1) = P.wA t + P.kk := by
  unfold wA; push_cast; ring

lemma Valid.N_le' (h : P.Valid) : (P.N : ℝ) ≤ (P.Crun + 1) * P.K := by
  have := h.N_le; have := h.K_ge; nlinarith

lemma Valid.wA_le (h : P.Valid) {t : ℕ} (ht : t ≤ P.N) : P.wA t ≤ P.amax * P.K ^ 2 := by
  unfold wA amax kk
  have h1 : (t : ℝ) ≤ P.N := by exact_mod_cast ht
  have h2 := h.N_le'
  have h3 : (t : ℝ) * (P.ck * P.K) ≤ (P.Crun + 1) * P.K * (P.ck * P.K) :=
    mul_le_mul_of_nonneg_right (h1.trans h2) (mul_nonneg h.ck_pos.le h.K_pos.le)
  nlinarith

lemma Valid.kk_sq (h : P.Valid) (t : ℕ) : P.kk ^ 2 ≤ (P.wA t + P.kk) / 4 := by
  have h1 := h.wA_ge t
  have h2 : P.kk ^ 2 = P.ck ^ 2 * P.K ^ 2 := by unfold kk; ring
  have h3 : P.ck ^ 2 * P.K ^ 2 ≤ P.cA / 4 * P.K ^ 2 := mul_le_mul_of_nonneg_right h.ck_sq (sq_nonneg _)
  have := h.kk_pos.le
  nlinarith

lemma Valid.Cv_nonneg (h : P.Valid) : 0 ≤ P.Cv := h.vmax_nonneg.trans h.vmax_lt.le

lemma Valid.dv_pos (h : P.Valid) : 0 < P.dv := sub_pos.2 h.vmax_lt

lemma Valid.amax_pos (h : P.Valid) : 0 < P.amax := by
  unfold amax; have := h.Crun_nonneg; have := h.ck_pos; have := h.cA_pos; positivity

lemma Valid.Cxi_nonneg (h : P.Valid) : 0 ≤ P.Cxi := by
  unfold Cxi; have := h.cxi0_ge; have := h.Cv_nonneg; have := h.Crun_nonneg; positivity

lemma Valid.Ymax_nonneg (h : P.Valid) : 0 ≤ P.Ymax := by
  unfold Ymax; have := h.Cxi_nonneg; have := h.ck_pos; have := h.cA_pos; positivity

end PSParams

section Frame

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : PSParams} {J : E → ℝ} {gJ : E → E}
  {S : Set E} {ub xi0 : E}

/-- `‖∇J‖² ≤ 2 J`, from smoothness towards `x - ∇J(x)` and `J ≥ 0`. -/
lemma PSFrame.grad_sq (hF : PSFrame P J gJ S ub xi0) (x : E) : ‖gJ x‖ ^ 2 ≤ 2 * J x := by
  have h := hF.upper x (x - gJ x)
  have e : x - gJ x - x = -gJ x := by abel
  rw [e, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg] at h
  have := hF.nonneg (x - gJ x)
  linarith

/-- `J(y) ≤ 2 J(x) + ‖y - x‖²`. -/
lemma PSFrame.J_le_two (hF : PSFrame P J gJ S ub xi0) (x y : E) : J y ≤ 2 * J x + ‖y - x‖ ^ 2 := by
  have h := hF.upper x y
  have h1 : ⟪gJ x, y - x⟫ ≤ ‖gJ x‖ * ‖y - x‖ := real_inner_le_norm _ _
  have h2 := hF.grad_sq x
  nlinarith [sq_nonneg (‖gJ x‖ - ‖y - x‖)]

/-- `J(x) ≤ J_ū + (2 J_ū)^{1/2} ‖x - ū‖ + ‖x - ū‖²/2`. -/
lemma PSFrame.J_le_ub (hF : PSFrame P J gJ S ub xi0) (x : E) :
    J x ≤ P.Jub + Real.sqrt (2 * P.Jub) * ‖x - ub‖ + 1 / 2 * ‖x - ub‖ ^ 2 := by
  have h := hF.upper ub x
  have h1 : ⟪gJ ub, x - ub⟫ ≤ ‖gJ ub‖ * ‖x - ub‖ := real_inner_le_norm _ _
  have h2 : ‖gJ ub‖ ≤ Real.sqrt (2 * P.Jub) := by
    rw [← Real.sqrt_sq (norm_nonneg (gJ ub))]
    exact Real.sqrt_le_sqrt ((hF.grad_sq ub).trans (by linarith [hF.Jub]))
  have h3 : ‖gJ ub‖ * ‖x - ub‖ ≤ Real.sqrt (2 * P.Jub) * ‖x - ub‖ :=
    mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  linarith [hF.Jub]

end Frame

section Inv

variable {Θ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : PSParams)

/-- The potential `Ψ̂ = A_t J(ξ) + ‖s - ū‖²/2` of a state, at its index. -/
noncomputable def psiH (J : E → ℝ) (ub : E) (s : PState Θ E) : ℝ :=
  P.wA (sk s) * J (sξ s) + 1 / 2 * ‖ss s - ub‖ ^ 2

/-- The bounds of a state the loop reaches from `(θ, ξ₀)`. -/
structure InvB (θ : Θ) (ub : E) (s : PState Θ E) : Prop where
  θ_eq : sθ s = θ
  k_le : sk s ≤ P.N
  s_le : ‖ss s‖ ≤ P.K
  ξ_le : ‖sξ s - ub‖ ≤ P.cxi0 * P.K + P.Cv / 2 * sk s

variable {P}

omit [InnerProductSpace ℝ E] in
lemma setA_of_le {s : PState Θ E} {a : E} (h : ‖a‖ ≤ P.aAb) :
    setA P (s, a) = (sξ s, ss s, a, sk s, sdead s, sh s, sθ s) := by
  simp [setA, h]

omit [InnerProductSpace ℝ E] in
lemma setA_of_lt {s : PState Θ E} {a : E} (h : P.aAb < ‖a‖) :
    setA P (s, a) = abortRec s (sξ s, ss s, a, 0) := by
  simp [setA, not_le.2 h]

lemma stepUpd_of_le {s : PState Θ E} {v : E} (h : ‖v‖ ≤ P.Cv) : stepUpd P (s, v) = advance P (s, v) := by
  simp [stepUpd, h]

lemma stepUpd_of_lt {s : PState Θ E} {v : E} (h : P.Cv < ‖v‖) : stepUpd P (s, v) = abortRec s (recOf (s, v)) := by
  simp [stepUpd, not_le.2 h]

/-- The centre minus the iterate: `y - ξ = (k/A_{t+1}) (s - ξ)`. -/
lemma yAt_sub (hv : P.Valid) (t : ℕ) (ξ s : E) : yAt P t ξ s - ξ = (P.kk / P.wA (t + 1)) • (s - ξ) := by
  have hA := hv.wA_pos (t + 1)
  have e : P.wA (t + 1) = P.wA t + P.kk := PSParams.wA_succ t
  have h0 : (P.wA (t + 1))⁻¹ * (P.wA t + P.kk) = 1 := by rw [← e]; exact inv_mul_cancel₀ hA.ne'
  have hc : (P.wA (t + 1))⁻¹ * P.wA t = 1 - (P.wA (t + 1))⁻¹ * P.kk := by rw [mul_add] at h0; linarith
  unfold yAt
  rw [smul_add, smul_smul, smul_smul, hc, sub_smul, one_smul, div_eq_inv_mul, smul_sub]
  abel

/-- The centre about `ū`: `y - ū = (A_t/A_{t+1})(ξ - ū) + (k/A_{t+1})(s - ū)`. -/
lemma yAt_sub_ub (hv : P.Valid) (t : ℕ) (ξ s ub : E) :
    yAt P t ξ s - ub = (P.wA t / P.wA (t + 1)) • (ξ - ub) + (P.kk / P.wA (t + 1)) • (s - ub) := by
  have hA := hv.wA_pos (t + 1)
  have e : P.wA (t + 1) = P.wA t + P.kk := PSParams.wA_succ t
  have h0 : (P.wA (t + 1))⁻¹ * P.wA t + (P.wA (t + 1))⁻¹ * P.kk = 1 := by
    rw [← mul_add, ← e]; exact inv_mul_cancel₀ hA.ne'
  have hu : ub = ((P.wA (t + 1))⁻¹ * P.wA t) • ub + ((P.wA (t + 1))⁻¹ * P.kk) • ub := by
    rw [← add_smul, h0, one_smul]
  unfold yAt
  calc (P.wA (t + 1))⁻¹ • (P.wA t • ξ + P.kk • s) - ub =
        ((P.wA (t + 1))⁻¹ * P.wA t) • ξ + ((P.wA (t + 1))⁻¹ * P.kk) • s -
          (((P.wA (t + 1))⁻¹ * P.wA t) • ub + ((P.wA (t + 1))⁻¹ * P.kk) • ub) := by
        rw [← hu, smul_add, smul_smul, smul_smul]
    _ = (P.wA t / P.wA (t + 1)) • (ξ - ub) + (P.kk / P.wA (t + 1)) • (s - ub) := by
        rw [div_eq_inv_mul, div_eq_inv_mul, smul_sub, smul_sub]
        abel

lemma norm_yAt_sub_ub_le (hv : P.Valid) (t : ℕ) (ξ s ub : E) :
    ‖yAt P t ξ s - ub‖ ≤ max ‖ξ - ub‖ ‖s - ub‖ := by
  rw [yAt_sub_ub hv]
  have hA := hv.wA_pos (t + 1)
  have hA0 := hv.wA_pos t
  have hk := hv.kk_pos
  have e : P.wA (t + 1) = P.wA t + P.kk := PSParams.wA_succ t
  calc ‖(P.wA t / P.wA (t + 1)) • (ξ - ub) + (P.kk / P.wA (t + 1)) • (s - ub)‖
      ≤ P.wA t / P.wA (t + 1) * ‖ξ - ub‖ + P.kk / P.wA (t + 1) * ‖s - ub‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hA0.le hA.le),
          Real.norm_of_nonneg (div_nonneg hk.le hA.le)]
    _ ≤ P.wA t / P.wA (t + 1) * max ‖ξ - ub‖ ‖s - ub‖ + P.kk / P.wA (t + 1) * max ‖ξ - ub‖ ‖s - ub‖ := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max ‖ξ - ub‖ ‖s - ub‖ := by
        rw [← add_mul, ← add_div, ← e, div_self hA.ne', one_mul]

variable {J : E → ℝ} {gJ : E → E} {S : Set E} {ub xi0 : E}

lemma invB_initS (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) (θ : Θ) : InvB P θ ub (initS (θ, xi0)) where
  θ_eq := rfl
  k_le := Nat.zero_le _
  s_le := by simp [ss, initS]; exact hv.K_pos.le
  ξ_le := by
    show ‖xi0 - ub‖ ≤ P.cxi0 * P.K + P.Cv / 2 * ((0 : ℕ) : ℝ)
    simpa using hF.xi0_ub

omit [InnerProductSpace ℝ E] in
lemma invB_setA {θ : Θ} {s : PState Θ E} (hI : InvB P θ ub s) (a : E) : InvB P θ ub (setA P (s, a)) := by
  rcases le_or_gt ‖a‖ P.aAb with h | h
  · rw [setA_of_le h]; exact ⟨hI.θ_eq, hI.k_le, hI.s_le, hI.ξ_le⟩
  · rw [setA_of_lt h]; exact ⟨hI.θ_eq, hI.k_le, hI.s_le, hI.ξ_le⟩

lemma invB_stepUpd (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) {θ : Θ} {s : PState Θ E} (hI : InvB P θ ub s)
    (hk : sk s < P.N) (v : E) : InvB P θ ub (stepUpd P (s, v)) := by
  rcases le_or_gt ‖v‖ P.Cv with h | h
  · rw [stepUpd_of_le h]
    refine ⟨hI.θ_eq, hk, ?_, ?_⟩
    · exact (BcoDim.Lib.norm_clipBall_le_and_norm_sub_le E P.K _ 0 hv.K_pos.le (by simpa using hv.K_pos.le)).1
    · show ‖cen P s + (1 / 2 : ℝ) • v - ub‖ ≤ P.cxi0 * P.K + P.Cv / 2 * ((sk s + 1 : ℕ) : ℝ)
      have h1 : ‖cen P s - ub‖ ≤ P.cxi0 * P.K + P.Cv / 2 * sk s := by
        refine (norm_yAt_sub_ub_le hv _ _ _ _).trans (max_le hI.ξ_le ?_)
        have h2 : ‖ss s - ub‖ ≤ 2 * P.K := (norm_sub_le _ _).trans (by linarith [hI.s_le, hF.ub_le])
        have := hv.cxi0_ge; have := hv.Cv_nonneg; have := hv.K_pos
        have : (0 : ℝ) ≤ P.Cv / 2 * sk s := by positivity
        nlinarith
      have h3 : ‖cen P s + (1 / 2 : ℝ) • v - ub‖ ≤ ‖cen P s - ub‖ + 1 / 2 * ‖v‖ := by
        rw [show cen P s + (1 / 2 : ℝ) • v - ub = (cen P s - ub) + (1 / 2 : ℝ) • v by abel]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      push_cast
      linarith
  · rw [stepUpd_of_lt h]; exact ⟨hI.θ_eq, hI.k_le, hI.s_le, hI.ξ_le⟩

omit [InnerProductSpace ℝ E] in
/-- PATH (b): `‖ξ - ū‖ ≤ C_ξ K`. -/
lemma invB_xi_le (hv : P.Valid) {θ : Θ} {s : PState Θ E} (hI : InvB P θ ub s) : ‖sξ s - ub‖ ≤ P.Cxi * P.K := by
  refine hI.ξ_le.trans ?_
  have h1 : (sk s : ℝ) ≤ (P.Crun + 1) * P.K := (Nat.cast_le.2 hI.k_le).trans hv.N_le'
  have := hv.Cv_nonneg
  unfold PSParams.Cxi
  nlinarith

/-- PATH (c): `‖y - ξ‖ ≤ Y_max` at the centre of the state's index. -/
lemma invB_cen_le (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) {θ : Θ} {s : PState Θ E} (hI : InvB P θ ub s) :
    ‖cen P s - sξ s‖ ≤ P.Ymax := by
  unfold cen
  rw [yAt_sub hv, norm_smul, Real.norm_of_nonneg (div_nonneg hv.kk_pos.le (hv.wA_pos _).le)]
  have hK := hv.K_pos
  have h1 : ‖ss s - sξ s‖ ≤ (2 + P.Cxi) * P.K := by
    have h2 : ‖ss s - sξ s‖ ≤ ‖ss s - ub‖ + ‖sξ s - ub‖ := by
      rw [show ss s - sξ s = (ss s - ub) - (sξ s - ub) by abel]; exact norm_sub_le _ _
    have h3 : ‖ss s - ub‖ ≤ 2 * P.K := (norm_sub_le _ _).trans (by linarith [hI.s_le, hF.ub_le])
    linarith [invB_xi_le hv hI]
  have h4 : P.kk / P.wA (sk s + 1) ≤ P.ck / (P.cA * P.K) := by
    rw [div_le_div_iff₀ (hv.wA_pos _) (mul_pos hv.cA_pos hK)]
    have := hv.wA_ge (sk s + 1)
    unfold PSParams.kk
    have := hv.ck_pos
    nlinarith
  calc P.kk / P.wA (sk s + 1) * ‖ss s - sξ s‖ ≤ P.ck / (P.cA * P.K) * ((2 + P.Cxi) * P.K) :=
        mul_le_mul h4 h1 (norm_nonneg _) (div_nonneg hv.ck_pos.le (mul_pos hv.cA_pos hK).le)
    _ = P.Ymax := by
        unfold PSParams.Ymax
        field_simp

/-- PATH (d): `J(y) ≤ C_J K²` at the centre of the state's index. -/
lemma invB_J_cen (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) {θ : Θ} {s : PState Θ E} (hI : InvB P θ ub s) :
    J (cen P s) ≤ P.CJ * P.K ^ 2 := by
  have h1 := hF.J_le_two (sξ s) (cen P s)
  have h2 := hF.J_le_ub (sξ s)
  have h3 := invB_xi_le hv hI
  have h4 := invB_cen_le hv hF hI
  have hK := hv.K_ge
  have hsq : 0 ≤ Real.sqrt (2 * P.Jub) := Real.sqrt_nonneg _
  have hC := hv.Cxi_nonneg
  have hY := hv.Ymax_nonneg
  have hd : ‖sξ s - ub‖ ^ 2 ≤ (P.Cxi * P.K) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hy : ‖cen P s - sξ s‖ ^ 2 ≤ P.Ymax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  have hm : Real.sqrt (2 * P.Jub) * ‖sξ s - ub‖ ≤ Real.sqrt (2 * P.Jub) * (P.Cxi * P.K) :=
    mul_le_mul_of_nonneg_left h3 hsq
  have hK2 : P.K ≤ P.K ^ 2 := by nlinarith
  have hCJ := hv.CJ_ge
  have hJ0 := hv.Jub_nonneg
  have e1 : P.Jub ≤ P.Jub * P.K ^ 2 := by nlinarith
  have e2 : Real.sqrt (2 * P.Jub) * (P.Cxi * P.K) ≤ Real.sqrt (2 * P.Jub) * P.Cxi * P.K ^ 2 := by
    have := mul_nonneg hsq hC; nlinarith
  have e3 : P.Ymax ^ 2 ≤ P.Ymax ^ 2 * P.K ^ 2 := by nlinarith [sq_nonneg P.Ymax]
  nlinarith

/-- The level of the iterate from the potential: `J(ξ) ≤ Ψ̂/(c_A K²)`. -/
lemma J_xi_le_psiH (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) (s : PState Θ E) :
    J (sξ s) ≤ psiH P J ub s / (P.cA * P.K ^ 2) := by
  rw [le_div_iff₀ hv.cAK_pos]
  unfold psiH
  have h1 := hv.wA_ge (sk s)
  have h2 := hF.nonneg (sξ s)
  nlinarith [sq_nonneg ‖ss s - ub‖]

lemma psiH_nonneg (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) (s : PState Θ E) : 0 ≤ psiH P J ub s := by
  unfold psiH
  have := mul_nonneg (hv.wA_pos (sk s)).le (hF.nonneg (sξ s))
  positivity

end Inv

end BcoDim.PRun
