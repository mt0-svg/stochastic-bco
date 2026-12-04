/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Spec.Valid

@[expose] public section

/-!
# The peel's inequalities at the parameters of the run

`PeelParams.Valid` (BcoDim/Const/Peel.lean) at `P.peel` holds at every large `n`, uniformly in `G` in the range.
`peel_valid_of` is the pointwise statement: the window, the two branches of the cut constant, the kept part and the
oracle's second moment, given the smallness `b_F ≤ peel_eps` and the relaxation bound `M C₀ ≤ peel_ce n` of the
stage. `peelValid` quantifies them over the range.
-/

open Real

namespace BcoDim.Main

/-- The constant of the kept part's first term: `λ' a_max = c₀ D b_F` with `c₀ = peel_kept0`. -/
noncomputable def peel_kept0 (A : Abs) : ℝ := (8 * Real.sqrt 2 + 1) * A.abortS / A.cW

/-- The constant of the kept part's second term: `(λ' t₀⋆)² ≤ c₁₂ D² b_F` with `c₁₂ = peel_kept1`. -/
noncomputable def peel_kept1 (A : Abs) : ℝ :=
  (8 * Real.sqrt 2 + 1) * (2 * A.lo * A.C1 / (A.win * A.cW * A.CB) +
    A.clip ^ 2 * A.cp ^ 2 * (1 + A.ρo) ^ 2 / (A.win * A.cW * A.CB ^ 2 * A.cs))

/-- The square of the second branch's bound on `b_F`: `b_F ≤ peel_cut2` makes the second branch at most `C_b^max`. -/
noncomputable def peel_cut2 (A : Abs) : ℝ :=
  4 * A.τDen ^ 2 * A.Cbmax ^ 2 * A.cs * A.cδ /
    (A.win * A.cW * A.cp ^ 2 * (1 + A.ρo) ^ 2 * A.cut2 ^ 2 * A.clip ^ 2)

/-- The smallness of `b_F` that the peel's inequalities need. -/
noncomputable def peel_eps (A : Abs) : ℝ :=
  min (min (1 / (peel_kept1 A + 1)) (1 / (peel_kept0 A + 1)))
    (min (A.Cbmax / (A.cut1 * A.CB)) (peel_cut2 A))

/-- The bound on the stage's relaxation times, `M C₀ ≤ peel_ce · n`, which gives `6/(n+1) ≤ ε`. -/
noncomputable def peel_ce (A : Abs) : ℝ := 40 * A.cs ^ 2 / (A.win * A.cW) ^ 2

theorem peel_ρo_pos (A : Abs) (hA : A.Valid) : 0 < A.ρo := by
  unfold Abs.ρo
  exact div_pos (mul_pos hA.dTest_pos hA.C1_pos) hA.cp_pos

theorem peel_lo_pos (A : Abs) (hA : A.Valid) : 0 < A.lo := by
  linarith [hA.lo_ge, hA.one_lt_vTest]

theorem peel_kept0_nonneg (A : Abs) (hA : A.Valid) : 0 ≤ peel_kept0 A := by
  unfold peel_kept0
  exact div_nonneg (mul_nonneg (by positivity) hA.abortS_pos.le) hA.cW_pos.le

theorem peel_kept1_nonneg (A : Abs) (hA : A.Valid) : 0 ≤ peel_kept1 A := by
  unfold peel_kept1
  have hlo := peel_lo_pos A hA
  refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlo.le) hA.C1_pos.le)
      (mul_pos (mul_pos hA.win_pos hA.cW_pos) hA.CB_pos).le
  · exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (mul_pos (mul_pos (mul_pos hA.win_pos hA.cW_pos) (pow_pos hA.CB_pos 2)) hA.cs_pos).le

theorem peel_cut2_pos (A : Abs) (hA : A.Valid) : 0 < peel_cut2 A := by
  unfold peel_cut2
  have hρ := peel_ρo_pos A hA
  have hcl : 0 < A.clip := by linarith [hA.two_le_clip]
  apply div_pos
  · exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hA.τDen_pos 2))
      (pow_pos hA.Cbmax_pos 2)) hA.cs_pos) hA.cδ_pos
  · exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hA.win_pos hA.cW_pos) (pow_pos hA.cp_pos 2))
      (pow_pos (by linarith) 2)) (pow_pos hA.cut2_pos 2)) (pow_pos hcl 2)

theorem peel_eps_pos (A : Abs) (hA : A.Valid) : 0 < peel_eps A := by
  have hk1 : 0 < peel_kept1 A + 1 := by linarith [peel_kept1_nonneg A hA]
  have hk0 : 0 < peel_kept0 A + 1 := by linarith [peel_kept0_nonneg A hA]
  unfold peel_eps
  exact lt_min (lt_min (div_pos one_pos hk1) (div_pos one_pos hk0))
    (lt_min (div_pos hA.Cbmax_pos (mul_pos hA.cut1_pos hA.CB_pos)) (peel_cut2_pos A hA))

/-! ### The point's basic facts -/

theorem peel_one_le_K (P : Point) (hpos : P.Pos) : (1 : ℝ) ≤ P.K := by
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hr : (0 : ℝ) ≤ P.r := by linarith [hpos.r_ge]
  nlinarith [hpos.K_ge, hpos.r_ge, mul_nonneg (sub_nonneg.2 h2) hr]

theorem peel_n_pos (P : Point) (hpos : P.Pos) : (0 : ℝ) < P.n := by
  have : (1000 : ℝ) ≤ P.n := by exact_mod_cast hpos.n_ge
  linarith

theorem peel_D_pos (P : Point) (hA : P.A.Valid) (hpos : P.Pos) : 0 < P.D := by
  unfold Point.D
  have hρ := peel_ρo_pos P.A hA
  have hD1 : (0 : ℝ) < P.D1 := by linarith [hpos.D1_ge, peel_n_pos P hpos]
  exact mul_pos (by linarith) hD1

theorem peel_window (P : Point) (hA : P.A.Valid) (hpos : P.Pos) :
    P.Ap * P.A.CB = P.R0 ^ 2 * P.K * P.bF / (P.A.win * P.A.cW * P.n) := by
  have hn : (P.n : ℝ) ≠ 0 := (peel_n_pos P hpos).ne'
  have hw := hA.win_pos.ne'
  have hc := hA.cW_pos.ne'
  have hC := hA.CB_pos.ne'
  unfold Point.Ap
  field_simp

theorem peel_ρ_le (P : Point) (hA : P.A.Valid) (hpos : P.Pos) :
    P.A.cut2 * P.bF * P.A.CB / P.Cb ≤ 1 / 2 := by
  have hb := hpos.bF_pos
  have hCB := hA.CB_pos
  have hC1 : P.A.cut1 * P.bF * P.A.CB ≤ P.Cb := le_max_left _ _
  have hCb := hpos.Cb_pos
  rw [div_le_iff₀ hCb]
  have key : 2 * P.A.cut2 * (P.bF * P.A.CB) ≤ P.A.cut1 * (P.bF * P.A.CB) :=
    mul_le_mul_of_nonneg_right hA.cut_half (mul_pos hb hCB).le
  nlinarith

theorem peel_ρ_resid (P : Point) (hpos : P.Pos) :
    P.A.cut2 * P.bF * P.A.CB / P.Cb * (P.A.clip * P.η) ≤ P.δt := by
  have hX : P.A.cut2 * P.bF * P.A.CB * (P.A.clip * P.η) / P.δt ≤ P.Cb := le_max_right _ _
  have hδ := hpos.δt_pos
  have hCb := hpos.Cb_pos
  have h1 := (div_le_iff₀ hδ).1 hX
  rw [div_mul_eq_mul_div, div_le_iff₀ hCb]
  linarith

theorem peel_eps_le_kept1 (A : Abs) : peel_eps A ≤ 1 / (peel_kept1 A + 1) := by
  unfold peel_eps
  exact (min_le_left _ _).trans (min_le_left _ _)

theorem peel_eps_le_kept0 (A : Abs) : peel_eps A ≤ 1 / (peel_kept0 A + 1) := by
  unfold peel_eps
  exact (min_le_left _ _).trans (min_le_right _ _)

theorem peel_eps_le_cap (A : Abs) : peel_eps A ≤ A.Cbmax / (A.cut1 * A.CB) := by
  unfold peel_eps
  exact (min_le_right _ _).trans (min_le_left _ _)

theorem peel_eps_le_cut2 (A : Abs) : peel_eps A ≤ peel_cut2 A := by
  unfold peel_eps
  exact (min_le_right _ _).trans (min_le_right _ _)

theorem peel_ε_eq (P : Point) (hA : P.A.Valid) (hpos : P.Pos) :
    P.ε = P.A.cs * P.R0 ^ 2 * P.K * P.bF / (P.A.win * P.A.cW * P.D ^ 2) := by
  have hn := (peel_n_pos P hpos).ne'
  have hw := hA.win_pos.ne'
  have hc := hA.cW_pos.ne'
  have hC := hA.CB_pos.ne'
  have hD := (peel_D_pos P hA hpos).ne'
  unfold Point.ε Point.Ap
  field_simp

theorem peel_δt_sq (P : Point) (hA : P.A.Valid) (hpos : P.Pos) :
    P.δt ^ 2 = 4 * P.A.cs * P.A.cδ * P.bF * P.A.τDen ^ 2 * P.A.CB ^ 2 * P.h ^ 2 /
      (P.A.win * P.A.cW * P.D ^ 2) := by
  have hε := hpos.ε_pos
  have hcδ := hA.cδ_pos
  have hG := hpos.G_pos
  have hK := peel_one_le_K P hpos
  have hK0 : (0 : ℝ) < P.K := by linarith
  have hQ : 0 ≤ 2 * P.ε * P.A.cδ * P.G / (P.R0 ^ 2 / (2 * P.G) * P.K) := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε.le) hcδ.le) hG.le
    · exact mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hG.le)) hK0.le
  have hQe : 2 * P.ε * P.A.cδ * P.G / (P.R0 ^ 2 / (2 * P.G) * P.K) =
      4 * P.A.cs * P.A.cδ * P.bF * P.G ^ 2 / (P.A.win * P.A.cW * P.D ^ 2) := by
    rw [peel_ε_eq P hA hpos]
    have hw := hA.win_pos.ne'
    have hc := hA.cW_pos.ne'
    have hR := hpos.R0_pos.ne'
    have hG' := hG.ne'
    have hK' := hK0.ne'
    have hD := (peel_D_pos P hA hpos).ne'
    have hcs := hA.cs_pos.ne'
    field_simp
    ring
  unfold Point.δt
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hQ, hQe]
  unfold Point.τ0
  have hτ := hA.τDen_pos.ne'
  have hG' := hG.ne'
  field_simp

theorem peel_cap_sq (P : Point) (hA : P.A.Valid) (hpos : P.Pos) (hb : P.bF ≤ peel_eps P.A) :
    (P.A.cut2 * P.bF * P.A.CB * (P.A.clip * P.η)) ^ 2 ≤ (P.A.Cbmax * P.δt) ^ 2 := by
  have hε2 : P.bF ≤ peel_cut2 P.A := hb.trans (peel_eps_le_cut2 P.A)
  have hcl : 0 < P.A.clip := by linarith [hA.two_le_clip]
  have hη := hpos.η_pos
  have hD := peel_D_pos P hA hpos
  have hρ := peel_ρo_pos P.A hA
  have hcp := hA.cp_pos
  have hD1 : (0 : ℝ) < P.D1 := by linarith [hpos.D1_ge, peel_n_pos P hpos]
  have hcut2 := hA.cut2_pos
  have hCB := hA.CB_pos
  have hbpos := hpos.bF_pos
  have hcstar : P.A.cut2 ^ 2 * P.A.clip ^ 2 * P.bF ≤
      4 * P.A.Cbmax ^ 2 * P.A.cs * P.A.cδ * P.A.τDen ^ 2 /
        (P.A.win * P.A.cW * P.A.cp ^ 2 * (1 + P.A.ρo) ^ 2) := by
    have e : P.A.cut2 ^ 2 * P.A.clip ^ 2 * peel_cut2 P.A =
        4 * P.A.Cbmax ^ 2 * P.A.cs * P.A.cδ * P.A.τDen ^ 2 /
          (P.A.win * P.A.cW * P.A.cp ^ 2 * (1 + P.A.ρo) ^ 2) := by
      have h1 : P.A.win ≠ 0 := hA.win_pos.ne'
      have h2 : P.A.cW ≠ 0 := hA.cW_pos.ne'
      have h3 : P.A.cp ≠ 0 := hcp.ne'
      have h4 : 1 + P.A.ρo ≠ 0 := by linarith
      have h5 : P.A.cut2 ≠ 0 := hcut2.ne'
      have h6 : P.A.clip ≠ 0 := hcl.ne'
      unfold peel_cut2
      field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left hε2 (by positivity)
  have he : (P.A.Cbmax * P.δt) ^ 2 = (4 * P.A.Cbmax ^ 2 * P.A.cs * P.A.cδ * P.A.τDen ^ 2 /
        (P.A.win * P.A.cW * P.A.cp ^ 2 * (1 + P.A.ρo) ^ 2)) * (P.bF * P.A.CB ^ 2 * P.η ^ 2) := by
    rw [mul_pow, peel_δt_sq P hA hpos]
    have h1 : P.A.win ≠ 0 := hA.win_pos.ne'
    have h2 : P.A.cW ≠ 0 := hA.cW_pos.ne'
    have h3 : P.A.cp ≠ 0 := hcp.ne'
    have h4 : 1 + P.A.ρo ≠ 0 := by linarith
    have h5 : P.D1 ≠ 0 := hD1.ne'
    have h6 : P.h ≠ 0 := hpos.h_pos.ne'
    unfold Point.D Point.η
    field_simp
  rw [he]
  have hX : 0 ≤ P.bF * P.A.CB ^ 2 * P.η ^ 2 := mul_nonneg (mul_nonneg hbpos.le (sq_nonneg _)) (sq_nonneg _)
  have hL : (P.A.cut2 * P.bF * P.A.CB * (P.A.clip * P.η)) ^ 2 =
      (P.A.cut2 ^ 2 * P.A.clip ^ 2 * P.bF) * (P.bF * P.A.CB ^ 2 * P.η ^ 2) := by ring
  rw [hL]
  exact mul_le_mul_of_nonneg_right hcstar hX

theorem peel_cap (P : Point) (hA : P.A.Valid) (hpos : P.Pos) (hb : P.bF ≤ peel_eps P.A) :
    P.Cb ≤ P.A.Cbmax := by
  have hCB := hA.CB_pos
  have hcut1 := hA.cut1_pos
  have hbmax : P.bF ≤ P.A.Cbmax / (P.A.cut1 * P.A.CB) := hb.trans (peel_eps_le_cap P.A)
  have h1 : P.A.cut1 * P.bF * P.A.CB ≤ P.A.Cbmax := by
    have := (le_div_iff₀ (mul_pos hcut1 hCB)).1 hbmax
    linarith
  have h2 : P.A.cut2 * P.bF * P.A.CB * (P.A.clip * P.η) / P.δt ≤ P.A.Cbmax := by
    rw [div_le_iff₀ hpos.δt_pos]
    have hsq := peel_cap_sq P hA hpos hb
    have hcl : 0 ≤ P.A.clip := by linarith [hA.two_le_clip]
    have hL : 0 ≤ P.A.cut2 * P.bF * P.A.CB * (P.A.clip * P.η) :=
      mul_nonneg (mul_nonneg (mul_nonneg hA.cut2_pos.le hpos.bF_pos.le) hCB.le)
        (mul_nonneg hcl hpos.η_pos.le)
    have hR : 0 ≤ P.A.Cbmax * P.δt := mul_nonneg hA.Cbmax_pos.le hpos.δt_pos.le
    nlinarith
  exact max_le h1 h2

theorem peel_RK (P : Point) (hpos : P.Pos) : P.R0 * P.K ≤ (8 * Real.sqrt 2 + 1) * P.D := by
  have hR := hpos.R0_pos
  have hK := hpos.K_le
  have hrR : P.R0 * P.r = P.D := by
    unfold Point.r
    field_simp
  have h1 : P.R0 * P.K ≤ P.R0 * (8 * Real.sqrt 2 * P.r + 1) := mul_le_mul_of_nonneg_left hK hR.le
  have h3 : 8 * Real.sqrt 2 * (P.R0 * P.r) = 8 * Real.sqrt 2 * P.D := by rw [hrR]
  have h2 : P.R0 ≤ P.D := hpos.R0_le
  nlinarith

theorem peel_bnd (k b : ℝ) (hk : 0 ≤ k) (hb0 : 0 ≤ b) (h : b ≤ 1 / (k + 1)) : k * b ≤ 1 := by
  have h' := (le_div_iff₀ (by linarith : (0 : ℝ) < k + 1)).1 h
  nlinarith

noncomputable def peel_Z (A : Abs) : ℝ :=
  2 * A.lo * A.C1 / (A.win * A.cW * A.CB) +
    A.clip ^ 2 * A.cp ^ 2 * (1 + A.ρo) ^ 2 / (A.win * A.cW * A.CB ^ 2 * A.cs)

theorem peel_kept1_eq (A : Abs) : peel_kept1 A = (8 * Real.sqrt 2 + 1) * peel_Z A := rfl

theorem peel_Z_nonneg (A : Abs) (hA : A.Valid) : 0 ≤ peel_Z A := by
  unfold peel_Z
  have hlo := peel_lo_pos A hA
  refine add_nonneg ?_ ?_
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlo.le) hA.C1_pos.le)
      (mul_pos (mul_pos hA.win_pos hA.cW_pos) hA.CB_pos).le
  · exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (mul_pos (mul_pos (mul_pos hA.win_pos hA.cW_pos) (pow_pos hA.CB_pos 2)) hA.cs_pos).le

theorem peel_lam_eq (P : Point) (hA : P.A.Valid) (hpos : P.Pos) :
    P.Ap * P.n * P.A.CB / P.τ0 = P.R0 ^ 2 * P.K * P.bF / (P.A.cW * P.G) := by
  have hτ := hA.τDen_pos.ne'
  have hc := hA.cW_pos.ne'
  have hC := hA.CB_pos.ne'
  have hG := hpos.G_pos.ne'
  have hn := (peel_n_pos P hpos).ne'
  have hw := hA.win_eq
  unfold Point.Ap Point.τ0
  rw [hw]
  field_simp

theorem peel_lam_amax (P : Point) (hA : P.A.Valid) (hpos : P.Pos) (hb : P.bF ≤ peel_eps P.A) :
    P.Ap * P.n * P.A.CB / P.τ0 * (P.A.abortS * P.G / P.R0) ≤ P.D := by
  rw [peel_lam_eq P hA hpos]
  have hc := hA.cW_pos
  have hG := hpos.G_pos
  have hR := hpos.R0_pos
  have hbF := hpos.bF_pos
  have habS := hA.abortS_pos
  have hD := peel_D_pos P hA hpos
  have hk0 := peel_bnd (peel_kept0 P.A) P.bF (peel_kept0_nonneg P.A hA) hbF.le (hb.trans (peel_eps_le_kept0 P.A))
  unfold peel_kept0 at hk0
  rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hk0
  have e : P.R0 ^ 2 * P.K * P.bF / (P.A.cW * P.G) * (P.A.abortS * P.G / P.R0) =
      (P.R0 * P.K) * (P.bF * P.A.abortS) / P.A.cW := by
    field_simp
  rw [e, div_le_iff₀ hc]
  have h5 := mul_le_mul_of_nonneg_right (peel_RK P hpos) (mul_nonneg hbF.le habS.le)
  have h6 := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_le_of_lt le_rfl (by linarith : (0:ℝ) < 1 + 0))) hD.le
  nlinarith [h5, hk0, mul_le_mul_of_nonneg_left hk0 hD.le]

theorem peel_T_id (Ap n CB τ0 h clip cp D1 D η ρo cs lo C1 : ℝ) (hn : n ≠ 0) (hCB : CB ≠ 0)
    (hτ : τ0 ≠ 0) (hh : h ≠ 0) (hD1 : D1 ≠ 0) (hcs : cs ≠ 0) (hAp : Ap ≠ 0)
    (hD : D = (1 + ρo) * D1) (hη : η = cp * h / D1) :
    (2 * (Ap * n / h / (Ap * n * CB / τ0) ^ 2) * (lo * C1 * h) +
        (τ0 / (CB * h) * (clip * η)) ^ 2 / (cs * CB * Ap * n / D ^ 2)) * (Ap * n * CB / τ0) ^ 2 =
      2 * (Ap * n) * (lo * C1) + Ap * n * clip ^ 2 * cp ^ 2 * (1 + ρo) ^ 2 / (cs * CB) := by
  subst hD
  subst hη
  field_simp

theorem peel_sqrt_le_div {T lam D : ℝ} (hlam : 0 < lam) (hD : 0 ≤ D) (h : T * lam ^ 2 ≤ D ^ 2) :
    √T ≤ D / lam := by
  rw [Real.sqrt_le_left (div_nonneg hD hlam.le), div_pow, le_div_iff₀ (pow_pos hlam 2)]
  exact h

theorem peel_lam_t0 (P : Point) (hA : P.A.Valid) (hpos : P.Pos) (hb : P.bF ≤ peel_eps P.A) :
    P.peel.lam * P.peel.t0star ≤ P.D := by
  have hn := peel_n_pos P hpos
  have hCB := hA.CB_pos
  have hτ := hA.τDen_pos
  have hτ0 : 0 < P.τ0 := div_pos hpos.G_pos hτ
  have hAp := hpos.Ap_pos
  have hlam : 0 < P.peel.lam := div_pos (mul_pos (mul_pos hAp hn) hCB) hτ0
  have hD := peel_D_pos P hA hpos
  have hh := hpos.h_pos
  have hcp := hA.cp_pos
  have hD1 : (0 : ℝ) < P.D1 := by linarith [hpos.D1_ge]
  have hρ1 : 1 + P.A.ρo ≠ 0 := (by linarith [peel_ρo_pos P.A hA] : (0 : ℝ) < 1 + P.A.ρo).ne'
  have hDe : P.D = (1 + P.A.ρo) * P.D1 := rfl
  have hη : P.η = P.A.cp * P.h / P.D1 := rfl
  have hAn : P.Ap * P.n = P.R0 ^ 2 * P.K * P.bF / (P.A.win * P.A.cW * P.A.CB) := by
    have h1 : P.A.win ≠ 0 := hA.win_pos.ne'
    have h2 : P.A.cW ≠ 0 := hA.cW_pos.ne'
    have h3 : P.A.CB ≠ 0 := hCB.ne'
    have h4 : (P.n : ℝ) ≠ 0 := hn.ne'
    unfold Point.Ap
    field_simp
  have hbound : 2 * (P.Ap * P.n) * (P.A.lo * P.A.C1) +
      P.Ap * P.n * P.A.clip ^ 2 * P.A.cp ^ 2 * (1 + P.A.ρo) ^ 2 / (P.A.cs * P.A.CB) ≤ P.D ^ 2 := by
    rw [hAn]
    have eZ : 2 * (P.R0 ^ 2 * P.K * P.bF / (P.A.win * P.A.cW * P.A.CB)) * (P.A.lo * P.A.C1) +
        P.R0 ^ 2 * P.K * P.bF / (P.A.win * P.A.cW * P.A.CB) * P.A.clip ^ 2 * P.A.cp ^ 2 *
          (1 + P.A.ρo) ^ 2 / (P.A.cs * P.A.CB) =
        P.R0 ^ 2 * P.K * P.bF * peel_Z P.A := by
      have h1 : P.A.win ≠ 0 := hA.win_pos.ne'
      have h2 : P.A.cW ≠ 0 := hA.cW_pos.ne'
      have h3 : P.A.CB ≠ 0 := hCB.ne'
      have h4 : P.A.cs ≠ 0 := hA.cs_pos.ne'
      unfold peel_Z
      field_simp
    rw [eZ]
    have hZ := peel_Z_nonneg P.A hA
    have hR := hpos.R0_pos
    have hR2 : P.R0 ^ 2 * P.K ≤ (8 * Real.sqrt 2 + 1) * P.D ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (peel_RK P hpos) hR.le
      have h2 := mul_le_mul_of_nonneg_right hpos.R0_le
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * Real.sqrt 2 + 1) hD.le)
      nlinarith [h1, h2]
    have hk1 : peel_kept1 P.A * P.bF ≤ 1 :=
      peel_bnd _ _ (peel_kept1_nonneg P.A hA) hpos.bF_pos.le (hb.trans (peel_eps_le_kept1 P.A))
    rw [peel_kept1_eq] at hk1
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR2 hpos.bF_pos.le) hZ
    have hm2 := mul_le_mul_of_nonneg_left hk1 (sq_nonneg P.D)
    nlinarith [hm, hm2]
  have hts : P.peel.t0star ≤ P.D / P.peel.lam := by
    refine peel_sqrt_le_div hlam hD.le ?_
    have hid := peel_T_id P.Ap (P.n : ℝ) P.A.CB P.τ0 P.h P.A.clip P.A.cp P.D1 P.D P.η P.A.ρo
      P.A.cs P.A.lo P.A.C1 hn.ne' hCB.ne' hτ0.ne' hh.ne' hD1.ne' (hA.cs_pos.ne')
      hAp.ne' hDe hη
    exact hid.trans_le hbound
  calc P.peel.lam * P.peel.t0star ≤ P.peel.lam * (P.D / P.peel.lam) :=
        mul_le_mul_of_nonneg_left hts hlam.le
    _ = P.D := by field_simp

theorem peel_kept_all (P : Point) (hA : P.A.Valid) (hpos : P.Pos) (hb : P.bF ≤ peel_eps P.A) :
    P.peel.lam * (P.peel.amax + P.peel.t0star) ≤ P.peel.R := by
  have h1 : P.peel.lam * P.peel.amax ≤ P.D := peel_lam_amax P hA hpos hb
  have h2 : P.peel.lam * P.peel.t0star ≤ P.D := peel_lam_t0 P hA hpos hb
  show P.peel.lam * (P.peel.amax + P.peel.t0star) ≤ 2 * P.D
  rw [mul_add]
  linarith

theorem peel_sq_le_of (x y : ℝ) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem peel_scale (B k L n : ℝ) (hk : 0 < k) (h : B / k * L ≤ n) : B * L ≤ k * n := by
  have hk0 := hk.ne'
  have h' := mul_le_mul_of_nonneg_right h hk.le
  have e : B / k * L * k = B * L := by field_simp
  rw [e] at h'
  linarith

theorem peel_bF_of (b C a L ε : ℝ) (hε : 0 < ε) (hb : b ≤ C * a * L) (h : C / ε * a * L ≤ 1) :
    b ≤ ε := by
  have hε0 := hε.ne'
  have e : ε * (C / ε * a * L) = C * a * L := by field_simp
  have h' : ε * (C / ε * a * L) ≤ ε * 1 := mul_le_mul_of_nonneg_left h hε.le
  rw [e, mul_one] at h'
  linarith

theorem peel_ce_pos (A : Abs) (hA : A.Valid) : 0 < peel_ce A := by
  unfold peel_ce
  exact div_pos (mul_pos (by norm_num) (pow_pos hA.cs_pos 2)) (pow_pos (mul_pos hA.win_pos hA.cW_pos) 2)

theorem peel_MC0_of (M C0 cR0 X n c : ℝ) (hC0 : 0 < C0) (hn : 0 < n) (hcR : 0 < cR0) (hc : 0 < c)
    (hX2 : X ^ 2 = C0 * n) (hM : M * cR0 ≤ 9 * cR0 + (40000 + cR0) * X)
    (h1 : 9 * C0 ≤ c / 2 * n) (h2 : (40000 + cR0) ^ 2 * C0 ^ 3 ≤ (c * cR0 / 2) ^ 2 * n) :
    M * C0 ≤ c * n := by
  have hsq : ((40000 + cR0) * X * C0) ^ 2 ≤ (c * cR0 / 2 * n) ^ 2 := by
    have e : ((40000 + cR0) * X * C0) ^ 2 = (40000 + cR0) ^ 2 * C0 ^ 3 * n := by
      rw [mul_pow, mul_pow, hX2]
      ring
    rw [e]
    calc (40000 + cR0) ^ 2 * C0 ^ 3 * n ≤ (c * cR0 / 2) ^ 2 * n * n :=
          mul_le_mul_of_nonneg_right h2 hn.le
      _ = (c * cR0 / 2 * n) ^ 2 := by ring
  have hy : 0 ≤ c * cR0 / 2 * n := mul_nonneg (div_nonneg (mul_nonneg hc.le hcR.le) (by norm_num)) hn.le
  have ht : (40000 + cR0) * X * C0 ≤ c * cR0 / 2 * n := peel_sq_le_of _ _ hy hsq
  have key : M * C0 * cR0 ≤ c * n * cR0 := by
    have h3 := mul_le_mul_of_nonneg_right hM hC0.le
    nlinarith [h3, ht, mul_le_mul_of_nonneg_left h1 hcR.le]
  exact le_of_mul_le_mul_right key hcR

theorem peel_eps_ge (P : Point) (hA : P.A.Valid) (hpos : P.Pos)
    (hM : (P.Mb : ℝ) * P.C0 ≤ peel_ce P.A * P.n) : 6 / ((P.n : ℝ) + 1) ≤ P.ε := by
  have hn := peel_n_pos P hpos
  have hn1 : (1000 : ℝ) ≤ P.n := by exact_mod_cast hpos.n_ge
  have hC0 : 0 < P.C0 := by linarith [hpos.C0_ge]
  have hMb : (6 : ℝ) ≤ P.Mb := by exact_mod_cast hpos.Mb_ge
  have hMpos : 0 < (P.Mb : ℝ) := by linarith
  have hR := hpos.R0_pos
  have hD := peel_D_pos P hA hpos
  have hcs := hA.cs_pos
  have hc := hA.cW_pos
  have hw := hA.win_pos
  have hs2 : √((P.Mb : ℝ) * P.C0 * P.n) ^ 2 = (P.Mb : ℝ) * P.C0 * P.n :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg hMpos.le hC0.le) hn.le)
  have hspos : 0 < √((P.Mb : ℝ) * P.C0 * P.n) := Real.sqrt_pos.2 (mul_pos (mul_pos hMpos hC0) hn)
  have hlog : 1 ≤ Real.log (P.n : ℝ) :=
    (Real.le_log_iff_exp_le hn).2 (by linarith [Real.exp_one_lt_d9])
  have hδ : 1 / P.stage.δ' = (P.n : ℝ) ^ 2 := by
    show 1 / ((P.n : ℝ) ^ 2)⁻¹ = (P.n : ℝ) ^ 2
    rw [one_div, inv_inv]
  have htail : 1 ≤ P.stage.tail := by
    have h2 : (1 : ℝ) ≤ 2 * Real.log (1 / P.stage.δ') := by
      rw [hδ, Real.log_pow]
      push_cast
      linarith
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_one] at h3
    exact h3
  have hLb : 2 * √((P.Mb : ℝ) * P.C0 * P.n) * P.R0 * P.stage.bLip =
      √5 * (π * P.wsharp + 3 * P.D * P.stage.tail) := by
    have hL0 : P.stage.L0 = √5 * P.G / (2 * √((P.Mb : ℝ) * P.C0 * P.n) * P.R0) := rfl
    rw [StageParams.bLip, hL0]
    dsimp only [Point.stage]
    have hG := hpos.G_pos.ne'
    have hs := hspos.ne'
    have hR' := hR.ne'
    field_simp
  have hbF : P.stage.bLip ≤ P.bF := by
    have e : P.bF = P.stage.bLip + 3 * P.stage.bng := rfl
    rw [e]
    linarith [hpos.bng_nonneg]
  have hbs : 3 * √5 * P.D * P.stage.tail ≤ 2 * √((P.Mb : ℝ) * P.C0 * P.n) * P.R0 * P.bF := by
    have h1 := mul_le_mul_of_nonneg_left hbF
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hspos.le) hR.le)
    have h2 : 0 ≤ √5 * (π * P.wsharp) :=
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg Real.pi_pos.le hpos.wsharp_nonneg)
    nlinarith [h1, hLb, h2]
  have hpc : (P.A.win * P.A.cW) ^ 2 * peel_ce P.A = 40 * P.A.cs ^ 2 := by
    unfold peel_ce
    have h1 : P.A.win ≠ 0 := hw.ne'
    have h2 : P.A.cW ≠ 0 := hc.ne'
    field_simp
  have hsqL : (P.A.win * P.A.cW * √((P.Mb : ℝ) * P.C0 * P.n)) ^ 2 ≤
      40 * P.A.cs ^ 2 * ((P.n : ℝ) + 1) ^ 2 := by
    rw [mul_pow, hs2]
    have e : (P.A.win * P.A.cW) ^ 2 * (P.n : ℝ) * (peel_ce P.A * P.n) = 40 * P.A.cs ^ 2 * (P.n : ℝ) ^ 2 := by
      rw [← hpc]
      ring
    have h2 := mul_le_mul_of_nonneg_left hM (mul_nonneg (sq_nonneg (P.A.win * P.A.cW)) hn.le)
    have h4 : (P.n : ℝ) ^ 2 ≤ ((P.n : ℝ) + 1) ^ 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 40 * P.A.cs ^ 2)
    nlinarith [h2, e, h5]
  have hR2 : (2 * √2 * √5 * P.A.cs * ((P.n : ℝ) + 1)) ^ 2 = 40 * P.A.cs ^ 2 * ((P.n : ℝ) + 1) ^ 2 := by
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc (2 * √2 * √5 * P.A.cs * ((P.n : ℝ) + 1)) ^ 2
        = 4 * (√2 ^ 2) * (√5 ^ 2) * P.A.cs ^ 2 * ((P.n : ℝ) + 1) ^ 2 := by ring
      _ = 40 * P.A.cs ^ 2 * ((P.n : ℝ) + 1) ^ 2 := by rw [h2, h5]; ring
  have hq0 : 0 ≤ 2 * √2 * √5 * P.A.cs * ((P.n : ℝ) + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) hcs.le) (by linarith)
  have h1' : P.A.win * P.A.cW * √((P.Mb : ℝ) * P.C0 * P.n) ≤ 2 * √2 * √5 * P.A.cs * ((P.n : ℝ) + 1) :=
    peel_sq_le_of _ _ hq0 (by rw [hR2]; exact hsqL)
  have hq : 0 ≤ 8 * √2 * P.A.cs * ((P.n : ℝ) + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hcs.le) (by linarith)
  have hkey1 : 6 * (P.A.win * P.A.cW * P.D) * (2 * √((P.Mb : ℝ) * P.C0 * P.n)) ≤
      8 * √2 * P.A.cs * ((P.n : ℝ) + 1) * (2 * √((P.Mb : ℝ) * P.C0 * P.n) * P.R0 * P.bF) := by
    have hD12 : 0 ≤ 12 * P.D := by linarith
    have hb1 := mul_le_mul_of_nonneg_left h1' hD12
    have hb2 := mul_le_mul_of_nonneg_left hbs hq
    have hX : 0 ≤ 8 * √2 * P.A.cs * ((P.n : ℝ) + 1) * (3 * √5 * P.D) :=
      mul_nonneg hq (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hD.le)
    have hb3 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ P.stage.tail from htail) hX
    nlinarith [hb1, hb2, hb3]
  have hkey2 : 6 * (P.A.win * P.A.cW * P.D) ≤ 8 * √2 * P.A.cs * ((P.n : ℝ) + 1) * P.R0 * P.bF := by
    refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < 2 * √((P.Mb : ℝ) * P.C0 * P.n))
    linarith [hkey1]
  rw [peel_ε_eq P hA hpos, div_le_div_iff₀ (by linarith : (0 : ℝ) < (P.n : ℝ) + 1)
    (mul_pos (mul_pos hw hc) (pow_pos hD 2))]
  have hK1 : 8 * √2 * P.D * P.R0 ≤ P.R0 ^ 2 * P.K := by
    have hr : 8 * √2 * (P.D / P.R0) ≤ (P.K : ℝ) := hpos.K_ge
    have e : 8 * √2 * P.D * P.R0 = P.R0 ^ 2 * (8 * √2 * (P.D / P.R0)) := by
      have hR' := hR.ne'
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hr (sq_nonneg _)
  have hf1 := mul_le_mul_of_nonneg_left hkey2 hD.le
  have hf2 := mul_le_mul_of_nonneg_left hK1
    (mul_nonneg (mul_nonneg hcs.le hpos.bF_pos.le) (by linarith : (0 : ℝ) ≤ (P.n : ℝ) + 1))
  nlinarith [hf1, hf2]

theorem peel_Mb_bound (P : Point) (hA : P.A.Valid) (hpos : P.Pos) (hρ : 0 ≤ (P.E.ρ : ℝ)) :
    (P.Mb : ℝ) * P.A.cR0 ≤ 9 * P.A.cR0 + (40000 + P.A.cR0) * √(P.C0 * P.n) := by
  have hn := peel_n_pos P hpos
  have hn1 : (1 : ℝ) ≤ P.n := by
    have h1000 : (1000 : ℝ) ≤ P.n := by exact_mod_cast hpos.n_ge
    linarith
  have hC0 : 0 < P.C0 := by linarith [hpos.C0_ge]
  have hcR := hA.cR0_pos
  have hR := hpos.R0_pos
  have hR' := hR.ne'
  have hD := peel_D_pos P hA hpos
  have hr1 : 1 ≤ P.r := hpos.r_ge
  have hsX : 0 < √(P.C0 * P.n) := Real.sqrt_pos.2 (mul_pos hC0 hn)
  have hsX' := hsX.ne'
  have hX0 : 0 ≤ √(P.C0 * P.n) := hsX.le
  have hrR : P.r * P.R0 = P.D := by
    unfold Point.r
    field_simp
  have hR0e : P.R0 * √(P.C0 * P.n) = (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR * P.D := by
    unfold Point.R0
    field_simp
  have hρ1 : 1 ≤ (P.n : ℝ) ^ (P.E.ρ : ℝ) := Real.one_le_rpow hn1 hρ
  have hcR' : P.A.cR0 ≤ P.cR := hpos.cR_ge
  have hnc : P.A.cR0 * P.D ≤ (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR * P.D := by
    refine mul_le_mul_of_nonneg_right ?_ hD.le
    nlinarith [mul_le_mul_of_nonneg_right hρ1 (by linarith : (0 : ℝ) ≤ P.cR)]
  have hr : P.r * P.A.cR0 ≤ √(P.C0 * P.n) := by
    refine le_of_mul_le_mul_right ?_ hR
    calc P.r * P.A.cR0 * P.R0 = P.A.cR0 * (P.r * P.R0) := by ring
      _ = P.A.cR0 * P.D := by rw [hrR]
      _ ≤ (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR * P.D := hnc
      _ = √(P.C0 * P.n) * P.R0 := by rw [← hR0e]; ring
  have hB0 : 0 ≤ 8 + 40000 * P.r + √(P.C0 * P.n) := by linarith
  have h2 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h407 : (4.07 : ℝ) ≤ 5 := by norm_num
  have hz : (4.07 : ℝ) * √(P.C0 * P.n) / (30 * √2) ≤ √(P.C0 * P.n) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h407 hX0, mul_nonneg hX0 (sub_nonneg.2 h2)]
  have hMb : P.Mb ≤ ⌈8 + 40000 * P.r + √(P.C0 * P.n)⌉₊ := by
    unfold Point.Mb
    refine max_le (max_le ?_ ?_) ?_
    · have h6 : (6 : ℝ) ≤ (⌈8 + 40000 * P.r + √(P.C0 * P.n)⌉₊ : ℝ) := by
        linarith [Nat.le_ceil (8 + 40000 * P.r + √(P.C0 * P.n))]
      exact_mod_cast h6
    · apply Nat.ceil_mono
      exact (Real.log_le_self (by linarith)).trans (by linarith)
    · apply Nat.ceil_mono
      exact (Real.log_le_self (by positivity)).trans (by linarith [hz])
  have hMr : (P.Mb : ℝ) ≤ 9 + 40000 * P.r + √(P.C0 * P.n) := by
    have h1 : (P.Mb : ℝ) ≤ ((⌈8 + 40000 * P.r + √(P.C0 * P.n)⌉₊ : ℕ) : ℝ) := by exact_mod_cast hMb
    have h3 := Nat.ceil_lt_add_one hB0
    linarith
  calc (P.Mb : ℝ) * P.A.cR0 ≤ (9 + 40000 * P.r + √(P.C0 * P.n)) * P.A.cR0 :=
        mul_le_mul_of_nonneg_right hMr hcR.le
    _ = 9 * P.A.cR0 + 40000 * (P.r * P.A.cR0) + P.A.cR0 * √(P.C0 * P.n) := by ring
    _ ≤ 9 * P.A.cR0 + (40000 + P.A.cR0) * √(P.C0 * P.n) := by nlinarith [hr]

theorem peel_valid_of (P : Point) (hA : P.A.Valid) (hpos : P.Pos) (hb : P.bF ≤ peel_eps P.A)
    (hM : (P.Mb : ℝ) * P.C0 ≤ peel_ce P.A * P.n) : P.peel.Valid where
  pos_n := by
    show 1 ≤ P.n
    have := hpos.n_ge
    omega
  pos_G := hpos.G_pos
  h_pos := hpos.h_pos
  τ0_pos := div_pos hpos.G_pos hA.τDen_pos
  D_pos := peel_D_pos P hA hpos
  R0_pos := hpos.R0_pos
  K_pos := by exact_mod_cast peel_one_le_K P hpos
  bF_pos := hpos.bF_pos
  η_pos := hpos.η_pos
  δt_pos := hpos.δt_pos
  CB_pos := hA.CB_pos
  Ap_pos := hpos.Ap_pos
  Cb_pos := hpos.Cb_pos
  window := peel_window P hA hpos
  ρ_le := peel_ρ_le P hA hpos
  ρ_resid := peel_ρ_resid P hpos
  cap := peel_cap P hA hpos hb
  ε_ge := peel_eps_ge P hA hpos hM
  kept := peel_kept_all P hA hpos hb

/-- The peel's inequalities hold at every large `n`, uniformly in `G` in the range, for valid inputs. -/
theorem peelValid (hP : PosSpec) (hS : SharesSpec) : PeelValidSpec := by
  intro I hI
  obtain ⟨C, _, hsh⟩ := hS I hI
  obtain ⟨n0, h0⟩ := hP I hI
  obtain ⟨ns, hs⟩ := hsh
  have hc1 := hI.c1_pos
  have hg : (0 : ℝ) ≤ (I.E.g : ℝ) := hI.g_pos.le
  have hρ : 0 < (I.E.ρ : ℝ) := hI.ρ_pos
  have haw : (0 : ℝ) ≤ (I.aw : ℝ) := Nat.cast_nonneg _
  have hc40 : I.c1 * 40 < 1 / 2 := by nlinarith [hI.ρ_lt, mul_nonneg hc1.le haw]
  have hs40 : I.c1 * 40 < I.E.ρ := by nlinarith [hI.shares, mul_nonneg hc1.le haw]
  have hε := peel_eps_pos I.A hI.abs
  have hcpos := peel_ce_pos I.A hI.abs
  have hcR := hI.abs.cR0_pos
  have hk1 : 0 < peel_ce I.A / 2 := div_pos hcpos (by norm_num)
  have hk4 : 0 < (peel_ce I.A * I.A.cR0 / 2) ^ 2 :=
    pow_pos (div_pos (mul_pos hcpos hcR) (by norm_num)) 2
  obtain ⟨n1, p1⟩ := Inputs.eventually_polylog_le (I := I) hc1 hg (C / peel_eps I.A)
    (-(I.E.ρ : ℝ)) 0 2 (by push_cast; linarith)
  obtain ⟨n3, p3⟩ := Inputs.eventually_polylog_le (I := I) hc1 hg (225 / (peel_ce I.A / 2))
    0 1 1 (by push_cast; linarith)
  obtain ⟨n4, p4⟩ := Inputs.eventually_polylog_le (I := I) hc1 hg
    ((40000 + I.A.cR0) ^ 2 * 15625 / (peel_ce I.A * I.A.cR0 / 2) ^ 2) 0 1 3
    (by push_cast; linarith)
  refine ⟨max (max (max n0 ns) (max n1 n3)) n4, fun n hn G hG => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨⟨ha0, has⟩, ha1, ha3⟩, ha4⟩ := hn
  have hpos : (⟨I, n, G⟩ : Point).Pos := h0 n ha0 G hG
  have hsn := hs n has G hG
  have hp1 := p1 n ha1 G hG
  have hp3 := p3 n ha3 G hG
  have hp4 := p4 n ha4 G hG
  simp only [Real.rpow_zero, Real.rpow_one, mul_one, pow_one] at hp1 hp3 hp4
  have hn0 : (0 : ℝ) < n := by
    have h1000 : 1000 ≤ n := hpos.n_ge
    have : (1000 : ℝ) ≤ n := by exact_mod_cast h1000
    linarith
  have hℓ : 1 ≤ Real.log ((n : ℝ) / G) := hpos.ell_ge
  have hbF : (⟨I, n, G⟩ : Point).bF ≤ peel_eps I.A :=
    peel_bF_of _ C ((n : ℝ) ^ (-(I.E.ρ : ℝ))) (Real.log ((n : ℝ) / G) ^ 2) _ hε hsn.1 hp1
  have hC0 : 0 < 25 * Real.log ((n : ℝ) / G) := by linarith
  have hX2 : √((25 * Real.log ((n : ℝ) / G)) * n) ^ 2 = (25 * Real.log ((n : ℝ) / G)) * n :=
    Real.sq_sqrt (mul_nonneg hC0.le hn0.le)
  have hX0 : 0 ≤ √((25 * Real.log ((n : ℝ) / G)) * n) := Real.sqrt_nonneg _
  have hM := peel_Mb_bound ⟨I, n, G⟩ hI.abs hpos hρ.le
  have h1 : 9 * (25 * Real.log ((n : ℝ) / G)) ≤ peel_ce I.A / 2 * n := by
    have := peel_scale 225 (peel_ce I.A / 2) (Real.log ((n : ℝ) / G)) n hk1 hp3
    linarith
  have h2 : (40000 + I.A.cR0) ^ 2 * (25 * Real.log ((n : ℝ) / G)) ^ 3 ≤
      (peel_ce I.A * I.A.cR0 / 2) ^ 2 * n := by
    have := peel_scale ((40000 + I.A.cR0) ^ 2 * 15625) ((peel_ce I.A * I.A.cR0 / 2) ^ 2)
      (Real.log ((n : ℝ) / G) ^ 3) n hk4 hp4
    have e : (40000 + I.A.cR0) ^ 2 * (25 * Real.log ((n : ℝ) / G)) ^ 3 =
        (40000 + I.A.cR0) ^ 2 * 15625 * Real.log ((n : ℝ) / G) ^ 3 := by ring
    rw [e]
    exact this
  have hMC := peel_MC0_of _ _ I.A.cR0 _ n (peel_ce I.A) hC0 hn0 hcR hcpos hX2 hM h1 h2
  exact peel_valid_of ⟨I, n, G⟩ hI.abs hpos hbF hMC

end BcoDim.Main
