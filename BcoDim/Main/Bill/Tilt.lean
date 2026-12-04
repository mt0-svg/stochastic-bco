/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Bill.Base
public import BcoDim.Main.Top.BillDef

@[expose] public section

/-!
# The tilts' row of the bill

The tilt's accuracy `δ_t² = 4 c_s c_δ b_F τDen² C_B² h²/(win c_W D²)`, so `δ_t ≳ n^{-35/36} G ℓ^{-(a + 5)/2}`
(`a = a_w`, from `b_F ≳ n^{-1/6} ℓ^{-a-1}`, `h ≍ n^{1/9} G`, `D ≲ n ℓ²`); the sample `N_t = ⌈tiltN/δ_t²⌉` is at most
`n^{35/18} G^{-2} ℓ^{a + 5}` and the groups `J_t ≲ ℓ`. The tilts' plays over the run, `K · 2 J_t N_t`, are at most
`n^{41/18} G^{-2} ℓ^{a + 13/2}`, and their bill `G K c_T ≲ n^{43/18} ℓ^{a + 13/2}`.
-/

open Real

namespace BcoDim.Main

namespace Bill

variable {I : Inputs} (h : Hyp I)
include h

/-- The constant of `δ_t²` against the monomial `b_F h²/D²`. -/
noncomputable def tilt_c (I : Inputs) : ℝ :=
  4 * I.A.cs * I.A.cδ * I.A.τDen ^ 2 * I.A.CB ^ 2 / (I.A.win * I.A.cW)

theorem tilt_δt_sq_eq : I.Eventually fun P => Base P → P.δt ^ 2 = tilt_c I * (P.bF * P.h ^ 2 / P.D ^ 2) := by
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  have hAP : P.A.Valid := by
    show P.toInputs.A.Valid
    rw [hP.inp]
    exact h.valid.abs
  rw [peel_δt_sq P hAP hP.pos]
  unfold tilt_c
  rw [hP.inp]
  ring

theorem tilt_δt_sq_lb : LB I (fun P => P.δt ^ 2) (-35 / 18) 2 (-((I.aw : ℝ) + 5)) := by
  have hA := h.valid.abs
  have hc : 0 < tilt_c I := by
    have := hA.cs_pos
    have := hA.cδ_pos
    have := hA.τDen_pos
    have := hA.CB_pos
    have := hA.win_pos
    have := hA.cW_pos
    unfold tilt_c
    positivity
  have hL : LB I (fun P => P.bF * P.h ^ 2 / P.D ^ 2) (-35 / 18) 2 (-((I.aw : ℝ) + 5)) := by
    have hD2 : I.Eventually fun P => Base P → 0 < P.D ^ 2 :=
      (lb_D h).pos.mono fun P hP hB => pow_pos (hP hB) 2
    have hB := (((lb_bF h).mul ((lb_h h).pow 2)).div ((ub_D h).pow 2) hD2)
    exact hB.congr (by norm_num) (by norm_num) (by push_cast; ring)
  exact (hL.const_mul (tilt_c I) hc).of_eq (tilt_δt_sq_eq h)

theorem lb_δt : LB I (fun P => P.δt) (-35 / 36) 1 (-((I.aw : ℝ) + 5) / 2) := by
  have hs := (tilt_δt_sq_lb h).sqrt
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  have he : I.Eventually fun P => Base P → P.δt = √(P.δt ^ 2) :=
    facts_mono hF fun P hP => (Real.sqrt_sq hP.pos.δt_pos.le).symm
  exact LB.congr (LB.of_eq hs he) (by norm_num) (by norm_num) (by ring)

theorem ub_Nt : UB I (fun P => (P.tilt.Nt : ℝ)) (35 / 18) (-2) ((I.aw : ℝ) + 5) := by
  have hA := h.valid.abs
  have hX : UB I (fun P => I.A.tiltN / P.δt ^ 2) (35 / 18) (-2) ((I.aw : ℝ) + 5) := by
    have := (UB.const (I := I) I.A.tiltN hA.tiltN_pos.le).div (tilt_δt_sq_lb h)
    exact this.congr (by norm_num) (by norm_num) (by ring)
  have hN := hX.natCeil (by norm_num) (by norm_num) (by positivity)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  exact hN.of_eq (facts_mono hF fun P hP => by
    show ((⌈P.A.tiltN / P.δt ^ 2⌉₊ : ℕ) : ℝ) = _
    rw [hP.inp])

theorem ub_Jt : UB I (fun P => (P.tilt.Jt : ℝ)) 0 0 1 := by
  have hA := h.valid.abs
  have hX : UB I (fun P => (I.A.dS : ℝ) * P.K * (P.n : ℝ) ^ (5 : ℝ)) (16 / 3) 0 (1 / 2) := by
    have := ((ub_K h).const_mul (I.A.dS : ℝ) (Nat.cast_nonneg _)).mul (UB.npow (I := I) 5)
    exact this.congr (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  have hpos : I.Eventually fun P => Base P → 0 < (I.A.dS : ℝ) * P.K * (P.n : ℝ) ^ (5 : ℝ) := by
    refine facts_mono hF fun P hP => ?_
    have hK : (1 : ℝ) ≤ P.K := peel_one_le_K P hP.pos
    have hd : (1 : ℝ) ≤ I.A.dS := by exact_mod_cast hA.dS_pos
    have hn := hP.base.n_pos
    exact mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hn _)
  refine (UB.natCeil_log hX hpos 8 (by norm_num)).of_eq (facts_mono hF fun P hP => ?_)
  have e : P.A.dS * P.K / P.δT = (I.A.dS : ℝ) * P.K * (P.n : ℝ) ^ (5 : ℝ) := by
    have hn := hP.base.n_pos
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    unfold Point.δT
    rw [hP.inp, div_inv_eq_mul]
  show ((⌈8 * Real.log (P.A.dS * P.K / P.δT)⌉₊ : ℕ) : ℝ) = _
  rw [e]

theorem ub_tiltPlays : UB I (fun P => (P.K : ℝ) * (2 * P.tilt.Jt * P.tilt.Nt)) (41 / 18) (-2) ((I.aw : ℝ) + 13 / 2) :=
  ((ub_K h).mul (((ub_Jt h).const_mul 2 (by norm_num)).mul (ub_Nt h))).congr (by norm_num) (by norm_num) (by ring)

theorem ub_runCT_row : UB I (fun P => P.G * (P.K * runCT P)) (43 / 18) 0 ((I.aw : ℝ) + 13 / 2) := by
  have hA := h.valid.abs
  have hlo : 0 ≤ I.A.lo * I.A.C1 :=
    mul_nonneg (by linarith [hA.lo_ge, hA.one_lt_vTest]) hA.C1_pos.le
  have hX : UB I (fun P => I.A.lo * I.A.C1 * ((P.K : ℝ) * (2 * P.tilt.Jt * P.tilt.Nt) * P.G * P.h))
      (43 / 18) 0 ((I.aw : ℝ) + 13 / 2) :=
    ((((ub_tiltPlays h).mul UB.G).mul (ub_h h)).const_mul (I.A.lo * I.A.C1) hlo).congr
      (by norm_num) (by norm_num) (by ring)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine hX.of_eq (facts_mono hF fun P hP => ?_)
  show P.G * (P.K * (2 * P.tilt.Jt * P.tilt.Nt * (P.A.lo * (P.A.C1 * P.h)))) = _
  rw [hP.inp]
  ring

end Bill

end BcoDim.Main
