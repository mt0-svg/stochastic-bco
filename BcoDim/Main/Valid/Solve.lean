/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Valid.Shares

@[expose] public section

/-!
# The solve's inequalities at the run's parameters

`SolveValidSpec` (BcoDim/Main/Spec/Valid.lean): at every large `n`, uniformly in `G` in the range, the solve's
parameters `P.solve` satisfy `SolveParams.Valid`. The levels `L_sv` are the least `L` with `2^L` above the bias
term, so the batch, the vote and the step count are ceilings and floors of their first orders. The oracle's bound
`a_max = abortS G/R₀` is below `√2 ν` once `n ≤ R₀²`, since `ν` carries the factor `√n/κ ≥ 1`. The ratio
`d_good/t_ς^{1/2} ≤ dRatio √K/σ̂` reduces to an identity for the peel's constants, in which they cancel to
`W M/(K b_F)` (times `(G/R₀)²`), and `K b_F ≥ 8√2 r b_Lip` beats `W M` at every large `n` by the polylogarithmic
absorption.

`solveValid` quantifies the pointwise statement `solve_valid_of` over the range.
-/

open Real

namespace BcoDim.Main

/-- `1 ≤ √2`. -/
theorem solve_one_le_sqrt_two : (1 : ℝ) ≤ √2 :=
  (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)

/-- A constant is below `√n` at every large `n`. -/
theorem solve_eventually_le_sqrt (I : Inputs) (C : ℝ) :
    I.Eventually fun P => C ≤ √(P.n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 2)
  refine ⟨N, fun n hn G _ => ?_⟩
  show C ≤ √(n : ℝ)
  have h1 : C ^ 2 ≤ (n : ℝ) := le_trans hN.le (by exact_mod_cast hn)
  calc C ≤ |C| := le_abs_self C
    _ = √(C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
    _ ≤ √(n : ℝ) := Real.sqrt_le_sqrt h1

/-- The oracle's bound at the solve's constants: `a G/R₀ ≤ √2 ν`, once `√N ≤ R₀` and `a/(2 X₀) ≤ √N` with
`X₀ = hd/(td cb)`, and `κ ≤ √N`. -/
theorem solve_amax_gen (a G R0 N κ hd td cb Lam : ℝ) (ha : 0 ≤ a) (hG : 0 < G) (hG1 : G ≤ 1)
    (hR0 : 0 < R0) (hN : 1 ≤ N) (hκ0 : 0 < κ) (hκ : κ ≤ √N) (hd0 : 0 < hd) (ht0 : 0 < td)
    (hcb : 0 < cb) (hRN : N ≤ R0 ^ 2) (hC : a / (2 * (hd / (td * cb))) ≤ √N) :
    a * G / R0 ≤ √2 * (G / td / (cb * (κ * G / hd)) * √((4 * Lam ^ 2 + 2) * (N + 1))) := by
  have hX0 : 0 < hd / (td * cb) := div_pos hd0 (mul_pos ht0 hcb)
  have hsN : 0 < √N := Real.sqrt_pos.2 (by linarith)
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hY : 0 < (hd / (td * cb)) / κ := div_pos hX0 hκ0
  have hS : √2 * √N ≤ √((4 * Lam ^ 2 + 2) * (N + 1)) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg Lam]
  have hν : G / td / (cb * (κ * G / hd)) = (hd / (td * cb)) / κ := by
    field_simp
  rw [hν]
  have key : 2 * (hd / (td * cb)) ≤
      √2 * ((hd / (td * cb)) / κ * √((4 * Lam ^ 2 + 2) * (N + 1))) := by
    calc 2 * (hd / (td * cb)) = 2 * ((hd / (td * cb)) / κ * κ) := by field_simp
      _ ≤ 2 * ((hd / (td * cb)) / κ * √N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hκ hY.le) (by norm_num)
      _ = √2 * ((hd / (td * cb)) / κ * (√2 * √N)) := by
          linear_combination (-((hd / (td * cb)) / κ * √N)) * hs2
      _ ≤ √2 * ((hd / (td * cb)) / κ * √((4 * Lam ^ 2 + 2) * (N + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hY.le) (Real.sqrt_nonneg 2)
  have hA : a * G / R0 ≤ 2 * (hd / (td * cb)) := by
    have h1 : a * G / R0 ≤ a / R0 :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right ha hG1) hR0.le
    have hR : √N ≤ R0 := (Real.sqrt_le_left hR0.le).2 hRN
    have h2 : a / R0 ≤ a / √N := div_le_div_of_nonneg_left ha hsN hR
    have h3 : a ≤ √N * (2 * (hd / (td * cb))) := (div_le_iff₀ (by linarith)).1 hC
    have h4 : a / √N ≤ 2 * (hd / (td * cb)) := (div_le_iff₀ hsN).2 (by linarith)
    linarith
  linarith

/-- The levels' set is nonempty: `t₀(L)` is at most its value at `L = 0`, and `2^L` eventually beats the bias term. -/
theorem solve_exists_L (tv D b G svA svB : ℝ) (hτ : 0 ≤ tv) (hsv : 0 < svA + svB) :
    ∃ L : ℕ, 4 * (tv / (svA + (svB + (1 + √2) * (L : ℝ))) ^ 2) * D ^ 2 / (b * G) ^ 2 ≤ 2 ^ L := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt
    (4 * (tv / (svA + svB) ^ 2) * D ^ 2 / (b * G) ^ 2) (by norm_num : (1 : ℝ) < 2)
  refine ⟨L, le_trans ?_ hL.le⟩
  have h1 : tv / (svA + (svB + (1 + √2) * (L : ℝ))) ^ 2 ≤ tv / (svA + svB) ^ 2 := by
    apply div_le_div_of_nonneg_left hτ (pow_pos hsv 2)
    apply pow_le_pow_left₀ hsv.le
    have : (0 : ℝ) ≤ (1 + √2) * (L : ℝ) := mul_nonneg (by positivity) (Nat.cast_nonneg L)
    linarith
  gcongr

/-- The origin's ratio `ρ_o = dTest C₁/c_p` is nonnegative. -/
theorem solve_rho_nonneg (A : Abs) (hA : A.Valid) : 0 ≤ A.ρo :=
  (div_pos (mul_pos hA.dTest_pos hA.C1_pos) hA.cp_pos).le

/-- The constant `W M` of the discarded part: `d_good² = (G/R₀)² (a_max² (R₀/G)² + W M/(K b_F))`. -/
noncomputable def solve_Q (A : Abs) : ℝ :=
  A.win * A.cW / (A.τDen ^ 2 * A.CB) *
    ((A.clip * A.cp) ^ 2 * (1 + A.ρo) ^ 2 / (A.CB * A.cs) + 2 * A.lo * A.C1)

/-- The gap between the squares of the solve's ratio constant and of its abort radius. -/
noncomputable def solve_delta (A : Abs) : ℝ := A.dRatio ^ 2 - A.abortS ^ 2

/-- The polylogarithmic constant of the absorption of `W M` into `K b_F`. -/
noncomputable def solve_C5 (I : Inputs) (C : ℝ) : ℝ :=
  solve_Q I.A * (I.A.cR0 * (1 + I.Cw * 2 ^ I.aw)) * C / (40 * √2 * solve_delta I.A)

theorem solve_Q_nonneg (A : Abs) (hA : A.Valid) : 0 ≤ solve_Q A := by
  have hρ : 0 ≤ A.ρo := solve_rho_nonneg A hA
  have hlo : 0 < A.lo := by linarith [hA.one_lt_vTest, hA.lo_ge]
  have h1 : 0 ≤ A.win * A.cW / (A.τDen ^ 2 * A.CB) :=
    div_nonneg (mul_nonneg hA.win_pos.le hA.cW_pos.le) (mul_nonneg (sq_nonneg _) hA.CB_pos.le)
  have h2 : 0 ≤ (A.clip * A.cp) ^ 2 * (1 + A.ρo) ^ 2 / (A.CB * A.cs) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hA.CB_pos.le hA.cs_pos.le)
  have h3 : 0 ≤ 2 * A.lo * A.C1 := mul_nonneg (mul_nonneg (by norm_num) hlo.le) hA.C1_pos.le
  exact mul_nonneg h1 (add_nonneg h2 h3)

theorem solve_delta_pos (A : Abs) (hA : A.Valid) : 0 < solve_delta A := by
  unfold solve_delta
  have h1 : 0 < A.dRatio - A.abortS := sub_pos.2 hA.abortS_lt
  have h2 : 0 < A.dRatio + A.abortS := by linarith [hA.abortS_pos, hA.abortS_lt]
  nlinarith [mul_pos h1 h2]

/-- The absorption on real variables: `W M ≤ δ K b_F` once the polylogarithmic bound `C₅ q² L² ℓ ≤ s` holds, with
`q = n^ρ`, `L = ℓ^{a_w}`, `s = √n` and `K b_F ≥ 8√2 r b_Lip`, `r q c_R ≥ 5 s`, `c_R ≤ c L`, `q⁻¹ ≤ C ℓ L b_Lip`. -/
theorem solve_Q_gen {r K bF bLip q cR cc C5 Q δ L ℓ s C : ℝ}
    (hr : 1 ≤ r) (hK : 8 * √2 * r ≤ K) (hbF : bLip ≤ bF) (hbL : 0 < bLip)
    (hq : 0 < q) (hcR : cR ≤ cc * L) (hcc : 0 < cc) (hL : 1 ≤ L) (hℓ : 1 ≤ ℓ) (hC : 0 < C)
    (hrq : 5 * s ≤ r * (q * cR))
    (hbl : 1 ≤ q * (C * (L * ℓ) * bLip))
    (hC5 : C5 * (40 * √2 * δ) = Q * cc * C) (hδ : 0 < δ)
    (hpoly : C5 * q ^ 2 * (L ^ 2 * ℓ) ≤ s) :
    Q ≤ δ * K * bF := by
  have hr0 : 0 ≤ r := by linarith
  have hL0 : 0 < L := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hZ : 0 < q ^ 2 * cc * C * (L ^ 2 * ℓ) :=
    mul_pos (mul_pos (mul_pos (pow_pos hq 2) hcc) hC) (mul_pos (pow_pos hL0 2) hℓ0)
  have a1 : 5 * s ≤ r * q * cc * L := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcR hq.le) hr0
    have e : r * (q * (cc * L)) = r * q * cc * L := by ring
    linarith
  have a2 : 1 ≤ bLip * (q * (C * L * ℓ)) := by
    have e : q * (C * (L * ℓ) * bLip) = bLip * (q * (C * L * ℓ)) := by ring
    linarith
  have h1 : 5 * s ≤ r * bLip * (q ^ 2 * cc * C * (L ^ 2 * ℓ)) := by
    have hm := mul_le_mul a1 a2 (by norm_num)
      (mul_nonneg (mul_nonneg (mul_nonneg hr0 hq.le) hcc.le) hL0.le)
    have e : r * q * cc * L * (bLip * (q * C * L * ℓ)) = r * bLip * (q ^ 2 * cc * C * (L ^ 2 * ℓ)) := by
      ring
    linarith
  have hK0 : 0 ≤ K := le_trans (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)) hr0) hK
  have hK' : 8 * √2 * r * bLip ≤ K * bF :=
    le_trans (mul_le_mul_of_nonneg_right hK hbL.le) (mul_le_mul_of_nonneg_left hbF hK0)
  have h2 : 40 * √2 * s ≤ K * bF * (q ^ 2 * cc * C * (L ^ 2 * ℓ)) := by
    have h8 : (0 : ℝ) ≤ 8 * √2 := by positivity
    calc 40 * √2 * s = 8 * √2 * (5 * s) := by ring
      _ ≤ 8 * √2 * (r * bLip * (q ^ 2 * cc * C * (L ^ 2 * ℓ))) := mul_le_mul_of_nonneg_left h1 h8
      _ = 8 * √2 * r * bLip * (q ^ 2 * cc * C * (L ^ 2 * ℓ)) := by ring
      _ ≤ K * bF * (q ^ 2 * cc * C * (L ^ 2 * ℓ)) := mul_le_mul_of_nonneg_right hK' hZ.le
  have hp40 : 0 ≤ 40 * √2 * δ := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)) hδ.le
  have h3 : Q * (q ^ 2 * cc * C * (L ^ 2 * ℓ)) ≤ δ * (40 * √2 * s) := by
    have hm := mul_le_mul_of_nonneg_left hpoly hp40
    calc Q * (q ^ 2 * cc * C * (L ^ 2 * ℓ)) = (C5 * (40 * √2 * δ)) * (q ^ 2 * (L ^ 2 * ℓ)) := by
          rw [hC5]; ring
      _ = (40 * √2 * δ) * (C5 * q ^ 2 * (L ^ 2 * ℓ)) := by ring
      _ ≤ (40 * √2 * δ) * s := hm
      _ = δ * (40 * √2 * s) := by ring
  have h4 : δ * (40 * √2 * s) ≤ δ * (K * bF * (q ^ 2 * cc * C * (L ^ 2 * ℓ))) :=
    mul_le_mul_of_nonneg_left h2 hδ.le
  have h5 : Q * (q ^ 2 * cc * C * (L ^ 2 * ℓ)) ≤ δ * K * bF * (q ^ 2 * cc * C * (L ^ 2 * ℓ)) := by
    calc Q * (q ^ 2 * cc * C * (L ^ 2 * ℓ)) ≤ δ * (40 * √2 * s) := h3
      _ ≤ δ * (K * bF * (q ^ 2 * cc * C * (L ^ 2 * ℓ))) := h4
      _ = δ * K * bF * (q ^ 2 * cc * C * (L ^ 2 * ℓ)) := by ring
  exact le_of_mul_le_mul_right h5 hZ

/-- The absorption at a point: `W M ≤ δ K b_F` from the polylogarithmic bound `ht` and the lower bound of `b_Lip`. -/
theorem solve_Q_pt (P : Point) (hI : P.toInputs.Valid) (hp : P.Pos) (C : ℝ) (hC : 0 < C)
    (hsh : (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) ≤ C * P.ell ^ (P.aw + 1) * P.stage.bLip)
    (ht : solve_C5 P.toInputs C * (P.n : ℝ) ^ (2 * (P.E.ρ : ℝ)) * P.ell ^ (2 * P.aw + 1) ≤
      (P.n : ℝ) ^ (1 / 2 : ℝ)) :
    solve_Q P.A ≤ solve_delta P.A * (P.K : ℝ) * P.bF := by
  have hn1 : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hnpos : (0 : ℝ) < P.n := by linarith
  have hℓ : 1 ≤ P.ell := hp.ell_ge
  have hL1 : 1 ≤ P.ell ^ P.aw := one_le_pow₀ hℓ
  have hq : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hcR0 : 0 < P.A.cR0 := hI.abs.cR0_pos
  have hCw : 0 ≤ P.Cw := hI.Cw_nonneg
  have hpw : 0 ≤ (2 : ℝ) ^ P.aw := pow_nonneg (by norm_num) _
  have hcc : 0 < P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) :=
    mul_pos hcR0 (by linarith [mul_nonneg hCw hpw])
  -- the radius constant: c_R ≤ c_R0 (1 + C_w 2^{a_w}) ℓ^{a_w}
  have hcR : P.cR ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) * P.ell ^ P.aw := by
    have hLg0 : 0 ≤ log (2 * P.n / P.h1) := by linarith [hp.L_ge]
    have hpow : log (2 * P.n / P.h1) ^ P.aw ≤ 2 ^ P.aw * P.ell ^ P.aw := by
      calc log (2 * P.n / P.h1) ^ P.aw ≤ (2 * P.ell) ^ P.aw := pow_le_pow_left₀ hLg0 hp.L_le P.aw
        _ = 2 ^ P.aw * P.ell ^ P.aw := mul_pow _ _ _
    have hwn : P.wn ≤ P.Cw * (2 ^ P.aw * P.ell ^ P.aw) := by
      unfold Point.wn
      exact mul_le_mul_of_nonneg_left hpow hCw
    have hmax : max 1 P.wn ≤ 1 + P.wn :=
      max_le (by linarith [hp.wn_nonneg]) (by linarith [hp.wn_nonneg])
    show P.A.cR0 * max 1 P.wn ≤ _
    calc P.A.cR0 * max 1 P.wn ≤ P.A.cR0 * (1 + P.wn) := mul_le_mul_of_nonneg_left hmax hcR0.le
      _ ≤ P.A.cR0 * (1 + P.Cw * (2 ^ P.aw * P.ell ^ P.aw)) :=
          mul_le_mul_of_nonneg_left (by linarith) hcR0.le
      _ ≤ P.A.cR0 * ((1 + P.Cw * 2 ^ P.aw) * P.ell ^ P.aw) :=
          mul_le_mul_of_nonneg_left (by nlinarith [hL1, mul_nonneg hCw hpw]) hcR0.le
      _ = P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) * P.ell ^ P.aw := by ring
  -- the relation r q c_R = √(C₀ n), and √(C₀ n) ≥ 5 √n since C₀ ≥ 25
  have hDpos : 0 < P.D := by linarith [hp.D1_ge, hp.D1_le_D]
  have hcR_pos : 0 < P.cR := lt_of_lt_of_le hcR0 hp.cR_ge
  have hrel : P.r * ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR) = √(P.C0 * P.n) := by
    show P.D / P.R0 * ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR) = _
    have hR0 : P.R0 = (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR * P.D / √(P.C0 * P.n) := rfl
    have hX0 : (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR * P.D ≠ 0 :=
      mul_ne_zero (mul_ne_zero hq.ne' hcR_pos.ne') hDpos.ne'
    rw [hR0, div_div_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hX0]
    ring
  have hs5 : 5 * √(P.n : ℝ) ≤ √(P.C0 * P.n) := by
    rw [Real.le_sqrt (by positivity) (mul_nonneg (by linarith [hp.C0_ge]) hnpos.le), mul_pow,
      Real.sq_sqrt hnpos.le]
    nlinarith [hp.C0_ge]
  have hrq : 5 * √(P.n : ℝ) ≤ P.r * ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR) := by
    rw [hrel]
    exact hs5
  -- the lower bound of b_Lip: n^{-ρ} = q⁻¹ ≤ C ℓ^{a_w+1} b_Lip
  have hbl : 1 ≤ (P.n : ℝ) ^ (P.E.ρ : ℝ) * (C * (P.ell ^ P.aw * P.ell) * P.stage.bLip) := by
    have e : C * P.ell ^ (P.aw + 1) * P.stage.bLip = C * (P.ell ^ P.aw * P.ell) * P.stage.bLip := by
      rw [pow_succ]
    rw [e, Real.rpow_neg hnpos.le] at hsh
    have h := mul_le_mul_of_nonneg_left hsh hq.le
    rwa [mul_inv_cancel₀ hq.ne'] at h
  -- the polylogarithmic bound in the variables q = n^ρ, L = ℓ^{a_w}, s = √n
  have e1 : (P.n : ℝ) ^ (2 * (P.E.ρ : ℝ)) = ((P.n : ℝ) ^ (P.E.ρ : ℝ)) ^ 2 := by
    rw [show 2 * (P.E.ρ : ℝ) = (P.E.ρ : ℝ) * 2 by ring, Real.rpow_mul hnpos.le, Real.rpow_two]
  have e2 : (P.n : ℝ) ^ (1 / 2 : ℝ) = √(P.n : ℝ) := (Real.sqrt_eq_rpow _).symm
  have e3 : P.ell ^ (2 * P.aw + 1) = (P.ell ^ P.aw) ^ 2 * P.ell := by ring
  have hpoly : solve_C5 P.toInputs C * ((P.n : ℝ) ^ (P.E.ρ : ℝ)) ^ 2 * ((P.ell ^ P.aw) ^ 2 * P.ell) ≤
      √(P.n : ℝ) := by
    rw [← e1, ← e3, ← e2]
    exact ht
  have hδ : 0 < solve_delta P.A := solve_delta_pos P.A hI.abs
  have hC5 : solve_C5 P.toInputs C * (40 * √2 * solve_delta P.A) =
      solve_Q P.A * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw)) * C :=
    div_mul_cancel₀ _ (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))) hδ).ne'
  have hbF : P.stage.bLip ≤ P.bF := by
    show P.stage.bLip ≤ P.stage.bLip + 3 * P.stage.bng
    linarith [hp.bng_nonneg]
  exact solve_Q_gen hp.r_ge hp.K_ge hbF hp.bLip_pos hq hcR hcc hL1 hℓ hC hrq hbl hC5 hδ hpoly

/-- The absorption at every large `n`: `W M ≤ δ K b_F` by the polylogarithmic bound with exponents `2ρ` and `2a_w+1`
against `n^{1/2}`. -/
theorem solve_eventually_Q (hP : PosSpec) {I : Inputs} (hI : I.Valid) (C : ℝ) (hC : 0 < C)
    (hsh : I.Eventually fun P => (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) ≤ C * P.ell ^ (P.aw + 1) * P.stage.bLip) :
    I.Eventually fun P => solve_Q I.A ≤ solve_delta I.A * (P.K : ℝ) * P.bF := by
  have hlt : 2 * (I.E.ρ : ℝ) + ((2 * I.aw + 1 : ℕ) : ℝ) * I.c1 < 1 / 2 := by
    push_cast
    nlinarith [hI.ρ_lt, hI.c1_pos, mul_nonneg (Nat.cast_nonneg I.aw : (0 : ℝ) ≤ I.aw) hI.c1_pos.le]
  have t := Inputs.eventually_polylog_le (I := I) hI.c1_pos hI.g_pos.le (solve_C5 I C)
    (2 * (I.E.ρ : ℝ)) (1 / 2) (2 * I.aw + 1) hlt
  obtain ⟨N, hN⟩ := ((hP I hI).and hsh).and t
  refine ⟨N, fun n hn G hG => ?_⟩
  obtain ⟨⟨hp, hs⟩, ht⟩ := hN n hn G hG
  exact solve_Q_pt ⟨I, n, G⟩ hI hp C hC hs ht

/-- The peel's constants on the origin's event: `c_max²/ε + 2 (lo C₁ h) κ_f/lam² = (G/R₀)² W M/(K b_F)`, the
peel's `h` cancelling. -/
theorem solve_X_eq (P : Point) (hA : P.A.Valid) (hp : P.Pos) :
    P.peel.cmax ^ 2 / P.peel.ε + 2 * (P.A.lo * P.A.C1 * P.h) * P.peel.κf / P.peel.lam ^ 2 =
      (P.G / P.R0) ^ 2 * solve_Q P.A / ((P.K : ℝ) * P.bF) := by
  have hn1 : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hnpos : (0 : ℝ) < P.n := by linarith
  have hK1 : (1 : ℝ) ≤ P.K := le_trans (by nlinarith [solve_one_le_sqrt_two, hp.r_ge]) hp.K_ge
  have hKpos : (0 : ℝ) < P.K := by linarith
  have hD1 : (0 : ℝ) < P.D1 := by linarith [hp.D1_ge]
  have hρ : 0 ≤ P.A.ρo := solve_rho_nonneg P.A hA
  have hρ1 : (1 + P.A.ρo) ≠ 0 := (by linarith : (0 : ℝ) < 1 + P.A.ρo).ne'
  have hK0 : (P.K : ℝ) ≠ 0 := hKpos.ne'
  have hbF0 : P.bF ≠ 0 := hp.bF_pos.ne'
  have hR0 : P.R0 ≠ 0 := hp.R0_pos.ne'
  have hG0 : P.G ≠ 0 := hp.G_pos.ne'
  have hh0 : P.h ≠ 0 := hp.h_pos.ne'
  have hn0 : (P.n : ℝ) ≠ 0 := hnpos.ne'
  have hD10 : P.D1 ≠ 0 := hD1.ne'
  have hτ0 : P.A.τDen ≠ 0 := hA.τDen_pos.ne'
  have hw0 : P.A.win ≠ 0 := hA.win_pos.ne'
  have hc0 : P.A.cW ≠ 0 := hA.cW_pos.ne'
  have hCB0 : P.A.CB ≠ 0 := hA.CB_pos.ne'
  have hcs0 : P.A.cs ≠ 0 := hA.cs_pos.ne'
  have hcp0 : P.A.cp ≠ 0 := hA.cp_pos.ne'
  have hC10 : P.A.C1 ≠ 0 := hA.C1_pos.ne'
  unfold solve_Q
  simp only [PeelParams.cmax, PeelParams.ε, PeelParams.κf, PeelParams.lam, Point.peel, Point.Ap, Point.η,
    Point.D, Point.τ0]
  field_simp

/-- The oracle's bound at a point: `a_max ≤ √2 ν`. -/
theorem solve_amax_pt (P : Point) (hI : P.toInputs.Valid) (hp : P.Pos) (hRn : (P.n : ℝ) ≤ P.R0 ^ 2)
    (hsq : P.A.abortS / (2 * (P.A.hDen / (P.A.τDen * P.A.CB))) ≤ √(P.n : ℝ)) :
    P.amax ≤ √2 * P.ν := by
  have hn1 : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hnpos : (0 : ℝ) < P.n := by linarith
  have hκ0 : 0 < P.κ := Real.rpow_pos_of_pos hnpos _
  have hκ : P.κ ≤ √(P.n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hI.k_le])
  exact solve_amax_gen P.A.abortS P.G P.R0 P.n P.κ P.A.hDen P.A.τDen P.A.CB P.Λ hI.abs.abortS_pos.le
    hp.G_pos hp.G_le_one hp.R0_pos (by linarith) hκ0 hκ hI.abs.hDen_pos hI.abs.τDen_pos hI.abs.CB_pos hRn hsq

/-- The solve's ratio at a point: `d_good/t_ς^{1/2} ≤ dRatio √K/σ̂`. -/
theorem solve_dgood_ratio (P : Point) (hA : P.A.Valid) (hp : P.Pos)
    (hW : solve_Q P.A ≤ solve_delta P.A * (P.K : ℝ) * P.bF) :
    P.dgood / √P.tς ≤ P.A.dRatio * √(P.K : ℝ) / P.σh := by
  have hK1 : (1 : ℝ) ≤ P.K := le_trans (by nlinarith [solve_one_le_sqrt_two, hp.r_ge]) hp.K_ge
  have hKpos : (0 : ℝ) < P.K := by linarith
  have hKb : 0 < (P.K : ℝ) * P.bF := mul_pos hKpos hp.bF_pos
  have hG := hp.G_pos
  have hR := hp.R0_pos
  have hσ := hp.σh_pos
  have hsK : 0 < √(P.K : ℝ) := Real.sqrt_pos.2 hKpos
  have hX := solve_X_eq P hA hp
  have hG2 : 0 ≤ (P.G / P.R0) ^ 2 := sq_nonneg _
  have hY : (P.G / P.R0) ^ 2 * solve_Q P.A / ((P.K : ℝ) * P.bF) ≤
      (P.G / P.R0) ^ 2 * solve_delta P.A := by
    rw [div_le_iff₀ hKb]
    have h := mul_le_mul_of_nonneg_left hW hG2
    calc (P.G / P.R0) ^ 2 * solve_Q P.A ≤ (P.G / P.R0) ^ 2 * (solve_delta P.A * (P.K : ℝ) * P.bF) := h
      _ = (P.G / P.R0) ^ 2 * solve_delta P.A * ((P.K : ℝ) * P.bF) := by ring
  have hdelta : (P.A.dRatio * P.G / P.R0) ^ 2 =
      (P.A.abortS * P.G / P.R0) ^ 2 + (P.G / P.R0) ^ 2 * solve_delta P.A := by
    unfold solve_delta
    ring
  have hpos : 0 ≤ P.A.dRatio * P.G / P.R0 :=
    div_nonneg (mul_nonneg (by linarith [hA.dRatio_pos]) hG.le) hR.le
  have hdg : P.dgood ≤ P.A.dRatio * P.G / P.R0 := by
    show √(P.amax ^ 2 + P.peel.cmax ^ 2 / P.peel.ε + 2 * (P.A.lo * P.A.C1 * P.h) * P.peel.κf / P.peel.lam ^ 2) ≤
      _
    rw [Real.sqrt_le_left hpos]
    have hamax : P.amax ^ 2 = (P.A.abortS * P.G / P.R0) ^ 2 := rfl
    linarith [hX, hY, hdelta, hamax]
  have hsqt : √P.tς = P.σh * P.G / (P.R0 * √(P.K : ℝ)) := by
    have hsK2 : √(P.K : ℝ) ^ 2 = P.K := Real.sq_sqrt hKpos.le
    have htv : P.tς = (P.σh * P.G / (P.R0 * √(P.K : ℝ))) ^ 2 := by
      show P.σh ^ 2 * P.G ^ 2 / (P.R0 ^ 2 * P.K) = _
      rw [div_pow, mul_pow, mul_pow, hsK2]
    rw [htv, Real.sqrt_sq (div_nonneg (mul_nonneg hσ.le hG.le) (mul_nonneg hR.le hsK.le))]
  rw [hsqt, div_le_iff₀ (div_pos (mul_pos hσ hG) (mul_pos hR hsK))]
  have e : P.A.dRatio * √(P.K : ℝ) / P.σh * (P.σh * P.G / (P.R0 * √(P.K : ℝ))) =
      P.A.dRatio * P.G / P.R0 := by
    field_simp
  rw [e]
  exact hdg

/-- The solve's inequalities at a point of the range. -/
theorem solve_valid_of (P : Point) (hI : P.toInputs.Valid) (hp : P.Pos) (hRn : (P.n : ℝ) ≤ P.R0 ^ 2)
    (hsq : P.A.abortS / (2 * (P.A.hDen / (P.A.τDen * P.A.CB))) ≤ √(P.n : ℝ))
    (hW : solve_Q P.A ≤ solve_delta P.A * (P.K : ℝ) * P.bF) : P.solve.Valid := by
  have hA : P.A.Valid := hI.abs
  have hn1 : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hK1 : (1 : ℝ) ≤ P.K := le_trans (by nlinarith [solve_one_le_sqrt_two, hp.r_ge]) hp.K_ge
  have hKn : 1 ≤ P.K := by exact_mod_cast hK1
  have hG := hp.G_pos
  have hR := hp.R0_pos
  have hσ := hp.σh_pos
  have hD : 0 < P.D := by linarith [hp.D1_ge, hp.D1_le_D]
  have hamax : 0 < P.amax := div_pos (mul_pos hA.abortS_pos hG) hR
  have hdb : 0 ≤ P.dbad := Real.sqrt_nonneg _
  have hne : Set.Nonempty {L : ℕ | 4 * P.t0At L * P.D ^ 2 / (P.A.bsv * P.G) ^ 2 ≤ 2 ^ L} := by
    obtain ⟨L, hL⟩ := solve_exists_L P.tς P.D P.A.bsv P.G P.A.svA P.A.svB
      (by unfold Point.tς; positivity) (by linarith [hA.svA_pos, hA.svB_pos])
    exact ⟨L, hL⟩
  have hν : 0 < P.ν := mul_pos (div_pos (div_pos hG hA.τDen_pos) (mul_pos hA.CB_pos hp.h_pos))
    (Real.sqrt_pos.2 (by positivity))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 1 ≤ P.n
    have := hp.n_ge
    omega
  · exact hKn
  · exact hG
  · exact hD
  · exact hR
  · exact hσ
  · exact hA.bsv_pos
  · exact hA.svA_pos
  · exact hA.svB_pos
  · exact hamax
  · exact hν
  · exact add_pos_of_pos_of_nonneg hamax hdb
  · exact Nat.sInf_mem hne
  · show P.solve0.G2 ^ 2 * (P.A.svA + P.solve0.CLv) ^ 2 / P.solve0.tς ≤
      ((⌈P.solve0.G2 ^ 2 * (P.A.svA + P.solve0.CLv) ^ 2 / P.solve0.tς⌉₊ : ℕ) : ℝ)
    exact Nat.le_ceil _
  · show ((⌊P.solve0.G2 ^ 2 / P.ρv ^ 2⌋₊ : ℕ) : ℝ) ≤ P.solve0.G2 ^ 2 / P.ρv ^ 2
    exact Nat.floor_le (by positivity)
  · show 8 * log (4 * P.ρv ^ 2 / P.solve0.t0) + 8 * log (P.K * (P.n : ℝ) ^ 5) ≤
      ((⌈8 * log (4 * P.ρv ^ 2 / P.solve0.t0)⌉₊ + ⌈8 * log (P.K * (P.n : ℝ) ^ 5)⌉₊ : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil (8 * log (4 * P.ρv ^ 2 / P.solve0.t0)),
      Nat.le_ceil (8 * log (P.K * (P.n : ℝ) ^ 5))]
  · exact solve_amax_pt P hI hp hRn hsq
  · exact solve_dgood_ratio P hA hp hW

/-- `SolveValidSpec`: at every large `n`, uniformly in `G` in the range, the solve's parameters are valid, for every
valid input. -/
theorem solveValid (hP : PosSpec) (hS : SharesSpec) : SolveValidSpec := by
  intro I hI
  obtain ⟨C, hC, hsh⟩ := hS I hI
  have hsh5 : I.Eventually fun P => (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) ≤ C * P.ell ^ (P.aw + 1) * P.stage.bLip :=
    hsh.mono fun P h => h.2.2.2.2
  have hB := ((hP I hI).and (eventually_n_le_R0sq hP hI)).and
    (solve_eventually_le_sqrt I (I.A.abortS / (2 * (I.A.hDen / (I.A.τDen * I.A.CB)))))
  have hQ := solve_eventually_Q hP hI C hC hsh5
  obtain ⟨N, hN⟩ := hB.and hQ
  refine ⟨N, fun n hn G hG => ?_⟩
  obtain ⟨⟨⟨hp, hRn⟩, hsq⟩, hW⟩ := hN n hn G hG
  exact solve_valid_of ⟨I, n, G⟩ hI hp hRn hsq hW

end BcoDim.Main
