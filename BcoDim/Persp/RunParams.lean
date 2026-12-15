/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.RunParams
public import BcoDim.Persp.Levels

/-!
# The arithmetic of one run at the solve's parameters

The five real inequalities of `BcoDim.Persp.Spec.RunParams`, proved under the standing hypotheses `Valid`. The signs
and sizes come from the bounds of `Levels` and from the explicit forms of `β` and `β_M`; the mean square and the exit
are algebra on the step `η_j`, on the run length `N_j` (through the `Nat.ceil` bounds) and on the logarithm `λ'`, and
the level condition bounds the `σ`-terms by `λ ≤ 1/8` and the penalty terms by `Δ₀ ≥ 4`.
-/

@[expose] public section

namespace BcoDim.Persp

/-! ### Generic real facts -/

/-- `qⁿ ≤ 1 + qⁿ⁺¹` for `q ≥ 0`. -/
theorem psRunParams_aux_pow_step (q : ℝ) (hq : 0 ≤ q) (n : ℕ) : q ^ n ≤ 1 + q ^ (n + 1) := by
  rcases le_total q 1 with h | h
  · have h1 : q ^ n ≤ 1 := pow_le_one₀ hq h
    have h2 : 0 ≤ q ^ (n + 1) := pow_nonneg hq _
    linarith
  · have h1 : q ^ n ≤ q ^ (n + 1) := pow_le_pow_right₀ h (Nat.le_succ n)
    have h2 : 0 ≤ q ^ (n + 1) := pow_nonneg hq _
    linarith

/-- The ceiling of `x/a` times `a` is at most `x + a`, for `a > 0` and `x ≥ 0`. -/
theorem psRunParams_aux_ceil_lt_mul (x a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    (⌈x / a⌉₊ : ℝ) * a ≤ x + a := by
  have h := Nat.ceil_lt_add_one (div_nonneg hx ha.le)
  have h2 := mul_le_mul_of_nonneg_right h.le ha.le
  rw [add_mul, div_mul_cancel₀ x ha.ne', one_mul] at h2
  exact h2

/-- `x ≤ ⌈x/a⌉₊ · a` for `a > 0`. -/
theorem psRunParams_aux_le_ceil_mul (x a : ℝ) (ha : 0 < a) : x ≤ (⌈x / a⌉₊ : ℝ) * a := by
  have h := Nat.le_ceil (x / a)
  rwa [div_le_iff₀ ha] at h

/-- `exp (-log (a/e)) = e/a` for `a, e > 0`. -/
theorem psRunParams_aux_exp_neg_log (a e : ℝ) (ha : 0 < a) (he : 0 < e) :
    Real.exp (-Real.log (a / e)) = e / a := by
  rw [Real.exp_neg, Real.exp_log (div_pos ha he), inv_div]

/-- The root step of the exit: with `t ≥ 0`, `t² = 65c` and `17c ≤ D²`, `tD + (D² - 17c)/3 ≤ 2D²`. -/
theorem psRunParams_aux_root (D t c : ℝ) (hD : 0 ≤ D) (ht : 0 ≤ t) (ht2 : t ^ 2 = 65 * c)
    (hc : 17 * c ≤ D ^ 2) : t * D + (D ^ 2 - 17 * c) / 3 ≤ 2 * D ^ 2 := by
  have htD : t ≤ 2 * D := by nlinarith [sq_nonneg D, sq_nonneg t]
  have hprod : 0 ≤ (2 * D - t) * (161 * D / 17 - t) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [hprod, sq_nonneg D]

/-- The sigma terms of the level condition, on real variables: `l = λ`, `c = c_σ`, `e V = η_j V`. -/
theorem psRunParams_aux_sigma_real (l c ω b β e V : ℝ) (hl : 0 < l) (hl8 : l ≤ 1 / 8)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hω1 : ω ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 24) (hEV0 : 0 ≤ e * V) (hEV : e * V ≤ l / 4) :
    2 * (c * l ^ 3) * (ω / l + (b + β) / l ^ 2) + 4 * (c * l ^ 3) / l +
      2 * e * V * (c * l ^ 3) / l ^ 3 + e * V * √(c * l ^ 3) / l ^ 2 ≤ 1 := by
  have hl0 : l ≠ 0 := hl.ne'
  have hl2 : l ^ 2 ≤ 1 / 64 := by nlinarith
  have hcs0 : 0 ≤ c * l ^ 3 := by positivity
  have hs2 : √(c * l ^ 3) ^ 2 = c * l ^ 3 := Real.sq_sqrt hcs0
  have hs0 : 0 ≤ √(c * l ^ 3) := Real.sqrt_nonneg _
  have hT5 : 2 * (c * l ^ 3) * (ω / l + (b + β) / l ^ 2) =
      2 * (c * ω) * l ^ 2 + 2 * c * (l * (b + β)) := by
    field_simp
  have hT6 : 4 * (c * l ^ 3) / l = 4 * c * l ^ 2 := by
    field_simp
  have hT7 : 2 * e * V * (c * l ^ 3) / l ^ 3 = 2 * (e * V) * c := by
    field_simp
  have hT8 : e * V * √(c * l ^ 3) / l ^ 2 ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : (e * V * √(c * l ^ 3)) ^ 2 ≤ (l ^ 2 / 8) ^ 2 := by
      have e1 : (e * V * √(c * l ^ 3)) ^ 2 = (e * V) ^ 2 * (c * l ^ 3) := by
        rw [mul_pow, hs2]
      have h1 : (e * V) ^ 2 ≤ (l / 4) ^ 2 := pow_le_pow_left₀ hEV0 hEV 2
      have h2 : c * l ^ 3 ≤ l ^ 3 := mul_le_of_le_one_left (by positivity) hc1
      have h3 : (e * V) ^ 2 * (c * l ^ 3) ≤ (l / 4) ^ 2 * l ^ 3 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 : (l / 4) ^ 2 * l ^ 3 ≤ (l ^ 2 / 8) ^ 2 := by
        nlinarith [mul_nonneg (pow_nonneg hl.le 4) (by linarith : (0 : ℝ) ≤ 1 - 4 * l)]
      rw [e1]
      linarith
    have hx0 : 0 ≤ e * V * √(c * l ^ 3) := mul_nonneg hEV0 hs0
    have hy0 : 0 ≤ l ^ 2 / 8 := by positivity
    have h5 := (sq_le_sq₀ hx0 hy0).mp hsq
    linarith
  have hcω : c * ω ≤ 1 := by nlinarith
  have hlb0 : 0 ≤ l * (b + β) := mul_nonneg hl.le (by linarith)
  have hlb : l * (b + β) ≤ 1 / 8 * (25 / 24) := by
    nlinarith [mul_le_mul hl8 (by linarith : b + β ≤ 25 / 24) (by linarith) (by norm_num)]
  have b1 : 2 * (c * ω) * l ^ 2 ≤ 2 / 64 := by
    nlinarith [mul_le_mul_of_nonneg_right hcω (sq_nonneg l)]
  have b2 : 2 * c * (l * (b + β)) ≤ 25 / 96 := by
    have := mul_le_of_le_one_left hlb0 hc1
    nlinarith
  have b3 : 4 * c * l ^ 2 ≤ 4 / 64 := by
    have := mul_le_of_le_one_left (sq_nonneg l) hc1
    nlinarith
  have b4 : 2 * (e * V) * c ≤ 1 / 16 := by
    have := mul_le_of_le_one_right hEV0 hc1
    nlinarith
  rw [hT5, hT6, hT7]
  linarith [hT8, b1, b2, b3, b4]

/-! ### Signs and sizes -/

/-- `ε_j ≤ 1` at every level. -/
theorem psRunParams_aux_eps_le_one (P : PSParams) (j : ℕ) : P.ε j ≤ 1 := by
  unfold PSParams.ε
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- `Δ₀ > 0`. -/
theorem psRunParams_aux_Δ0_pos (P : PSParams) (hP : P.Valid) : 0 < P.Δ0 := by
  unfold PSParams.Δ0
  exact Real.sqrt_pos.mpr (div_pos (by positivity) hP.ω_pos)

/-- `V ≥ 18 Δ₀²`: the term `18 Δ₀²` of `V` and the other terms, which are nonnegative. -/
theorem psRunParams_aux_V_ge (P : PSParams) (hP : P.Valid) : 18 * P.Δ0 ^ 2 ≤ P.V := by
  have hR : 0 < P.R := by linarith [hP.R_ge]
  have hh := hP.h_pos
  have hcρ := hP.cρ_pos
  have hcσ := hP.cσ_pos
  have hrest : 0 ≤ 2 * (3 * P.Δ0 + P.Ca) ^ 2 + 120 * (P.d : ℝ) * P.R ^ 2 / P.h ^ 2 +
      120 * (P.K : ℝ) ^ 2 * P.R ^ 2 / (P.cρ * P.h ^ 2) +
      4 * ((P.Z + 1) ^ 2 + (2 + 4 * P.H1) ^ 2 + 4 * (P.HM + 1 / P.h) ^ 2 +
        60 * P.CK ^ 2 * (P.K : ℝ) ^ 2 * P.R ^ 2 / P.h ^ 2) +
      2 * P.Z ^ 2 * (P.K : ℝ) ^ 3 / P.cσ * ((P.HM + 1 / P.h) ^ 2 + (2 + 2 * P.ell * P.H1) ^ 2) := by
    positivity
  unfold PSParams.V
  linarith

/-- `η_j V = ω ε_j/4`. -/
theorem psRunParams_aux_eta_V (P : PSParams) (hP : P.Valid) (j : ℕ) :
    P.η j * P.V = P.ω * P.ε j / 4 := by
  have hV := psLevels_aux_V_pos P hP
  have hV' : P.V ≠ 0 := hV.ne'
  unfold PSParams.η
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
  ring

/-- `η_j > 0`. -/
theorem psRunParams_aux_eta_pos (P : PSParams) (hP : P.Valid) (j : ℕ) : 0 < P.η j := by
  have hV := psLevels_aux_V_pos P hP
  have hε := psLevels_aux_eps_pos P j
  unfold PSParams.η
  exact div_pos (mul_pos hP.ω_pos hε) (by linarith)

/-- `η_j ω ≤ 1`. -/
theorem psRunParams_aux_eta_omega (P : PSParams) (hP : P.Valid) (j : ℕ) : P.η j * P.ω ≤ 1 := by
  have hV := psLevels_aux_V_pos P hP
  have hV18 := psRunParams_aux_V_ge P hP
  have hΔ2 := psLevels_aux_Δ0_sq P hP
  have hV4 : P.η j * (4 * P.V) = P.ω * P.ε j := by
    unfold PSParams.η
    exact div_mul_cancel₀ _ (by positivity)
  have hε1 := psRunParams_aux_eps_le_one P j
  have hε0 := psLevels_aux_eps_pos P j
  have hω0 := hP.ω_pos
  have hω1 := hP.ω_le
  have hωω : P.ω * P.ω ≤ 1 := by nlinarith
  have hkey : P.ω * P.ω * P.ε j ≤ 1 := by nlinarith [mul_nonneg hω0.le hε0.le]
  have h4 : P.η j * P.ω * (4 * P.V) ≤ 1 * (4 * P.V) := by
    have e1 : P.η j * P.ω * (4 * P.V) = P.ω * P.ω * P.ε j := by
      rw [mul_right_comm, hV4]
      ring
    rw [e1, one_mul]
    linarith
  exact le_of_mul_le_mul_right h4 (by linarith)

/-- `log(4Δ₀²/ε_j) > 0`. -/
theorem psRunParams_aux_log_pos (P : PSParams) (hP : P.Valid) (j : ℕ) :
    0 < Real.log (4 * P.Δ0 ^ 2 / P.ε j) := by
  have hε := psLevels_aux_eps_pos P j
  have hε1 := psRunParams_aux_eps_le_one P j
  have hΔ2 := psLevels_aux_Δ0_sq P hP
  apply Real.log_pos
  rw [one_lt_div hε]
  linarith

/-- `Γ > 0`: its third square has the base `Z + 3 + ...`, which is positive. -/
theorem psRunParams_aux_Γ_pos (P : PSParams) (hP : P.Valid) : 0 < P.Γ := by
  have hZ := psLevels_aux_Z_nonneg P hP
  have hH1 := psLevels_aux_H1_nonneg P hP
  have hB1 : 0 ≤ P.B1 := by
    unfold PSParams.B1
    positivity
  have hCK : 0 ≤ P.CK := by linarith [hP.CK_ge]
  have hR : 0 < P.R := by linarith [hP.R_ge]
  have hh := hP.h_pos
  have hcσ := hP.cσ_pos
  have hcρ := hP.cρ_pos
  unfold PSParams.Γ
  apply Real.sqrt_pos.mpr
  positivity

/-- `Q_β ≥ 2 (H_M + 1/h)`: the other terms of `Q_β` are nonnegative. -/
theorem psRunParams_aux_Qβ_ge (P : PSParams) (hP : P.Valid) : 2 * (P.HM + 1 / P.h) ≤ P.Qβ := by
  have hZ := psLevels_aux_Z_nonneg P hP
  have hHM := psLevels_aux_HM_nonneg P hP
  have hR : 0 < P.R := by linarith [hP.R_ge]
  have hh := hP.h_pos
  have hcρ := hP.cρ_pos
  have hcσ := hP.cσ_pos
  have hK : (0 : ℝ) ≤ (P.K : ℝ) := Nat.cast_nonneg _
  have hCK : 0 ≤ P.CK := by linarith [hP.CK_ge]
  have hrest : 0 ≤ 2 * √15 * P.R / P.h + 2 * √15 * P.R * P.K / (P.h * √P.cρ) +
      2 * √15 * P.R * P.CK * P.K / P.h +
      P.Z * (P.K : ℝ) ^ (3 / 2 : ℝ) / √P.cσ * (P.HM + 1 / P.h) := by
    positivity
  unfold PSParams.Qβ
  linarith

/-- `0 ≤ β ≤ 1/24`. -/
theorem psRunParams_aux_beta_bounds (P : PSParams) (hP : P.Valid) : 0 ≤ P.β ∧ P.β ≤ 1 / 24 := by
  have hK := psLevels_aux_K_ge P hP
  have hKpos : (0 : ℝ) < 3 * (P.K : ℝ) := by linarith
  have hω := hP.ω_pos
  have hc := hP.c_pos
  have hω1 := hP.ω_le
  have hc1 := hP.c_le
  rw [psLevels_aux_beta P hP]
  have hωc : P.ω * P.c ≤ 1 := by nlinarith
  constructor
  · positivity
  · rw [div_le_iff₀ hKpos]
    linarith

/-- `0 ≤ β_M ≤ 1/48`: `β_M = (H_M + 1/h) √δ_tr` and `β = √δ_tr Q_β` with `2(H_M + 1/h) ≤ Q_β`. -/
theorem psRunParams_aux_βM_bounds (P : PSParams) (hP : P.Valid) : 0 ≤ P.βM ∧ P.βM ≤ 1 / 48 := by
  have hβ := psRunParams_aux_beta_bounds P hP
  have hQ := psLevels_aux_Qβ_pos P hP
  have hQ2 := psRunParams_aux_Qβ_ge P hP
  have hHM := psLevels_aux_HM_nonneg P hP
  have hh := hP.h_pos
  have hA : 0 ≤ P.HM + 1 / P.h := by positivity
  have hA2 : P.HM + 1 / P.h ≤ P.Qβ / 2 := by linarith
  have hsq : P.β = √P.δtr * P.Qβ := rfl
  have hs0 : 0 ≤ √P.δtr := Real.sqrt_nonneg _
  have key : (P.HM + 1 / P.h) * √P.δtr * P.Qβ = (P.HM + 1 / P.h) * P.β := by
    rw [hsq]
    ring
  have hβ0 := hβ.1
  have h2 : (P.HM + 1 / P.h) * √P.δtr * P.Qβ ≤ (P.β / 2) * P.Qβ := by
    rw [key]
    nlinarith [mul_le_mul_of_nonneg_left hA2 hβ0]
  have h3 := le_of_mul_le_mul_right h2 hQ
  unfold PSParams.βM
  exact ⟨mul_nonneg hA hs0, by linarith [hβ.2]⟩

/-- `ℓ ≥ 2`. -/
theorem psRunParams_aux_ell_ge (P : PSParams) : 2 ≤ P.ell := by
  unfold PSParams.ell
  exact le_max_left _ _

/-- The penalty is nonnegative on `[0, ∞)`. -/
theorem psRunParams_aux_pen_nonneg (P : PSParams) (q : ℝ) (hq : 0 ≤ q) : 0 ≤ P.pen q := by
  unfold PSParams.pen
  have h1 : 0 ≤ q ^ 2 / 2 := by positivity
  have h2 : 0 ≤ q ^ P.ell := pow_nonneg hq _
  linarith

/-- `P'(q) ≤ (2 + ℓ) + ℓ P(q)` on `[0, 2]`. -/
theorem psRunParams_aux_dp (P : PSParams) (q : ℝ) (hq : 0 ≤ q) (hq2 : q ≤ 2) :
    psDP P q ≤ (2 + (P.ell : ℝ)) + (P.ell : ℝ) * P.pen q := by
  have hell := psRunParams_aux_ell_ge P
  have hkey : q ^ (P.ell - 1) ≤ 1 + q ^ P.ell := by
    have h := psRunParams_aux_pow_step q hq (P.ell - 1)
    rwa [show P.ell - 1 + 1 = P.ell by omega] at h
  have hpen : q ^ P.ell ≤ P.pen q := by
    unfold PSParams.pen
    have : 0 ≤ q ^ 2 / 2 := by positivity
    linarith
  have hc : (0 : ℝ) ≤ (P.ell : ℝ) := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hkey hc
  have h2 := mul_le_mul_of_nonneg_left hpen hc
  unfold psDP
  nlinarith

/-! ### The mean square and the exit -/

/-- `log(4Δ₀²/ε_j) ≤ N_j ω η_j`. -/
theorem psRunParams_aux_Nst_ge (P : PSParams) (j : ℕ) (hωη : 0 < P.ω * P.η j) :
    Real.log (4 * P.Δ0 ^ 2 / P.ε j) ≤ (P.Nst j : ℝ) * (P.ω * P.η j) := by
  unfold PSParams.Nst
  exact psRunParams_aux_le_ceil_mul _ _ hωη

/-- `N_j ω η_j ≤ log(4Δ₀²/ε_j) + ω η_j`. -/
theorem psRunParams_aux_Nst_lt (P : PSParams) (j : ℕ) (hωη : 0 < P.ω * P.η j)
    (hlog : 0 ≤ Real.log (4 * P.Δ0 ^ 2 / P.ε j)) :
    (P.Nst j : ℝ) * (P.ω * P.η j) ≤ Real.log (4 * P.Δ0 ^ 2 / P.ε j) + P.ω * P.η j := by
  unfold PSParams.Nst
  exact psRunParams_aux_ceil_lt_mul _ _ hωη hlog

/-- The mean square of Lemma "A run at level j". -/
theorem psMS_cond : PSMSCondSpec := by
  unfold PSMSCondSpec
  intro P j hP hβ2
  have hω := hP.ω_pos
  have hΔ0 := psRunParams_aux_Δ0_pos P hP
  have hη := psRunParams_aux_eta_pos P hP j
  have hηV := psRunParams_aux_eta_V P hP j
  have hε := psLevels_aux_eps_pos P j
  have hlog := psRunParams_aux_log_pos P hP j
  have hD2 : 0 < 4 * P.Δ0 ^ 2 := by positivity
  have hN := psRunParams_aux_Nst_ge P j (mul_pos hω hη)
  have hexp1 : Real.exp (-(P.ω * P.η j * (P.Nst j : ℝ))) ≤
      Real.exp (-Real.log (4 * P.Δ0 ^ 2 / P.ε j)) :=
    Real.exp_le_exp.mpr (by linarith [hN])
  have hexp2 := psRunParams_aux_exp_neg_log (4 * P.Δ0 ^ 2) (P.ε j) hD2 hε
  have hMS1 : Real.exp (-(P.ω * P.η j * (P.Nst j : ℝ))) * P.Δ0 ^ 2 ≤ P.ε j / 4 := by
    have h := mul_le_mul_of_nonneg_right (hexp1.trans_eq hexp2) (sq_nonneg P.Δ0)
    have e : P.ε j / (4 * P.Δ0 ^ 2) * P.Δ0 ^ 2 = P.ε j / 4 := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
      ring
    linarith
  have hMS2 : P.η j * P.V / P.ω = P.ε j / 4 := by
    rw [hηV, div_eq_div_iff hω.ne' (by norm_num)]
    ring
  have hMS3 : P.β ^ 2 / P.ω ^ 2 ≤ P.ε j / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hβ2]
  linarith [hMS1, hMS2, hMS3]

/-- The algebra of the exit of Lemma "A run at level j" on real variables: `D = Δ₀`, `e = ε_j`, `L = L_j`, `lp = λ' = log(4Δ₀²/ε_j)`,
`g = η_j`, `G = Γ`, `n = N_j`. -/
theorem psRunParams_aux_exit_core (D e L lp g G V ω β n : ℝ)
    (hD : 0 < D) (he : 0 < e) (hg : 0 < g) (hω : 0 < ω) (hV : 0 < V) (hβ0 : 0 ≤ β)
    (hgω : g * ω ≤ 1) (hgV : g * V = ω * e / 4) (hG0 : 0 ≤ G) (hGD : g * G ≤ D)
    (hlp0 : 0 ≤ lp) (hL : L = lp + 1) (hn0 : 0 ≤ n) (hnl : n * (ω * g) ≤ lp + ω * g)
    (hX : L * (17 * e * L + 16 * g * G * D + g ^ 2 * G ^ 2) ≤ D ^ 2)
    (hD' : e * L / 4 + 9 * β * D * L / ω ≤ D ^ 2) :
    D ^ 2 + n * (g ^ 2 * V + 8 * g * β * D) +
        √(2 * (n * (128 * g ^ 2 * V * D ^ 2 + 2 * g ^ 4 * G ^ 2 * V)) * lp) +
        (8 * g * G * D + g ^ 2 * G ^ 2) * lp / 3 ≤ 4 * D ^ 2 := by
  have hL0 : 0 ≤ L := by linarith
  have hlp_le : lp ≤ L := by linarith
  have hωg1 : ω * g ≤ 1 := by linarith [mul_comm g ω]
  have hnl1 : n * (ω * g) ≤ L := by linarith
  have hgG0 : 0 ≤ g * G := mul_nonneg hg.le hG0
  have hQ0 : 0 ≤ n * g ^ 2 * V := by positivity
  -- F3: n g² V ≤ L e / 4
  have hF3 : n * g ^ 2 * V ≤ L * e / 4 := by
    have hgV0 : 0 ≤ g * V := by positivity
    have h1 : ω * (n * g ^ 2 * V) ≤ ω * (L * e / 4) := by
      calc ω * (n * g ^ 2 * V) = (n * (ω * g)) * (g * V) := by ring
        _ ≤ L * (g * V) := mul_le_mul_of_nonneg_right hnl1 hgV0
        _ = ω * (L * e / 4) := by rw [hgV]; ring
    exact le_of_mul_le_mul_left h1 hω
  -- F4: 8 β D (n g) ≤ 9 β D L / ω
  have hF4 : 8 * β * D * (n * g) ≤ 9 * β * D * L / ω := by
    rw [le_div_iff₀ hω]
    have h8 : 0 ≤ 8 * β * D := by positivity
    have h9 : 0 ≤ β * D * L := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hnl1 h8]
  -- A: the mean square part
  have hA : D ^ 2 + n * (g ^ 2 * V + 8 * g * β * D) ≤ 2 * D ^ 2 := by
    nlinarith [hF3, hF4, hD']
  -- B: the square root
  have ht0 : 0 ≤ √(65 * (e * L ^ 2)) := Real.sqrt_nonneg _
  have ht2 : √(65 * (e * L ^ 2)) ^ 2 = 65 * (e * L ^ 2) := Real.sq_sqrt (by positivity)
  have harg : 2 * (n * (128 * g ^ 2 * V * D ^ 2 + 2 * g ^ 4 * G ^ 2 * V)) * lp =
      (256 * D ^ 2 + 4 * G ^ 2 * g ^ 2) * (n * g ^ 2 * V) * lp := by
    ring
  have hcoef : 0 ≤ 256 * D ^ 2 + 4 * G ^ 2 * g ^ 2 := by positivity
  have hQlp : (n * g ^ 2 * V) * lp ≤ (L * e / 4) * L := by
    calc (n * g ^ 2 * V) * lp ≤ (n * g ^ 2 * V) * L := mul_le_mul_of_nonneg_left hlp_le hQ0
      _ ≤ (L * e / 4) * L := mul_le_mul_of_nonneg_right hF3 hL0
  have hsqG : G ^ 2 * g ^ 2 ≤ D ^ 2 := by
    have h := pow_le_pow_left₀ hgG0 hGD 2
    nlinarith [h]
  have hEL : 0 ≤ e * L ^ 2 := by positivity
  have harg3 : (256 * D ^ 2 + 4 * G ^ 2 * g ^ 2) * ((L * e / 4) * L) ≤
      65 * (e * L ^ 2) * D ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hsqG hEL]
  have harg4 : 2 * (n * (128 * g ^ 2 * V * D ^ 2 + 2 * g ^ 4 * G ^ 2 * V)) * lp ≤
      65 * (e * L ^ 2) * D ^ 2 := by
    rw [harg]
    have h := mul_le_mul_of_nonneg_left hQlp hcoef
    nlinarith [h, harg3]
  have hsqrt : √(2 * (n * (128 * g ^ 2 * V * D ^ 2 + 2 * g ^ 4 * G ^ 2 * V)) * lp) ≤
      √(65 * (e * L ^ 2)) * D := by
    rw [Real.sqrt_le_left (mul_nonneg ht0 hD.le), mul_pow, ht2]
    exact harg4
  -- C: the cubic part and the root
  have hcs : 17 * (e * L ^ 2) ≤ D ^ 2 := by
    have h1 : 0 ≤ L * (16 * g * G * D + g ^ 2 * G ^ 2) := mul_nonneg hL0 (by positivity)
    nlinarith [hX, h1]
  have hroot := psRunParams_aux_root D (√(65 * (e * L ^ 2))) (e * L ^ 2) hD.le ht0 ht2 hcs
  have hcub : (8 * g * G * D + g ^ 2 * G ^ 2) * lp ≤ D ^ 2 - 17 * (e * L ^ 2) := by
    have hc0 : 0 ≤ 8 * g * G * D + g ^ 2 * G ^ 2 := by positivity
    have h1 : (8 * g * G * D + g ^ 2 * G ^ 2) * lp ≤ (8 * g * G * D + g ^ 2 * G ^ 2) * L :=
      mul_le_mul_of_nonneg_left hlp_le hc0
    have h2 : 0 ≤ g * G * D * L := by positivity
    have h3 : 0 ≤ L * (16 * g * G * D + g ^ 2 * G ^ 2) := mul_nonneg hL0 (by positivity)
    nlinarith [hX, h1, h2, h3]
  linarith [hA, hsqrt, hcub, hroot]

/-- The exit of Lemma "A run at level j". -/
theorem psExit_cond : PSExitCondSpec := by
  unfold PSExitCondSpec
  intro P j hP hG hX hD
  have hΔ0 := psRunParams_aux_Δ0_pos P hP
  have hε := psLevels_aux_eps_pos P j
  have hη := psRunParams_aux_eta_pos P hP j
  have hω := hP.ω_pos
  have hV := psLevels_aux_V_pos P hP
  have hlog := psRunParams_aux_log_pos P hP j
  have hD2 : 0 < 4 * P.Δ0 ^ 2 := by positivity
  have hGpos := psRunParams_aux_Γ_pos P hP
  have hβ := psRunParams_aux_beta_bounds P hP
  have hnl := psRunParams_aux_Nst_lt P j (mul_pos hω hη) hlog.le
  refine ⟨hlog, psRunParams_aux_exp_neg_log _ _ hD2 hε, ?_⟩
  exact psRunParams_aux_exit_core P.Δ0 (P.ε j) (P.Lg j) (Real.log (4 * P.Δ0 ^ 2 / P.ε j))
    (P.η j) P.Γ P.V P.ω P.β (P.Nst j : ℝ) hΔ0 hε hη hω hV hβ.1
    (psRunParams_aux_eta_omega P hP j) (psRunParams_aux_eta_V P hP j) hGpos.le hG hlog.le rfl
    (Nat.cast_nonneg _) hnl hX hD

/-! ### The penalty and the level condition -/

/-- The penalty bound of Theorem "The solve" on `[0, 2]`. -/
theorem psDP_bound : PSDPSpec := by
  unfold PSDPSpec
  intro P hP q hq
  exact ⟨psRunParams_aux_pen_nonneg P q hq.1, psRunParams_aux_dp P q hq.1 hq.2⟩

/-- The `σ`-terms of the level condition are at most `1`. -/
theorem psRunParams_aux_sigma_block (P : PSParams) (hP : P.Valid) (j : ℕ)
    (hε : P.ε j ≤ 1 / (P.K : ℝ)) :
    2 * P.σ * (P.ω / P.lam + (P.b + P.β) / P.lam ^ 2) + 4 * P.σ / P.lam +
      2 * P.η j * P.V * P.σ / P.lam ^ 3 + P.η j * P.V * √P.σ / P.lam ^ 2 ≤ 1 := by
  have hK := psLevels_aux_K_ge P hP
  have hlam : 0 < P.lam := psLevels_aux_lam_pos P hP
  have hlam8 : P.lam ≤ 1 / 8 := by
    unfold PSParams.lam
    exact one_div_le_one_div_of_le (by norm_num) hK
  have hV := psLevels_aux_V_pos P hP
  have hβ := psRunParams_aux_beta_bounds P hP
  have hω1 := hP.ω_le
  have hω0 := hP.ω_pos.le
  have hε0 := psLevels_aux_eps_pos P j
  have hEV0 : 0 ≤ P.η j * P.V :=
    mul_nonneg (psRunParams_aux_eta_pos P hP j).le hV.le
  have hEV : P.η j * P.V ≤ P.lam / 4 := by
    rw [psRunParams_aux_eta_V P hP j]
    have h1 : P.ω * P.ε j ≤ P.ε j := mul_le_of_le_one_left hε0.le hω1
    unfold PSParams.lam
    linarith
  have hσ : P.σ = P.cσ * P.lam ^ 3 := rfl
  rw [hσ]
  exact psRunParams_aux_sigma_real P.lam P.cσ P.ω P.b P.β (P.η j) P.V hlam hlam8
    hP.cσ_pos.le hP.cσ_le hω1 hP.b_pos.le hP.b_le hβ.1 hβ.2 hEV0 hEV

/-- The `ℓ`-terms of the level condition: `2 + ℓ (1 + ωZ + b + β + 2 Z₊) ≤ 2 + 3ℓ Z₊`. -/
theorem psRunParams_aux_ell_block (P : PSParams) (hP : P.Valid) :
    (2 + (P.ell : ℝ)) + (P.ell : ℝ) * (P.ω * (P.lam + 3 * P.Δ0) + P.b + P.β) +
      2 * (P.ell : ℝ) * (P.lam + 4 * P.Δ0) ≤ 2 + 3 * (P.ell : ℝ) * P.Zp := by
  have hZp : P.Zp = P.lam + 4 * P.Δ0 := by
    unfold PSParams.Zp PSParams.Z
    ring
  rw [hZp]
  have hell : (0 : ℝ) ≤ (P.ell : ℝ) := Nat.cast_nonneg _
  have hlam := psLevels_aux_lam_pos P hP
  have hΔ0 := psRunParams_aux_Δ0_pos P hP
  have hΔ2 := psLevels_aux_Δ0_sq P hP
  have hΔ4 : 4 ≤ P.Δ0 := by nlinarith
  have hω1 := hP.ω_le
  have hZ0 : 0 ≤ P.lam + 3 * P.Δ0 := by linarith
  have hωZ : P.ω * (P.lam + 3 * P.Δ0) ≤ P.lam + 3 * P.Δ0 := mul_le_of_le_one_left hZ0 hω1
  have hb := hP.b_le
  have hβ := (psRunParams_aux_beta_bounds P hP).2
  have hk : 0 ≤ (P.ell : ℝ) * (P.lam + 4 * P.Δ0 - 1 - (P.ω * (P.lam + 3 * P.Δ0) + P.b + P.β)) := by
    apply mul_nonneg hell
    linarith
  nlinarith [hk]

/-- The level condition of Lemma "Levels of a run". -/
theorem psLevel_cond : PSLevelCondSpec := by
  unfold PSLevelCondSpec
  intro P j hP hε
  have hsig := psRunParams_aux_sigma_block P hP j hε
  have hβM := psRunParams_aux_βM_bounds P hP
  have hell := psRunParams_aux_ell_block P hP
  linarith [hsig, hβM.2, hell]

/-- The signs and sizes of the solve's constants. -/
theorem psParam_pos : PSParamPosSpec := by
  unfold PSParamPosSpec
  intro P hP
  have hK := psLevels_aux_K_ge P hP
  have hKpos : (0 : ℝ) < P.K := by linarith
  have hlam := psLevels_aux_lam_pos P hP
  have hβ := psRunParams_aux_beta_bounds P hP
  have hβM := psRunParams_aux_βM_bounds P hP
  refine ⟨hlam, ?_, ?_, psRunParams_aux_Δ0_pos P hP, psLevels_aux_V_pos P hP,
    psRunParams_aux_Γ_pos P hP, psLevels_aux_Δ0_sq P hP, hβ.1, hβ.2, hβM.1, hβM.2, ?_⟩
  · unfold PSParams.ρ
    exact div_pos hP.cρ_pos (pow_pos hKpos 2)
  · unfold PSParams.σ
    exact mul_pos hP.cσ_pos (pow_pos hlam 3)
  · intro j
    exact ⟨psLevels_aux_eps_pos P j, psRunParams_aux_eps_le_one P j,
      psRunParams_aux_eta_pos P hP j, psRunParams_aux_eta_omega P hP j,
      psRunParams_aux_eta_V P hP j⟩

end BcoDim.Persp
