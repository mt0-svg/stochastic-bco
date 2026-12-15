/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Spec.SolveRegime
public import BcoDim.PMain.SolveRegime.Basic
public import BcoDim.PMain.SolveRegime.Gamma
public import BcoDim.PMain.SolveRegime.Conds

/-!
# The solve's regime at every large dimension

`BcoDim.PMain.solveRegime : SolveRegimeSpec` (Proposition 6.4 of the paper, Proposition "The regime of the solve"), with
`d₀ = 2²⁰`. With `s = d^{1/20} ≥ 2`, the hypotheses give `log K ≤ 20 s`, `log R ≤ 40 s`, `log(1/h) ≤ s` and
`K² ≤ s² R²`; then `1 ≤ t ≤ 460 s` and `ℓ ≤ 1416 s` (BcoDim/PMain/SolveRegime/Conds.lean), `Γ ≤ 7 t V^{1/2}`
(BcoDim/PMain/SolveRegime/Gamma.lean, which needs `2 t ≤ d`, the one use of `d ≥ 2²⁰`), the levels
(BcoDim/PMain/SolveRegime/Basic.lean), and the four conditions follow, the bound of `η_{j₀} Γ` keeping
`V ≥ 120 d R²/h²`.

Junk values: none beyond those of `PSParams`, positive under `Valid`.
-/

@[expose] public section

namespace BcoDim.PMain.SolveRegimeAux

open Real

/-- `ε_{j₀} K ≤ c/2` from `2 (1 + 6 j₁) K/c ≤ 2^{j₀}`. -/
theorem eps_j0 {K c : ℝ} {j1 j0 : ℕ} (hK : 0 < K) (hc : 0 < c)
    (h : 2 * (1 + 6 * (j1 : ℝ)) * (K / c) ≤ 2 ^ j0) : (2 : ℝ)⁻¹ ^ j0 * K ≤ c / 2 := by
  have hp : (0 : ℝ) < 2 ^ j0 := by positivity
  rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ hp]
  have hj : (0 : ℝ) ≤ j1 := Nat.cast_nonneg _
  have hKc : 0 < K / c := div_pos hK hc
  have h1 : 2 * (K / c) ≤ 2 ^ j0 := le_trans (by nlinarith) h
  have e : K = c * (K / c) := by field_simp
  have h2 : c * (2 * (K / c)) ≤ c * 2 ^ j0 := mul_le_mul_of_nonneg_left h1 hc.le
  linarith

/-- `L_{j} ≤ 124 + 2 log K` at the constants, when `2^{j} ≤ 2 (K/c)²`. -/
theorem Lg_top {Δ0 K c : ℝ} {j : ℕ} (hΔ0 : Δ0 ^ 2 = 55 * 10 ^ 12) (hc : c = 1 / 10 ^ 11) (hK : 1 ≤ K)
    (hj : (2 : ℝ) ^ j ≤ 2 * (K / c) ^ 2) : log (4 * Δ0 ^ 2 / (2 : ℝ)⁻¹ ^ j) + 1 ≤ 124 + 2 * log K := by
  subst hc
  rw [hΔ0]
  have hK0 : 0 < K := by linarith
  have e : 4 * (55 * 10 ^ 12) / (2 : ℝ)⁻¹ ^ j = 220 * 10 ^ 12 * 2 ^ j := by
    rw [inv_pow, div_inv_eq_mul]; ring
  rw [e]
  have h1 : 220 * 10 ^ 12 * (2 : ℝ) ^ j ≤ 2 ^ 122 * K ^ 2 := by
    have a : 220 * 10 ^ 12 * (2 : ℝ) ^ j ≤ 220 * 10 ^ 12 * (2 * (K / (1 / 10 ^ 11)) ^ 2) :=
      mul_le_mul_of_nonneg_left hj (by norm_num)
    have e2 : 220 * 10 ^ 12 * (2 * (K / (1 / 10 ^ 11)) ^ 2) = 440 * 10 ^ 34 * K ^ 2 := by
      field_simp; ring
    have b : (440 * 10 ^ 34 : ℝ) ≤ 2 ^ 122 := by norm_num
    nlinarith [sq_nonneg K]
  have h2 := Real.log_le_log (by positivity) h1
  have e3 : log (2 ^ 122 * K ^ 2) = 122 * log 2 + 2 * log K := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have := log_two_le_one
  linarith

/-- `V ≥ s⁴` from `V ≥ 120 d R²/h²`, `d = s²⁰`, `R ≥ 1 ≥ h > 0`. -/
theorem V_ge_s4 {V d R h s : ℝ} (hV : 120 * d * R ^ 2 / h ^ 2 ≤ V) (hd : d = s ^ 20) (hs : 1 ≤ s)
    (hR : 1 ≤ R) (hh : 0 < h) (hh1 : h ≤ 1) : s ^ 4 ≤ V := by
  have hRh : 1 ≤ R ^ 2 / h ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : h ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have e : 120 * d * R ^ 2 / h ^ 2 = 120 * d * (R ^ 2 / h ^ 2) := by ring
  have hs4 : s ^ 4 ≤ s ^ 20 := pow_le_pow_right₀ hs (by norm_num)
  have hd1 : 0 ≤ d := by rw [hd]; positivity
  have a := mul_le_mul_of_nonneg_left hRh hd1
  rw [← hd] at hs4
  linarith

end BcoDim.PMain.SolveRegimeAux

namespace BcoDim.PMain

open Real BcoDim.Persp BcoDim.PMain.SolveRegimeAux

/-- **The solve's regime at every large dimension** (Proposition 6.4 of the paper), with `d₀ = 2²⁰`. -/
theorem solveRegime : SolveRegimeSpec := by
  refine ⟨2 ^ 20, fun P hC hV hd0 hKd hRd hh hKR => ?_⟩
  obtain ⟨htab, hcσ, hCK, hCE, hCm, hβB, hγ⟩ := hC
  have hω := htab.ω_eq
  have hc := htab.c_eq
  have hcρ := htab.cρ_eq
  have hCa := htab.Ca_eq
  have hK8 : (8 : ℝ) ≤ P.K := by exact_mod_cast hV.K_ge
  have hK1 : (1 : ℝ) ≤ P.K := by linarith
  have hK0 : (0 : ℝ) < P.K := by linarith
  have hR1 := hV.R_ge
  have hh0 := hV.h_pos
  have hh1 := hV.h_le
  have hω0 : 0 < P.ω := hV.ω_pos
  have hc0 : 0 < P.c := hV.c_pos
  have hcρ0 : 0 < P.cρ := hV.cρ_pos
  have hcσ0 : 0 < P.cσ := hV.cσ_pos
  -- the scale `s = d^{1/20}`
  have hdR : (2 : ℝ) ^ 20 ≤ P.d := by exact_mod_cast hd0
  obtain ⟨hs2, hds, hd10, hlogd⟩ := dpow hdR
  generalize hs : (P.d : ℝ) ^ (1 / 20 : ℝ) = s at hs2 hds hd10 hlogd hh
  rw [hd10] at hKR
  have hs1 : 1 ≤ s := by linarith
  -- the logarithms
  have hlogK : log P.K ≤ 20 * s := (Real.log_le_log hK0 hKd).trans hlogd
  have hlogR : log P.R ≤ 40 * s := by
    have := Real.log_le_log (by linarith) hRd
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hlogh : -log P.h ≤ s := by
    have := (Real.le_log_iff_exp_le hh0).2 hh
    linarith
  -- `Δ₀`, `Z`, `H_M + 1/h`
  have hΔ0e : P.Δ0 = √(55 * 10 ^ 12) := by
    show √((6 * P.Ca ^ 2 + 16) / P.ω) = _
    rw [hCa, hω]
    norm_num
  have hΔ0sq : P.Δ0 ^ 2 = 55 * 10 ^ 12 := by rw [hΔ0e, Real.sq_sqrt (by norm_num)]
  have hΔ0lo : 7 * 10 ^ 6 ≤ P.Δ0 := by
    rw [hΔ0e, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hΔ0hi : P.Δ0 ≤ 8 * 10 ^ 6 := by
    rw [hΔ0e, Real.sqrt_le_left (by norm_num)]; norm_num
  have hZe : P.Z = 1 / (P.K : ℝ) + 3 * P.Δ0 := rfl
  have hlam0 : 0 < 1 / (P.K : ℝ) := one_div_pos.2 hK0
  have hlam1 : 1 / (P.K : ℝ) ≤ 1 := by rw [div_le_one hK0]; exact hK1
  have hZ1 : 1 ≤ P.Z := by rw [hZe]; linarith
  have hZ2 : P.Z ≤ 3 * 10 ^ 7 := by rw [hZe]; linarith
  have hMe : P.HM + 1 / P.h = 35 / 4 / P.h + 3 / 2 + 1 / P.h := by
    show 5 / 2 * (P.CE + P.Cm) / P.h + P.βB + 1 / P.h = _
    rw [hCE, hCm, hβB]
    norm_num
  have h1h : 1 ≤ 1 / P.h := by rw [le_div_iff₀ hh0]; linarith
  have hM1 : 1 ≤ P.HM + 1 / P.h := by
    rw [hMe]
    have : 0 < 35 / 4 / P.h := by positivity
    linarith
  have hM : P.HM + 1 / P.h ≤ 12 / P.h := by
    rw [hMe]
    have e : 12 / P.h = 35 / 4 / P.h + 1 / P.h + 9 / 4 * (1 / P.h) := by ring
    rw [e]
    linarith
  -- `Q_β` and `t`
  have hk32 : (P.K : ℝ) ^ (3 / 2 : ℝ) ≤ (P.K : ℝ) ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num : (3 / 2 : ℝ) ≤ 2)
    rwa [Real.rpow_two] at this
  have hk0 : 0 ≤ (P.K : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hK0.le _
  have hsρ : √P.cρ = 8 / 10 ^ 6 := by rw [hcρ, Real.sqrt_sq (by norm_num)]
  have hsσ : √P.cσ = 1 := by rw [hcσ, Real.sqrt_one]
  have hQ : 1 ≤ P.Qβ ∧ P.Qβ ≤ 10 ^ 9 * P.R * (P.K : ℝ) ^ 2 / P.h :=
    qβ_bounds hR1 hK1 hh0 (by linarith) hZ2 hM1 hM hk0 hk32 hCK hsρ hsσ
  have hQ0 : 0 < P.Qβ := by linarith [hQ.1]
  have ht : 1 ≤ P.t ∧ P.t ≤ 460 * s :=
    t_bounds hω hc hK1 hQ.1 hQ.2 hR1 hh0 hlogK hlogR hlogh hs1
  have h2td : 2 * P.t ≤ P.d := by
    rw [hds]
    have h19 : (2 : ℝ) ^ 19 ≤ s ^ 19 := pow_le_pow_left₀ (by norm_num) hs2 19
    have a := mul_le_mul_of_nonneg_left h19 (by linarith : (0 : ℝ) ≤ s)
    have e : s ^ 20 = s * s ^ 19 := by ring
    linarith [ht.2]
  -- `B₁`, `H₁`, `ℓ`
  have hsqt : 1 ≤ √P.t := by
    rw [Real.le_sqrt (by norm_num) (by linarith [ht.1])]; linarith [ht.1]
  have hB1e : P.B1 = 4 + 3 * √P.t := rfl
  have hB10 : 0 ≤ P.B1 := by rw [hB1e]; positivity
  have hB17 : P.B1 ≤ 7 * √P.t := by rw [hB1e]; linarith
  have hH := H1_bounds (B2 := P.B2) (H1 := P.H1) hCE hγ hβB rfl rfl hh0 hh1 ht.1 ht.2 hlogh hs1
  have hH0 : 0 ≤ P.H1 := by linarith [hH.1]
  have hell := ell_bounds (H1 := P.H1) (ell := P.ell) rfl hH.1
  have hellu : (P.ell : ℝ) ≤ 1416 * s := by linarith [hH.2.2.2, hell.2]
  have hX := X_bound (L := (P.ell : ℝ)) (H1 := P.H1) (h := P.h) (by linarith [hell.1]) hellu hH.2.1
    hH.2.2.1 hH0 hh0 hh1 hs1
  -- `V` and `Γ`
  have hVge : 120 * (P.d : ℝ) * P.R ^ 2 / P.h ^ 2 ≤ P.V :=
    V_ge (Δ0 := P.Δ0) (Ca := P.Ca) (d := P.d) (R := P.R) (h := P.h) (K := P.K) (Z := P.Z) (H1 := P.H1)
      (CK := P.CK) (cρ := P.cρ) (cσ := P.cσ) (L := P.ell) (M := P.HM + 1 / P.h) hcρ0 hcσ0 hK0.le
  have hV4 : s ^ 4 ≤ P.V := V_ge_s4 hVge hds hs1 hR1 hh0 hh1
  have hVpos : 0 < P.V := lt_of_lt_of_le (by positivity) hV4
  have hΓ : P.Γ ≤ 7 * P.t * √P.V :=
    gamma_le (Δ0 := P.Δ0) (Ca := P.Ca) (d := P.d) (R := P.R) (h := P.h) (B1 := P.B1) (t := P.t) (K := P.K)
      (Z := P.Z) (H1 := P.H1) (CK := P.CK) (cρ := P.cρ) (cσ := P.cσ) (L := P.ell) (M := P.HM + 1 / P.h)
      h2td hB10 hB17 ht.1 hK0.le hZ1 hH0 hcρ0 hcσ0 (by linarith [hell.1])
  have hΓ0 : 0 ≤ P.Γ := Real.sqrt_nonneg _
  -- the levels
  have hu : (2 : ℝ) ^ 20 ≤ P.K / P.c := by
    rw [hc, le_div_iff₀ (by norm_num)]; norm_num; linarith
  obtain ⟨hj, hj0, hj1⟩ := levels (K := (P.K : ℝ)) (c := P.c) hu (j1 := P.j1) (j0 := P.j0) rfl rfl
  have hεK : P.ε P.j0 * P.K ≤ P.c / 2 := eps_j0 hK0 hc0 hj0
  have hε0 : 0 < P.ε P.j0 := by show 0 < (2 : ℝ)⁻¹ ^ P.j0; positivity
  have hε1 : P.ε P.j0 ≤ 1 := by
    show (2 : ℝ)⁻¹ ^ P.j0 ≤ 1; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hε10 : 0 < P.ε P.j1 := by show 0 < (2 : ℝ)⁻¹ ^ P.j1; positivity
  have hεj : P.ε P.j1 ≤ P.ε P.j0 := by
    show (2 : ℝ)⁻¹ ^ P.j1 ≤ (2 : ℝ)⁻¹ ^ P.j0
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj.le
  -- `L_{j₀}` and `L_{j₁}`
  have hA : (1 : ℝ) ≤ 4 * P.Δ0 ^ 2 := by rw [hΔ0sq]; norm_num
  have hlogA : log (4 * P.Δ0 ^ 2) ≤ 48 := by
    rw [hΔ0sq]
    exact (log_le_of_le_two_pow 48 (by norm_num) (by norm_num)).trans (by norm_num)
  have hlogA0 : 0 ≤ log (4 * P.Δ0 ^ 2) := Real.log_nonneg hA
  have hεLg2 : P.ε P.j0 * P.Lg P.j0 ^ 2 ≤ 4810 := by
    have a := eps_mul_Lg_sq_le hA hε0 hε1
    have b : (log (4 * P.Δ0 ^ 2) + 1) ^ 2 ≤ 49 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    show P.ε P.j0 * (log (4 * P.Δ0 ^ 2 / P.ε P.j0) + 1) ^ 2 ≤ 4810
    linarith
  have hεLg : P.ε P.j0 * P.Lg P.j0 ≤ 50 := by
    have a := eps_mul_Lg_le hA hε0 hε1
    show P.ε P.j0 * (log (4 * P.Δ0 ^ 2 / P.ε P.j0) + 1) ≤ 50
    linarith
  have hLg0 : 0 ≤ P.Lg P.j0 := by
    have := one_le_Lg hA hε0 hε1
    show 0 ≤ log (4 * P.Δ0 ^ 2 / P.ε P.j0) + 1
    linarith
  have hLg01 : P.Lg P.j0 ≤ P.Lg P.j1 := Lg_anti (by linarith) hε10 hεj
  have hLg1 : P.Lg P.j1 ≤ 124 + 2 * log P.K := Lg_top hΔ0sq hc hK1 hj1
  have hLgs : P.Lg P.j0 ≤ 164 * s := by linarith
  -- `η_{j₀} Γ`
  have hρ := rho_le (η := P.η P.j0) (Γ := P.Γ) (V := P.V) rfl hΓ hV4 hω0 hε1 ht.2 hs1 hΓ0
  have hη0 : 0 ≤ P.η P.j0 := by
    show 0 ≤ P.ω * P.ε P.j0 / (4 * P.V)
    exact div_nonneg (mul_nonneg hω0.le hε0.le) (by linarith)
  have hρ0 : 0 ≤ P.η P.j0 * P.Γ := mul_nonneg hη0 hΓ0
  -- `β`
  have hβ : P.β = P.ω * P.c / (3 * P.K) := by
    show √((P.ω * P.c / (3 * P.K * P.Qβ)) ^ 2) * P.Qβ = _
    rw [Real.sqrt_sq (div_nonneg (mul_nonneg hω0.le hc0.le) (by positivity))]
    field_simp
  -- the four conditions
  have hCj : P.η P.j0 * P.Z * (1 + (P.ell : ℝ) ^ 2 * P.H1) ≤ P.cσ * P.lam ^ 3 := by
    rw [hcσ]
    exact cond_C (η := P.η P.j0) (ε := P.ε P.j0) (V := P.V) rfl hω hc hVge hεK hε0.le (by linarith) hZ2
      (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hH0)) hX hKR hds hs1 hK0 hR1 hh0
  have hGj : P.η P.j0 * P.Γ ≤ P.Δ0 := by
    have a : P.η P.j0 * P.Γ ≤ P.η P.j0 * P.Γ * s := le_mul_of_one_le_right hρ0 hs1
    rw [hω] at hρ
    have b : (805 : ℝ) * (4 / 10 ^ 6) ^ 2 ≤ 7 * 10 ^ 6 := by norm_num
    linarith
  have hXj := cond_X hLg0 hεLg2 hLgs hρ0 hρ hω hΔ0lo hΔ0hi hs1
  have hDj := cond_D hεLg hβ hLg1 hK8 hω0 hc hΔ0lo hΔ0hi
  exact ⟨hj, hCj, hGj, hXj, hDj⟩

end BcoDim.PMain
