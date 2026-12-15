/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import BcoDim.PMain.SolveRegime.Basic

/-!
# The solve's regime: the sizes and the four conditions on real variables

Proposition 6.4 of the paper, at the solve's constants (`ω = (4·10⁻⁶)²`, `c = 10⁻¹¹`, `c_ρ = (8·10⁻⁶)²`,
`c_σ = 1`, `C_a = 12`, `C_K = 1`, `C_E = 2`, `C_m = 3/2`, `β_B = 3/2`, `γ_max = 1`), with `s = d^{1/20}`:

* the sizes: `Q_β ≤ 10⁹ R K²/h`, `1 ≤ t ≤ 460 s` (from `log K ≤ 20 s`, `log R ≤ 40 s`, `log(1/h) ≤ s`),
  `H₁ h ≤ B₂ + 7/2 ≤ 706 s`, `log H₁ ≤ 707 s`, `(1 + ℓ² H₁) h² ≤ 16·10⁸ s³`;
* (C_{j₀}) from `η_{j₀} ≤ ω c h²/(8 K · 120 d R²)` and `K² ≤ s² R²`;
* `η_{j₀} Γ s ≤ 805 ω` from `Γ ≤ 7 t V^{1/2}` and `V ≥ s⁴`, which gives (G_{j₀}) and (X_{j₀});
* (D') from `β = ω c/(3K)` and `L_{j₁} ≤ 124 + 2 log K`.

The statements carry the expressions of BcoDim/Persp/Spec/Params.lean on real variables.

Junk values: every division and logarithm is at a positive argument fixed by the hypotheses.
-/

@[expose] public section

namespace BcoDim.PMain.SolveRegimeAux

open Real

/-- `d = s²⁰`, `d^{1/10} = s²`, `s ≥ 2` and `log d ≤ 20 s` for `s = d^{1/20}`, `d ≥ 2²⁰`. -/
theorem dpow {d : ℝ} (hd : 2 ^ 20 ≤ d) :
    2 ≤ d ^ (1 / 20 : ℝ) ∧ d = (d ^ (1 / 20 : ℝ)) ^ 20 ∧ d ^ (1 / 10 : ℝ) = (d ^ (1 / 20 : ℝ)) ^ 2 ∧
      log d ≤ 20 * d ^ (1 / 20 : ℝ) := by
  have hd0 : 0 ≤ d := le_trans (by norm_num) hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Real.rpow_le_rpow (by norm_num) hd (by norm_num : (0 : ℝ) ≤ 1 / 20)
    have e : ((2 : ℝ) ^ 20) ^ (1 / 20 : ℝ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [e] at h; exact h
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hd0]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hd0]; norm_num
  · have h := Real.log_le_rpow_div hd0 (by norm_num : (0 : ℝ) < 1 / 20)
    have e : d ^ (1 / 20 : ℝ) / (1 / 20) = 20 * d ^ (1 / 20 : ℝ) := by ring
    rw [e] at h; exact h

/-- `Q_β` at the constants: `1 ≤ Q_β ≤ 10⁹ R K²/h`. -/
theorem qβ_bounds {R K h Z M CK sρ sσ k32 : ℝ} (hR : 1 ≤ R) (hK : 1 ≤ K) (hh : 0 < h) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ 3 * 10 ^ 7) (hM1 : 1 ≤ M) (hM : M ≤ 12 / h) (hk0 : 0 ≤ k32) (hk : k32 ≤ K ^ 2) (hCK : CK = 1)
    (hsρ : sρ = 8 / 10 ^ 6) (hsσ : sσ = 1) :
    1 ≤ 2 * √15 * R / h + 2 * √15 * R * K / (h * sρ) + 2 * M + 2 * √15 * R * CK * K / h +
        Z * k32 / sσ * M ∧
      2 * √15 * R / h + 2 * √15 * R * K / (h * sρ) + 2 * M + 2 * √15 * R * CK * K / h +
        Z * k32 / sσ * M ≤ 10 ^ 9 * R * K ^ 2 / h := by
  subst hCK hsρ hsσ
  have h15 : √15 ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h150 : 0 ≤ √15 := Real.sqrt_nonneg _
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hR0 : 0 ≤ R := by linarith
  set X := R * K ^ 2 / h with hX
  have hX1 : R / h ≤ X := by
    rw [hX]; apply div_le_div_of_nonneg_right _ hh.le; nlinarith
  have hX2 : R * K / h ≤ X := by
    rw [hX]; apply div_le_div_of_nonneg_right _ hh.le; exact mul_le_mul_of_nonneg_left hK2 hR0
  have hX3 : 1 / h ≤ X := by
    rw [hX]; apply div_le_div_of_nonneg_right _ hh.le; nlinarith
  have hRh : 0 ≤ R / h := by positivity
  have hRKh : 0 ≤ R * K / h := by positivity
  have t1 : 2 * √15 * R / h ≤ 8 * X := by
    rw [show 2 * √15 * R / h = 2 * √15 * (R / h) by ring]
    nlinarith
  have t2 : 2 * √15 * R * K / (h * (8 / 10 ^ 6)) ≤ 10 ^ 6 * X := by
    rw [show 2 * √15 * R * K / (h * (8 / 10 ^ 6)) = 250000 * √15 * (R * K / h) by field_simp; ring]
    nlinarith
  have t3 : M ≤ 12 * X := by
    have : 12 / h = 12 * (1 / h) := by ring
    linarith
  have t4 : 2 * √15 * R * 1 * K / h ≤ 8 * X := by
    rw [show 2 * √15 * R * 1 * K / h = 2 * √15 * (R * K / h) by ring]
    nlinarith
  have t5 : Z * k32 / 1 * M ≤ 36 * 10 ^ 7 * X := by
    have hK2X : K ^ 2 / h ≤ X := by
      rw [hX]; apply div_le_div_of_nonneg_right _ hh.le; nlinarith
    have a1 : Z * k32 ≤ 3 * 10 ^ 7 * K ^ 2 := mul_le_mul hZ hk hk0 (by norm_num)
    have a2 : Z * k32 * M ≤ 3 * 10 ^ 7 * K ^ 2 * (12 / h) :=
      mul_le_mul a1 hM (by linarith) (by positivity)
    rw [div_one]
    have : 3 * 10 ^ 7 * K ^ 2 * (12 / h) = 36 * 10 ^ 7 * (K ^ 2 / h) := by ring
    nlinarith
  have hb0 : 0 ≤ 2 * √15 * R / h := by positivity
  have hb1 : 0 ≤ 2 * √15 * R * K / (h * (8 / 10 ^ 6)) := by positivity
  have hb3 : 0 ≤ 2 * √15 * R * 1 * K / h := by positivity
  have hb4 : 0 ≤ Z * k32 / 1 * M := by positivity
  constructor
  · linarith
  · have : X = 10 ^ 9 * R * K ^ 2 / h / 10 ^ 9 := by rw [hX]; ring
    linarith

/-- `t` at the constants: `1 ≤ t ≤ 460 s` (Proposition 6.4 (b) of the paper: `t ≤ C + 2 ln K + 2 ln Q_β`). -/
theorem t_bounds {ω c K Q R h s : ℝ} (hω : ω = (4 / 10 ^ 6) ^ 2) (hc : c = 1 / 10 ^ 11) (hK : 1 ≤ K)
    (hQ1 : 1 ≤ Q) (hQ : Q ≤ 10 ^ 9 * R * K ^ 2 / h) (hR : 1 ≤ R) (hh : 0 < h) (hlogK : log K ≤ 20 * s)
    (hlogR : log R ≤ 40 * s) (hlogh : -log h ≤ s) (hs : 1 ≤ s) :
    1 ≤ log (17 / (ω * c / (3 * K * Q)) ^ 2) ∧ log (17 / (ω * c / (3 * K * Q)) ^ 2) ≤ 460 * s := by
  have hωc : ω * c = 16 / 10 ^ 23 := by subst hω hc; norm_num
  have hK0 : 0 < K := by linarith
  have hQ0 : 0 < Q := by linarith
  have e : 17 / (ω * c / (3 * K * Q)) ^ 2 = 153 * 10 ^ 46 / 256 * (K * Q) ^ 2 := by
    rw [hωc]; field_simp; ring
  rw [e]
  have hKQ : 1 ≤ K * Q := by nlinarith
  have hKQ2 : 1 ≤ (K * Q) ^ 2 := by nlinarith
  have hpos : 0 < 153 * 10 ^ 46 / 256 * (K * Q) ^ 2 := by positivity
  constructor
  · have h4 : (4 : ℝ) ≤ 153 * 10 ^ 46 / 256 * (K * Q) ^ 2 := by nlinarith
    have hl4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) h4
    have := log_two_ge_half
    linarith
  · -- K Q ≤ 10⁹ K³ R/h
    have hKQle : K * Q ≤ 10 ^ 9 * (K ^ 3 * R / h) := by
      calc K * Q ≤ K * (10 ^ 9 * R * K ^ 2 / h) := mul_le_mul_of_nonneg_left hQ hK0.le
        _ = 10 ^ 9 * (K ^ 3 * R / h) := by ring
    have hY : 0 < K ^ 3 * R / h := by positivity
    have hle : 153 * 10 ^ 46 / 256 * (K * Q) ^ 2 ≤ 2 ^ 256 * (K ^ 3 * R / h) ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hKQle 2
      rw [mul_pow] at this
      have hc' : (153 * 10 ^ 46 / 256 : ℝ) * (10 ^ 9) ^ 2 ≤ 2 ^ 256 := by norm_num
      have hY2 : 0 ≤ (K ^ 3 * R / h) ^ 2 := sq_nonneg _
      nlinarith
    have hlog : log (2 ^ 256 * (K ^ 3 * R / h) ^ 2) = 256 * log 2 + 2 * (3 * log K + log R - log h) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_div (by positivity) hh.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have h1 := Real.log_le_log hpos hle
    rw [hlog] at h1
    have := log_two_le_one
    linarith

/-- `B₂` and `H₁` at the constants: `1 ≤ H₁`, `H₁ h ≤ B₂ + 7/2 ≤ 706 s` and `log H₁ ≤ 707 s`. -/
theorem H1_bounds {B2 H1 h t s CE γ βB : ℝ} (hCE : CE = 2) (hγ : γ = 1) (hβB : βB = 3 / 2)
    (hB2 : B2 = 5 / 2 * CE + 7 + 3 / 2 * √t) (hH1 : H1 = (B2 + 1 + γ * h) / h + βB) (hh : 0 < h)
    (hh1 : h ≤ 1) (ht : 1 ≤ t) (ht' : t ≤ 460 * s) (hlogh : -log h ≤ s) (hs : 1 ≤ s) :
    1 ≤ H1 ∧ H1 * h ≤ B2 + 7 / 2 ∧ B2 + 7 / 2 ≤ 706 * s ∧ log H1 ≤ 707 * s := by
  subst hCE hγ hβB
  have hst : √t ≤ t := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hst0 : 0 ≤ √t := Real.sqrt_nonneg t
  have hB2a : B2 + 7 / 2 ≤ 706 * s := by rw [hB2]; nlinarith
  have hB20 : 0 < B2 + 1 + 1 * h := by rw [hB2]; positivity
  have hH1a : 1 ≤ H1 := by
    rw [hH1]
    have : 0 ≤ (B2 + 1 + 1 * h) / h := by positivity
    linarith
  have hH1h : H1 * h ≤ B2 + 7 / 2 := by
    rw [hH1, add_mul, div_mul_cancel₀ _ hh.ne']
    linarith
  refine ⟨hH1a, hH1h, hB2a, ?_⟩
  have hH1pos : 0 < H1 := by linarith
  have hB2pos : 0 < B2 + 7 / 2 := by linarith
  have e : log H1 = log (H1 * h) - log h := by
    rw [Real.log_mul hH1pos.ne' hh.ne']; ring
  have h1 := Real.log_le_log (by positivity) hH1h
  have h2 := Real.log_le_sub_one_of_pos hB2pos
  rw [e]
  linarith

/-- `(1 + ℓ² H₁) h² ≤ 16·10⁸ s³` when `ℓ ≤ 1416 s` and `H₁ h ≤ B₂ + 7/2 ≤ 706 s`. -/
theorem X_bound {L H1 h s B2 : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ 1416 * s) (hH1h : H1 * h ≤ B2 + 7 / 2)
    (hB2 : B2 + 7 / 2 ≤ 706 * s) (hH1 : 0 ≤ H1) (hh : 0 < h) (hh1 : h ≤ 1) (hs : 1 ≤ s) :
    (1 + L ^ 2 * H1) * h ^ 2 ≤ 16 * 10 ^ 8 * s ^ 3 := by
  have hL2 : L ^ 2 ≤ (1416 * s) ^ 2 := pow_le_pow_left₀ hL0 hL 2
  have hHh2 : H1 * h * h ≤ H1 * h := mul_le_of_le_one_right (by positivity) hh1
  have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs
  have hh2 : h ^ 2 ≤ 1 := by nlinarith
  have hB : H1 * h ^ 2 ≤ 706 * s := by
    have : H1 * h ^ 2 = H1 * h * h := by ring
    linarith
  have hL2' : 0 ≤ L ^ 2 := sq_nonneg L
  have e : (1 + L ^ 2 * H1) * h ^ 2 = h ^ 2 + L ^ 2 * (H1 * h ^ 2) := by ring
  rw [e]
  have h3 : L ^ 2 * (H1 * h ^ 2) ≤ (1416 * s) ^ 2 * (706 * s) := by
    rcases le_or_gt 0 (H1 * h ^ 2) with h0 | h0
    · exact mul_le_mul hL2 hB h0 (by positivity)
    · have : L ^ 2 * (H1 * h ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL2' h0.le
      have : 0 ≤ (1416 * s) ^ 2 * (706 * s) := by positivity
      linarith
  have e2 : (1416 * s) ^ 2 * (706 * s) = 1415569536 * s ^ 3 := by ring
  rw [e2] at h3
  nlinarith

/-- **(C_{j₀})** at the constants: `η Z (1 + ℓ² H₁) ≤ c_σ λ³` from `η = ω ε/(4V)`, `ε K ≤ c/2`,
`V ≥ 120 d R²/h²`, `(1 + ℓ² H₁) h² ≤ 16·10⁸ s³` and `K² ≤ s² R²`, `d = s²⁰`. -/
theorem cond_C {η ε V Z X K d R h s ω c : ℝ} (hη : η = ω * ε / (4 * V)) (hω : ω = (4 / 10 ^ 6) ^ 2)
    (hc : c = 1 / 10 ^ 11) (hV : 120 * d * R ^ 2 / h ^ 2 ≤ V) (hεK : ε * K ≤ c / 2) (hε : 0 ≤ ε)
    (hZ0 : 0 ≤ Z) (hZ : Z ≤ 3 * 10 ^ 7) (hX0 : 0 ≤ X) (hX : X * h ^ 2 ≤ 16 * 10 ^ 8 * s ^ 3)
    (hKR : K ^ 2 ≤ s ^ 2 * R ^ 2) (hd : d = s ^ 20) (hs : 1 ≤ s) (hK : 0 < K) (hR : 1 ≤ R) (hh : 0 < h) :
    η * Z * X ≤ 1 * (1 / K) ^ 3 := by
  subst hω hc
  have hs0 : 0 < s := by linarith
  have hd1 : 1 ≤ d := by rw [hd]; exact one_le_pow₀ hs
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hVh : 120 * d * R ^ 2 ≤ V * h ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hV
  have hεK0 : 0 ≤ ε * K := by positivity
  have a2 : ε * K * Z ≤ 1 / 10 ^ 11 / 2 * (3 * 10 ^ 7) := mul_le_mul hεK hZ hZ0 (by positivity)
  have a3 : ε * K * Z * (X * h ^ 2) ≤ 1 / 10 ^ 11 / 2 * (3 * 10 ^ 7) * (16 * 10 ^ 8 * s ^ 3) :=
    mul_le_mul a2 hX (by positivity) (by positivity)
  have a4 : ε * K * Z * (X * h ^ 2) * K ^ 2 ≤
      1 / 10 ^ 11 / 2 * (3 * 10 ^ 7) * (16 * 10 ^ 8 * s ^ 3) * (s ^ 2 * R ^ 2) :=
    mul_le_mul a3 hKR (by positivity) (by positivity)
  have hs5 : s ^ 5 ≤ s ^ 20 := pow_le_pow_right₀ hs (by norm_num)
  have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
  have a5 : (4 / 10 ^ 6) ^ 2 * (ε * K * Z * (X * h ^ 2) * K ^ 2) ≤ 4 * (V * h ^ 2) := by
    have e : 1 / 10 ^ 11 / 2 * (3 * 10 ^ 7) * (16 * 10 ^ 8 * s ^ 3) * (s ^ 2 * R ^ 2) =
        24 * 10 ^ 4 * (s ^ 5 * R ^ 2) := by ring
    rw [e] at a4
    have h5 : s ^ 5 * R ^ 2 ≤ s ^ 20 * R ^ 2 := mul_le_mul_of_nonneg_right hs5 hR2
    rw [← hd] at h5
    nlinarith
  have a6 : (4 / 10 ^ 6) ^ 2 * ε * Z * X * K ^ 3 ≤ 4 * V := by
    have e : (4 / 10 ^ 6) ^ 2 * (ε * K * Z * (X * h ^ 2) * K ^ 2) =
        ((4 / 10 ^ 6) ^ 2 * ε * Z * X * K ^ 3) * h ^ 2 := by ring
    rw [e] at a5
    have : 0 < h ^ 2 := by positivity
    nlinarith
  rw [hη]
  have e : (4 / 10 ^ 6) ^ 2 * ε / (4 * V) * Z * X = (4 / 10 ^ 6) ^ 2 * ε * Z * X / (4 * V) := by ring
  rw [e, div_le_iff₀ (by positivity)]
  have e2 : 1 * (1 / K) ^ 3 * (4 * V) = 4 * V / K ^ 3 := by field_simp
  rw [e2, le_div_iff₀ (by positivity)]
  exact a6

/-- `η Γ s ≤ 805 ω` from `η = ω ε/(4V)`, `Γ ≤ 7 t V^{1/2}`, `V ≥ s⁴`, `ε ≤ 1` and `t ≤ 460 s`. -/
theorem rho_le {η Γ V ω ε t s : ℝ} (hη : η = ω * ε / (4 * V)) (hΓ : Γ ≤ 7 * t * √V) (hV : s ^ 4 ≤ V)
    (hω : 0 < ω) (hε : ε ≤ 1) (ht : t ≤ 460 * s) (hs : 1 ≤ s) (hΓ0 : 0 ≤ Γ) :
    η * Γ * s ≤ 805 * ω := by
  have hs0 : 0 < s := by linarith
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV
  set r := √V with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hVpos
  have hVr : V = r ^ 2 := (Real.sq_sqrt hVpos.le).symm
  have hsr : s ^ 2 ≤ r := by
    rw [hr, Real.le_sqrt (by positivity) hVpos.le]; nlinarith
  have hεΓ : ε * Γ ≤ 7 * t * r := (mul_le_of_le_one_left hΓ0 hε).trans hΓ
  have h1 : ε * Γ * s ≤ 7 * t * r * s := mul_le_mul_of_nonneg_right hεΓ hs0.le
  have h2 : 7 * t * r * s ≤ 7 * (460 * s) * r * s := by
    have : 0 ≤ r * s := by positivity
    nlinarith
  have h3 : 7 * (460 * s) * r * s = 3220 * (s ^ 2 * r) := by ring
  have h4 : s ^ 2 * r ≤ r * r := mul_le_mul_of_nonneg_right hsr hr0.le
  have h5 : ε * Γ * s ≤ 3220 * (r * r) := by linarith
  rw [hη, hVr]
  have e : ω * ε / (4 * r ^ 2) * Γ * s = ω * (ε * Γ * s) / (4 * (r * r)) := by ring
  rw [e, div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h5 hω.le
  nlinarith

/-- **(X_{j₀})** at the constants, from `ε L² ≤ 4810`, `L ≤ 164 s` and `η Γ s ≤ 805 ω`. -/
theorem cond_X {Lg ε η Γ Δ0 s ω : ℝ} (hLg0 : 0 ≤ Lg) (hεLg : ε * Lg ^ 2 ≤ 4810) (hLgs : Lg ≤ 164 * s)
    (hρ0 : 0 ≤ η * Γ) (hρ : η * Γ * s ≤ 805 * ω) (hω : ω = (4 / 10 ^ 6) ^ 2) (hΔ0 : 7 * 10 ^ 6 ≤ Δ0)
    (hΔ0' : Δ0 ≤ 8 * 10 ^ 6) (hs : 1 ≤ s) :
    Lg * (17 * ε * Lg + 16 * η * Γ * Δ0 + η ^ 2 * Γ ^ 2) ≤ Δ0 ^ 2 := by
  subst hω
  set ρ := η * Γ with hρdef
  have hLρ : Lg * ρ ≤ 164 * 805 * (4 / 10 ^ 6) ^ 2 := by
    have a : Lg * ρ ≤ 164 * s * ρ := mul_le_mul_of_nonneg_right hLgs hρ0
    have b : 164 * s * ρ = 164 * (ρ * s) := by ring
    nlinarith
  have hρ1 : ρ ≤ 1 := by
    have : ρ ≤ ρ * s := le_mul_of_one_le_right hρ0 hs
    nlinarith
  have hLρ0 : 0 ≤ Lg * ρ := mul_nonneg hLg0 hρ0
  have hΔ00 : 0 ≤ Δ0 := by linarith
  have e : Lg * (17 * ε * Lg + 16 * η * Γ * Δ0 + η ^ 2 * Γ ^ 2) =
      17 * (ε * Lg ^ 2) + 16 * (Lg * ρ) * Δ0 + (Lg * ρ) * ρ := by rw [hρdef]; ring
  rw [e]
  have a1 : (Lg * ρ) * Δ0 ≤ 164 * 805 * (4 / 10 ^ 6) ^ 2 * (8 * 10 ^ 6) :=
    mul_le_mul hLρ hΔ0' hΔ00 (by positivity)
  have a2 : (Lg * ρ) * ρ ≤ 164 * 805 * (4 / 10 ^ 6) ^ 2 * 1 := mul_le_mul hLρ hρ1 hρ0 (by positivity)
  have a3 : (7 * 10 ^ 6) ^ 2 ≤ Δ0 ^ 2 := pow_le_pow_left₀ (by norm_num) hΔ0 2
  nlinarith

/-- **(D')** at the constants, from `ε L ≤ 50`, `β = ω c/(3K)` and `L_{j₁} ≤ 124 + 2 log K`. -/
theorem cond_D {ε Lg β Δ0 Lg1 ω c K : ℝ} (hεLg : ε * Lg ≤ 50) (hβ : β = ω * c / (3 * K))
    (hLg1 : Lg1 ≤ 124 + 2 * log K) (hK : 8 ≤ K) (hω : 0 < ω) (hc : c = 1 / 10 ^ 11)
    (hΔ0 : 7 * 10 ^ 6 ≤ Δ0) (hΔ0' : Δ0 ≤ 8 * 10 ^ 6) :
    ε * Lg / 4 + 9 * β * Δ0 * Lg1 / ω ≤ Δ0 ^ 2 := by
  subst hc
  have hK0 : 0 < K := by linarith
  have e : 9 * β * Δ0 * Lg1 / ω = 3 * (1 / 10 ^ 11) * Δ0 * (Lg1 / K) := by
    rw [hβ]; field_simp; ring
  rw [e]
  have hlogK : log K ≤ K - 1 := Real.log_le_sub_one_of_pos hK0
  have hq : Lg1 / K ≤ 35 / 2 := by
    rw [div_le_iff₀ hK0]; linarith
  have hΔ00 : 0 ≤ Δ0 := by linarith
  have a1 : Δ0 * (Lg1 / K) ≤ 8 * 10 ^ 6 * (35 / 2) := by
    rcases le_or_gt 0 (Lg1 / K) with h0 | h0
    · exact mul_le_mul hΔ0' hq h0 (by positivity)
    · have : Δ0 * (Lg1 / K) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hΔ00 h0.le
      linarith
  have a3 : (7 * 10 ^ 6) ^ 2 ≤ Δ0 ^ 2 := pow_le_pow_left₀ (by norm_num) hΔ0 2
  nlinarith

end BcoDim.PMain.SolveRegimeAux
