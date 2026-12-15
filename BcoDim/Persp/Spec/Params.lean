/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The parameters of the perspective solve

The parameters of the perspective solve Theorem "The solve" (Section 6 and Appendix F of the paper, Procedure 6.2 of the paper,
Section 6 of the paper), with the quantities the procedure and its proof derive from them. The solve is generic
in the scales `K`, `R`, `h` and in the constants of the cut; the run of the count fixes them as functions of
`(d, G)`.

* The fields: the dimension `d` of the frame, the scale `K` (floor `λ = 1/K`, cut radius `C_K K`), the frame scale
  `R`, the level unit `h`, the cut constants `C_K`, `C_E`, the bound `C_m` on the frame's centre, the bounds `β_B` on
  `B - M(0)` and `γ_max` on the anchor's level `γ₀`, and the constants `ω`, `b`, `c_ρ`, `c_σ`, the share `c`, the
  bound `C_a` on the input and the level `B`.
* The derived quantities of Section 6 of the paper: `λ`, `ρ`, `σ`, `Δ₀`, `Z`, `Z₊`, `A_E`, `H_M`, `Q_β`, the screen's level
  `δ_tr` and `t`, `B₁`, `B₂`, the cap `H₁`, the exponent `ℓ` and the penalty `P(q) = q²/2 + q^ℓ`, the second moment
  `V` and the almost sure bound `Γ` of a step, the biases `β`, `β_M`; the levels `ε_j`, `η_j`, `N_j`, `L_j`, the
  range `j₀ < j₁` and the law `π` of the telescoping level; the per-play rate `h (β_B + γ_max + 4 + 3 ℓ Z₊)` and the
  bound on the expected plays `30 + 2688 j₁² L_{j₁} V K/(c ω²)` of Theorem "The solve".
* `Valid`: the standing hypotheses of the setting of Section 6 of the paper ((S1), (S4), (S7)) on the fields; `Regime`: the hypotheses of
  Theorem "The solve", `j₀ < j₁`, (C_{j₀}), (G_{j₀}), (X_{j₀}) and (D'); `Table`: the constants of the table of parameters of the paper.

The held subspace has dimension `r_U ≤ 1` (`U = span s`), so `r_U = 1` in `V`, `Γ` and `Q_β`.

Junk values: the divisions are by `h`, `K`, `ω`, `c`, `c_ρ`, `c_σ`, `V`, `δ_tr`, positive under `Valid`; `Real.log`
and `Real.logb` are read at positive arguments under `Valid`; the natural subtractions `j - j₀` and `j₁ - j₀` are
read at `j₀ ≤ j ≤ j₁` and `j₀ < j₁`.
-/

@[expose] public section

namespace BcoDim.Persp

/-- The parameters of the perspective solve. -/
structure PSParams where
  /-- The dimension of the frame. -/
  d : ℕ
  /-- The scale of the run: the floor `λ = 1/K` of the cone and the cut radius `C_K K`. -/
  K : ℕ
  /-- The frame scale: the solve reads at the frame points `R w ± W/2`. -/
  R : ℝ
  /-- The level unit. -/
  h : ℝ
  /-- The cut's radius in units of `K`. -/
  CK : ℝ
  /-- The cut's physical radius: `|m + L (R w)| ≤ C_E` on the cut. -/
  CE : ℝ
  /-- The bound on the frame's centre `|m|`. -/
  Cm : ℝ
  /-- The bound on `B - M(0)`. -/
  βB : ℝ
  /-- The bound on the anchor's level `γ₀ = (F_{1/2}(0) - f⋆)/h`. -/
  γmax : ℝ
  /-- The weight of `z²` in problem (1). -/
  ω : ℝ
  /-- The linear weight of `z` in problem (1). -/
  b : ℝ
  /-- The weight of `|p_U|²`, `ρ = c_ρ/K²`. -/
  cρ : ℝ
  /-- The weight of `q²` in the metric, `σ = c_σ λ³`. -/
  cσ : ℝ
  /-- The share: the solve's bias and second moment are at most `c/K`. -/
  c : ℝ
  /-- The bound on the input `|a|`. -/
  Ca : ℝ
  /-- The level of the constraint `M(p/z) ≤ B`. -/
  B : ℝ

namespace PSParams

variable (P : PSParams)

/-- The floor of the cone, `λ = 1/K`. -/
noncomputable def lam : ℝ := 1 / (P.K : ℝ)

/-- The weight of the held directions, `ρ = c_ρ/K²`. -/
noncomputable def ρ : ℝ := P.cρ / (P.K : ℝ) ^ 2

/-- The weight of the multiplier in the metric, `σ = c_σ λ³`. -/
noncomputable def σ : ℝ := P.cσ * P.lam ^ 3

/-- The radius `Δ₀ = ((6 C_a² + 16)/ω)^{1/2}` of Lemma "The point x⋆". -/
noncomputable def Δ0 : ℝ := √((6 * P.Ca ^ 2 + 16) / P.ω)

/-- The bound `Z = λ + 3 Δ₀` on `z` before the stop. -/
noncomputable def Z : ℝ := P.lam + 3 * P.Δ0

/-- `Z₊ = Z + Δ₀`. -/
noncomputable def Zp : ℝ := P.Z + P.Δ0

/-- `A_E = (5/2)(C_E + C_m)`: on the cut, `|F_{1/2}(R w) - F_{1/2}(0)| ≤ A_E`. -/
noncomputable def AE : ℝ := 5 / 2 * (P.CE + P.Cm)

/-- `H_M = A_E/h + β_B`: on the cut, `|M(w) - B| ≤ H_M`. -/
noncomputable def HM : ℝ := P.AE / P.h + P.βB

/-- The constant `Q_β` of Lemma "Moments of the estimate" at `r_U = 1`. -/
noncomputable def Qβ : ℝ :=
  2 * √15 * P.R / P.h + 2 * √15 * P.R * P.K / (P.h * √P.cρ) + 2 * (P.HM + 1 / P.h) +
    2 * √15 * P.R * P.CK * P.K / P.h + P.Z * (P.K : ℝ) ^ (3 / 2 : ℝ) / √P.cσ * (P.HM + 1 / P.h)

/-- The screen's failure level `δ_tr = (ω c/(3 K Q_β))²`. -/
noncomputable def δtr : ℝ := (P.ω * P.c / (3 * P.K * P.Qβ)) ^ 2

/-- The screen's level `t = log(17/δ_tr)`. -/
noncomputable def t : ℝ := Real.log (17 / P.δtr)

/-- The screen's bound on the read difference, `B₁ = 4 + 3 t^{1/2}`. -/
noncomputable def B1 : ℝ := 4 + 3 * √P.t

/-- The screen's bound on the centred read mean, `B₂ = (5/2) C_E + 7 + (3/2) t^{1/2}`. -/
noncomputable def B2 : ℝ := 5 / 2 * P.CE + 7 + 3 / 2 * √P.t

/-- The cap `H₁ = (B₂ + 1 + γ_max h)/h + β_B`: `|M̃ - B| ≤ H₁` on every read. -/
noncomputable def H1 : ℝ := (P.B2 + 1 + P.γmax * P.h) / P.h + P.βB

/-- The exponent of the penalty, `ℓ = max(2, ⌈log₂ H₁⌉ + 1)`. -/
noncomputable def ell : ℕ := max 2 (⌈Real.logb 2 P.H1⌉₊ + 1)

/-- The penalty `P(q) = q²/2 + q^ℓ`. -/
noncomputable def pen (q : ℝ) : ℝ := q ^ 2 / 2 + q ^ P.ell

/-- The bound `V` on the second moment of a step (Lemma "Moments of the estimate" at `r_U = 1`). -/
noncomputable def V : ℝ :=
  2 * (3 * P.Δ0 + P.Ca) ^ 2 + 120 * P.d * P.R ^ 2 / P.h ^ 2 + 18 * P.Δ0 ^ 2 +
    120 * (P.K : ℝ) ^ 2 * P.R ^ 2 / (P.cρ * P.h ^ 2) +
    4 * ((P.Z + 1) ^ 2 + (2 + 4 * P.H1) ^ 2 + 4 * (P.HM + 1 / P.h) ^ 2 +
      60 * P.CK ^ 2 * (P.K : ℝ) ^ 2 * P.R ^ 2 / P.h ^ 2) +
    2 * P.Z ^ 2 * (P.K : ℝ) ^ 3 / P.cσ * ((P.HM + 1 / P.h) ^ 2 + (2 + 2 * P.ell * P.H1) ^ 2)

/-- The almost sure bound `Γ` on a step in the dual metric (Lemma "Moments of the estimate" at `r_U = 1`). -/
noncomputable def Γ : ℝ :=
  √((3 * P.Δ0 + P.Ca + 2 * P.R / P.h * P.B1 * (√(P.d : ℝ) + √(2 * P.t))) ^ 2 +
    (3 * P.Δ0 + 2 * P.R * P.K / (P.h * √P.cρ) * P.B1 * √(2 * P.t)) ^ 2 +
    (P.Z + 3 + 6 * P.H1 + 2 * P.R / P.h * P.B1 * √(2 * P.t) * P.CK * P.K) ^ 2 +
    P.Z ^ 2 * (P.K : ℝ) ^ 3 / P.cσ * (P.H1 + 2 + 2 * P.ell * P.H1) ^ 2)

/-- The bias of a step, `β = δ_tr^{1/2} Q_β`. -/
noncomputable def β : ℝ := √P.δtr * P.Qβ

/-- The bias of a value read, `β_M = (H_M + 1/h) δ_tr^{1/2}`. -/
noncomputable def βM : ℝ := (P.HM + 1 / P.h) * √P.δtr

/-- The accuracy of level `j`, `ε_j = 2^{-j}`. -/
noncomputable def ε (_P : PSParams) (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j

/-- The step of level `j`, `η_j = ω ε_j/(4V)`. -/
noncomputable def η (j : ℕ) : ℝ := P.ω * P.ε j / (4 * P.V)

/-- `L_j = log(4 Δ₀²/ε_j) + 1`. -/
noncomputable def Lg (j : ℕ) : ℝ := Real.log (4 * P.Δ0 ^ 2 / P.ε j) + 1

/-- The length of a run of level `j`, `N_j = ⌈log(4 Δ₀²/ε_j)/(ω η_j)⌉`. -/
noncomputable def Nst (j : ℕ) : ℕ := ⌈Real.log (4 * P.Δ0 ^ 2 / P.ε j) / (P.ω * P.η j)⌉₊

/-- The top level `j₁ = ⌈2 log₂(K/c)⌉`. -/
noncomputable def j1 : ℕ := ⌈2 * Real.logb 2 (P.K / P.c)⌉₊

/-- The base level `j₀ = ⌈log₂(2 (1 + 6 j₁) K/c)⌉`. -/
noncomputable def j0 : ℕ := ⌈Real.logb 2 (2 * (1 + 6 * P.j1) * P.K / P.c)⌉₊

/-- The law of the telescoping level on `{j₀ + 1, ..., j₁}`: `π_j = 2^{-(j - j₀)}/(1 - 2^{-(j₁ - j₀)})`. -/
noncomputable def πJ (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (j - P.j0) / (1 - (2 : ℝ)⁻¹ ^ (P.j1 - P.j0))

/-- The bound of Theorem "The solve" on the expected plays of one solve, `30 + 2688 j₁² L_{j₁} V K/(c ω²)`. -/
noncomputable def playsBound : ℝ := 30 + 2688 * (P.j1 : ℝ) ^ 2 * P.Lg P.j1 * P.V * P.K / (P.c * P.ω ^ 2)

/-- The per-play rate of the bill, `h (β_B + γ_max + 4 + 3 ℓ Z₊)`. -/
noncomputable def rate : ℝ := P.h * (P.βB + P.γmax + 4 + 3 * P.ell * P.Zp)

/-- The standing hypotheses on the parameters ((S1), (S4), (S7) of the setting of Section 6 of the paper; `C_m < C_E` puts the centre of the
frame inside the physical cut). -/
structure Valid : Prop where
  d_ge : 64 ≤ P.d
  K_ge : 8 ≤ P.K
  R_ge : 1 ≤ P.R
  h_pos : 0 < P.h
  h_le : P.h ≤ 1
  CK_ge : 1 ≤ P.CK
  CE_ge : 2 ≤ P.CE
  Cm_nonneg : 0 ≤ P.Cm
  Cm_lt : P.Cm < P.CE
  βB_nonneg : 0 ≤ P.βB
  γmax_nonneg : 0 ≤ P.γmax
  ω_pos : 0 < P.ω
  ω_le : P.ω ≤ 1
  b_pos : 0 < P.b
  b_le : P.b ≤ 1
  cρ_pos : 0 < P.cρ
  cρ_le : P.cρ ≤ 1
  cσ_pos : 0 < P.cσ
  cσ_le : P.cσ ≤ 1
  c_pos : 0 < P.c
  c_le : P.c ≤ 1
  Ca_nonneg : 0 ≤ P.Ca

/-- The hypotheses of Theorem "The solve" at the base level: `j₀ < j₁`, (C_{j₀}), (G_{j₀}), (X_{j₀}) and (D'). -/
structure Regime : Prop where
  j_lt : P.j0 < P.j1
  C_j0 : P.η P.j0 * P.Z * (1 + (P.ell : ℝ) ^ 2 * P.H1) ≤ P.cσ * P.lam ^ 3
  G_j0 : P.η P.j0 * P.Γ ≤ P.Δ0
  X_j0 : P.Lg P.j0 * (17 * P.ε P.j0 * P.Lg P.j0 + 16 * P.η P.j0 * P.Γ * P.Δ0 + P.η P.j0 ^ 2 * P.Γ ^ 2) ≤
    P.Δ0 ^ 2
  D_j0 : P.ε P.j0 * P.Lg P.j0 / 4 + 9 * P.β * P.Δ0 * P.Lg P.j1 / P.ω ≤ P.Δ0 ^ 2

/-- The constants of the table of parameters of the paper: `b = 10⁻⁴`, `ω^{1/2} = 4·10⁻⁶`, `c_ρ^{1/2} = 8·10⁻⁶`, the share
`c_s = 10⁻¹¹`, `c_σ ≤ 1`, `C_a = 12`, `B = 5/4`. -/
structure Table : Prop where
  b_eq : P.b = 1 / 10 ^ 4
  ω_eq : P.ω = (4 / 10 ^ 6) ^ 2
  cρ_eq : P.cρ = (8 / 10 ^ 6) ^ 2
  c_eq : P.c = 1 / 10 ^ 11
  cσ_le : P.cσ ≤ 1
  Ca_eq : P.Ca = 12
  B_eq : P.B = 5 / 4

end PSParams

end BcoDim.Persp
