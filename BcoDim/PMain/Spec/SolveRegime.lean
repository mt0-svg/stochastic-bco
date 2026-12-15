/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Params

/-!
# Interface: the solve's regime at every large dimension

Proposition "The regime of the solve" (Proposition 6.4 of the paper) in the form the assembly uses. At the solve's constants
(the table of parameters of the paper and Lemma "The cut": `SolveConsts`), the hypotheses of Theorem "The solve" (`PSParams.Regime`: `j₀ < j₁`,
(C_{j₀}), (G_{j₀}), (X_{j₀}), (D')) hold at every large `d` whenever `8 ≤ K ≤ d`, `1 ≤ R ≤ d²`,
`exp(-d^{1/20}) ≤ h ≤ 1` and `K² ≤ d^{1/10} R²`. At the learner's parameters these hold for large `d` uniformly in
`G` in the middle range: `K ≤ 2 (C₀ d)^{1/2}/c_R`, `R` is `d^{1/2}` up to powers of `ln(2d/G) ≤ 2 d^{1/30}`,
`h = d^{1/6} G/40 ≥ d^{1/6} exp(-d^{1/30})/40`, and `K²/R² ≤ 4 C₀²/c_R⁴` (the window of Proposition "The regime of the solve").

The proof keeps `V ≥ 120 d R²/h²` in the bound of `η_{j₀} Γ` (so that `η_{j₀} Γ/Δ₀` is at most a constant times
`t h/(K (d)^{1/2} R)`), which covers every `d`; the record's version of (c) assumes `t ≤ 10^20`, which fails on the
floor of the range for `d` beyond about `10^590`.

Junk values: none beyond those of `PSParams` (BcoDim/Persp/Spec/Params.lean), positive under `Valid`; `d^{1/20}` and
`d^{1/10}` are real powers of `d ≥ 64`.
-/

@[expose] public section

namespace BcoDim.PMain

open BcoDim.Persp

/-- The solve's constants at the point: the table of parameters of the paper with `c_σ = 1`, and the constants fixed by
Lemma "The cut" (`C_K = 1`, `C_E = 2`, `C_m = 3/2`, `β_B = 3/2`, `γ_max = 1`). -/
structure SolveConsts (P : PSParams) : Prop where
  table : P.Table
  cσ_eq : P.cσ = 1
  CK_eq : P.CK = 1
  CE_eq : P.CE = 2
  Cm_eq : P.Cm = 3 / 2
  βB_eq : P.βB = 3 / 2
  γmax_eq : P.γmax = 1

/-- **The solve's regime at every large dimension.** -/
def SolveRegimeSpec : Prop :=
  ∃ d0 : ℕ, ∀ P : PSParams, SolveConsts P → P.Valid → d0 ≤ P.d → (P.K : ℝ) ≤ P.d → P.R ≤ (P.d : ℝ) ^ 2 →
    Real.exp (-(P.d : ℝ) ^ (1 / 20 : ℝ)) ≤ P.h → (P.K : ℝ) ^ 2 ≤ (P.d : ℝ) ^ (1 / 10 : ℝ) * P.R ^ 2 → P.Regime

end BcoDim.PMain
