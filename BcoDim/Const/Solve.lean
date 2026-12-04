/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The parameters of the solve

Procedure SOLVE of a stage (the solve proposition, items (a) to (f)): the target accuracy
`t_ς = σ̂² G²/(R₀² K)`, the levels `L_sv` (the least `L` with `2^L ≥ 4 t₀ D²/(b_sv G)²`), `C_L = svB + (1 + √2) L_sv`,
`t₀ = t_ς/(svA + C_L)²`, the oracle's bound `G₂ = 2 max(a_max, √2 ν)`, the batch `N₀ ≥ G₂² (svA + C_L)²/t_ς`, the
radius `ρ_v`, the vote's size `m_sv` and the step count `t_s ≤ G₂²/ρ_v²`.

The solve's accuracy is `σ̂ = c_σ λ_δ^{-1/2}`, `λ_δ = log(2/δ)` with the count's confidence `δ` (fixed by the assembly),
so that the martingale term of the energy, `Γ_B σ̂ ((λ_δ/2)^{1/2} + ℓ_B λ_δ/3)`, stays bounded as `n → ∞`.

`SolveParams.Valid` lists the inequalities of the solve proposition, of the radius lemma of the solve (item (d)) and
of the solve in the run.
-/

open Real

namespace BcoDim

/-- The parameters of the solve. -/
structure SolveParams where
  /-- The dimension. -/
  n : ℕ
  /-- The number of stages. -/
  K : ℕ
  /-- The accuracy. -/
  G : ℝ
  /-- The count's depth. -/
  D : ℝ
  /-- The stage's radius. -/
  R0 : ℝ
  /-- The solve's accuracy `σ̂`. -/
  σh : ℝ
  /-- The solve's bias share. -/
  bsv : ℝ
  /-- The vote constant (`6.1`). -/
  svA : ℝ
  /-- The level constant (`7.1`). -/
  svB : ℝ
  /-- The ratio constant of the radius lemma of the solve, item (d) (`12.01`). -/
  dRatio : ℝ
  /-- The bound on the solve's input. -/
  amax : ℝ
  /-- The root of the oracle's second moment, `ν`. -/
  ν : ℝ
  /-- The radius of the solve's solution. -/
  ρv : ℝ
  /-- The bound on the discarded part on the origin's event. -/
  dgood : ℝ
  /-- The levels. -/
  Lsv : ℕ
  /-- The batch. -/
  N0 : ℕ
  /-- The vote's size. -/
  msv : ℕ
  /-- The step count. -/
  ts : ℕ

namespace SolveParams

variable (V : SolveParams)

/-- The target accuracy `t_ς = σ̂² G²/(R₀² K)`. -/
noncomputable def tς : ℝ := V.σh ^ 2 * V.G ^ 2 / (V.R0 ^ 2 * V.K)

/-- `C_L = svB + (1 + √2) L_sv`. -/
noncomputable def CLv : ℝ := V.svB + (1 + √2) * V.Lsv

/-- `t₀ = t_ς/(svA + C_L)²`. -/
noncomputable def t0 : ℝ := V.tς / (V.svA + V.CLv) ^ 2

/-- The oracle's bound `G₂ = 2 max(a_max, √2 ν)`. -/
noncomputable def G2 : ℝ := 2 * max V.amax (√2 * V.ν)

/-- The clip of the levels, `c_cl = C_L² t₀ D/(2 b_sv G)`. -/
noncomputable def ccl : ℝ := V.CLv ^ 2 * V.t0 * V.D / (2 * V.bsv * V.G)

/-- The inequalities of the solve. -/
structure Valid : Prop where
  pos_n : 1 ≤ V.n
  K_pos : 1 ≤ V.K
  pos_G : 0 < V.G
  D_pos : 0 < V.D
  R0_pos : 0 < V.R0
  σh_pos : 0 < V.σh
  bsv_pos : 0 < V.bsv
  svA_pos : 0 < V.svA
  svB_pos : 0 < V.svB
  amax_pos : 0 < V.amax
  ν_pos : 0 < V.ν
  ρv_pos : 0 < V.ρv
  /-- The levels: `2^{L_sv} ≥ 4 t₀ D²/(b_sv G)²`. -/
  Lsv_ok : 4 * V.t0 * V.D ^ 2 / (V.bsv * V.G) ^ 2 ≤ 2 ^ V.Lsv
  /-- The batch: `N₀ ≥ G₂² (svA + C_L)²/t_ς`. -/
  N0_ge : V.G2 ^ 2 * (V.svA + V.CLv) ^ 2 / V.tς ≤ V.N0
  /-- The step count: `t_s ≤ G₂²/ρ_v²`. -/
  ts_le : (V.ts : ℝ) ≤ V.G2 ^ 2 / V.ρv ^ 2
  /-- The vote: `m_sv ≥ 8 log(4 ρ_v²/t₀) + 8 log(K n⁵)`. -/
  msv_ge : 8 * log (4 * V.ρv ^ 2 / V.t0) + 8 * log (V.K * (V.n : ℝ) ^ 5) ≤ V.msv
  /-- The oracle's bound is the noise's: `a_max ≤ √2 ν`. -/
  amax_le : V.amax ≤ √2 * V.ν
  /-- The radius lemma of the solve, item (d): `d_good/t_ς^{1/2} ≤ dRatio K^{1/2}/σ̂`. -/
  dgood_ratio : V.dgood / √V.tς ≤ V.dRatio * √(V.K : ℝ) / V.σh

end SolveParams

end BcoDim
