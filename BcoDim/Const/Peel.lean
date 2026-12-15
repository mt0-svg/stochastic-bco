/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The parameters of the peel and of the sign step

The peel of a stage: strength `κ_f = A' n / h`, scale `λ' = A' n C_B / τ₀`, regularisation
`ε = c_s C_B A' n / D²`; the sign step's cut `b₀ = C_b h` and radius `R = 2D`. The peel's strength is set by the window
`A' C_B = R₀² K b_F / (win c_W n)` (the cut constant lemma), at which the sign step's first term is exactly
`c_W G`; the cut constant `C_b` is the larger of its two branches, with the far body's width taken at the cap
`C_b^max`, so that no fixed point in `C_b` is needed.

`PeelParams.Valid` lists what the sign step and the solve's radius use (the cut constant lemma, the kept size lemma,
the oracle lemma):

* `ρ ≤ 1/2` and `ρ clip η ≤ δ_t`, with `ρ = cut2 b_F C_B / C_b` the bound of `N_e C_B h/(τ₀ b₀)` on the stage's event;
* the cap `C_b ≤ C_b^max` (the width inside `b_F` is taken there);
* `6/(n+1) ≤ ε` (the oracle's second moment in the solve's variables);
* the kept part `λ' (a_max + t₀⋆) ≤ R`, with `a_max = abortS G/R₀` and
  `t₀⋆ = (2 (κ_f/λ'²) lo C₁ h + c_max²/ε)^{1/2}`, `c_max = (τ₀/(C_B h)) clip η` (Lemma "Kept size" of version 1.2 of the paper).
-/

open Real

namespace BcoDim

/-- The parameters of the peel and of the sign step. -/
structure PeelParams where
  /-- The dimension. -/
  n : ℕ
  /-- The accuracy. -/
  G : ℝ
  /-- The level. -/
  h : ℝ
  /-- The threshold `τ₀`. -/
  τ0 : ℝ
  /-- The count's depth. -/
  D : ℝ
  /-- The stage's radius. -/
  R0 : ℝ
  /-- The number of stages. -/
  K : ℕ
  /-- The stage's accuracy on the far body. -/
  bF : ℝ
  /-- The origin's target `η`. -/
  η : ℝ
  /-- The tilt's accuracy. -/
  δt : ℝ
  /-- The anchor's level constant. -/
  C1 : ℝ
  /-- The origin's level on its event, `M(o) - f⋆ ≤ lo C₁ h`. -/
  lo : ℝ
  /-- The clip of the tilt, `clip η`. -/
  clip : ℝ
  /-- The stage's abort radius, `|x̄| ≤ abortS R₀`. -/
  abortS : ℝ
  /-- The peel's scale constant. -/
  CB : ℝ
  /-- The peel's strength share. -/
  cs : ℝ
  /-- The sign step's share for the noise. -/
  cW : ℝ
  /-- The window's denominator. -/
  win : ℝ
  /-- The first branch of the cut constant. -/
  cut1 : ℝ
  /-- The second branch of the cut constant. -/
  cut2 : ℝ
  /-- The cap of the cut constant. -/
  Cbmax : ℝ
  /-- The peel's strength `A'`. -/
  Ap : ℝ
  /-- The cut constant. -/
  Cb : ℝ

namespace PeelParams

variable (P : PeelParams)

/-- The strength `κ_f = A' n / h`. -/
noncomputable def κf : ℝ := P.Ap * P.n / P.h

/-- The scale `λ' = A' n C_B / τ₀`. -/
noncomputable def lam : ℝ := P.Ap * P.n * P.CB / P.τ0

/-- The regularisation `ε = c_s C_B A' n / D²`. -/
noncomputable def ε : ℝ := P.cs * P.CB * P.Ap * P.n / P.D ^ 2

/-- The cut `b₀ = C_b h`. -/
noncomputable def b0 : ℝ := P.Cb * P.h

/-- The sign step's radius `R = 2D`. -/
noncomputable def R : ℝ := 2 * P.D

/-- The bound `ρ = cut2 b_F C_B / C_b` of `N_e C_B h/(τ₀ b₀)` on the stage's event. -/
noncomputable def ρ : ℝ := P.cut2 * P.bF * P.CB / P.Cb

/-- The bound on the solve's input, `a_max = abortS G / R₀`. -/
noncomputable def amax : ℝ := P.abortS * P.G / P.R0

/-- The bound on a tilt after the clip, `c_max = (τ₀/(C_B h)) clip η`. -/
noncomputable def cmax : ℝ := P.τ0 / (P.CB * P.h) * (P.clip * P.η)

/-- The bound on the prox of `0`, `t₀⋆ = (2 (κ_f/λ'²) lo C₁ h + c_max²/ε)^{1/2}`. -/
noncomputable def t0star : ℝ := √(2 * (P.κf / P.lam ^ 2) * (P.lo * P.C1 * P.h) + P.cmax ^ 2 / P.ε)

/-- The inequalities of the peel and of the sign step. -/
structure Valid : Prop where
  pos_n : 1 ≤ P.n
  pos_G : 0 < P.G
  h_pos : 0 < P.h
  τ0_pos : 0 < P.τ0
  D_pos : 0 < P.D
  R0_pos : 0 < P.R0
  K_pos : 1 ≤ P.K
  bF_pos : 0 < P.bF
  η_pos : 0 < P.η
  δt_pos : 0 < P.δt
  CB_pos : 0 < P.CB
  Ap_pos : 0 < P.Ap
  Cb_pos : 0 < P.Cb
  /-- The window, at its lower end (the cut constant lemma): `A' C_B = R₀² K b_F / (win c_W n)`. -/
  window : P.Ap * P.CB = P.R0 ^ 2 * P.K * P.bF / (P.win * P.cW * P.n)
  /-- `ρ ≤ 1/2`. -/
  ρ_le : P.ρ ≤ 1 / 2
  /-- The tilt's residual: `ρ clip η ≤ δ_t`. -/
  ρ_resid : P.ρ * (P.clip * P.η) ≤ P.δt
  /-- The cap of the cut constant. -/
  cap : P.Cb ≤ P.Cbmax
  /-- The oracle in the solve's variables: `6/(n+1) ≤ ε`. -/
  ε_ge : 6 / ((P.n : ℝ) + 1) ≤ P.ε
  /-- The kept part (the kept size lemma): `λ' (a_max + t₀⋆) ≤ R`. -/
  kept : P.lam * (P.amax + P.t0star) ≤ P.R

end PeelParams

end BcoDim
