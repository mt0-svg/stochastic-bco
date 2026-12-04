/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The parameters of the origin and of the tilts

The origin (the origin with high probability: `m₁` runs of the descent theorem's procedure on the kernel `M = F_{1/2}`
from the anchor's mean, each followed by the distance, value and gradient tests) and the tilts (the tilt lemma: at each
stage, medians of means of the gradient estimates at the origin on a basis of the held span, clipped on the ball of
radius `clip η`).

`OriginParams.Valid` and `TiltParams.Valid` list the inequalities on the parameters that these procedures use (the
origin lemma and the clip lemma): the failure budgets `δ_o` and `δ_T` split over the candidates and the stages, the
sample sizes, the variance bounds; and for the descent theorem its number of scales `S` and its horizon `T⋆`. The
inequalities among the absolute constants of the tests (`gradAccept`, `gradReject`, `valueRadius`, `markov`) are
in `Abs.Valid`.
-/

open Real

namespace BcoDim

/-- The parameters of the origin. -/
structure OriginParams where
  /-- The dimension. -/
  n : ℕ
  /-- The accuracy. -/
  G : ℝ
  /-- The anchor's level `C₁ h` is the descent's initial gap. -/
  C1 : ℝ
  /-- The level `h`. -/
  h : ℝ
  /-- The descent's target `η`. -/
  η : ℝ
  /-- The Lipschitz constant of the loss in the frame. -/
  Λ : ℝ
  /-- The failure of the origin. -/
  δo : ℝ
  /-- The number of candidates. -/
  m1 : ℕ
  /-- The number of groups of a median. -/
  J : ℕ
  /-- The estimates of a mean of the gradient test. -/
  Ng : ℕ
  /-- The differences of a mean of the value test. -/
  Nv : ℕ
  /-- The variance bound of a play, `v₂ = 2 + (5/2) Λ²`. -/
  v2 : ℝ
  /-- The variance constant of an estimate of the gradient, `c₀ = 4 v₂`. -/
  c0 : ℝ
  /-- The descent's smoothness `β`. -/
  β : ℝ
  /-- The descent's variance `σ²`. -/
  σ2 : ℝ
  /-- The descent's curvature floor `λ_D = η²/(8 C₁ h)`. -/
  lamD : ℝ
  /-- The descent's number of scales. -/
  S : ℕ
  /-- The descent's horizon `T⋆`. -/
  Tst : ℕ
  /-- The variance bound of a difference of the value test, in units of `(C₁ h)²` (`Abs.vVar`). -/
  vVar : ℝ
  /-- The value test's sample constant (`Abs.vN`). -/
  vN : ℝ

namespace OriginParams

variable (O : OriginParams)

/-- The inequalities of the origin (the origin lemma and the descent theorem). -/
structure Valid : Prop where
  pos_n : 1 ≤ O.n
  pos_G : 0 < O.G
  C1_pos : 0 < O.C1
  h_pos : 0 < O.h
  η_pos : 0 < O.η
  Λ_nonneg : 0 ≤ O.Λ
  δo_pos : 0 < O.δo
  δo_lt : O.δo < 1
  /-- The value test reads differences of size at most one: `C₁ h ≤ 1`. -/
  level_le : O.C1 * O.h ≤ 1
  /-- The candidates: `(3/16)^{m₁} ≤ δ_o/2`. -/
  m1_fail : (3 / 16 : ℝ) ^ O.m1 ≤ O.δo / 2
  /-- The medians: `2 m₁ e^{-J/8} ≤ δ_o/2`. -/
  J_fail : 2 * O.m1 * exp (-(O.J : ℝ) / 8) ≤ O.δo / 2
  /-- The variance of a difference of the value test: `2 + Λ²/2 ≤ vVar`. -/
  vVar_ge : 2 + O.Λ ^ 2 / 2 ≤ O.vVar
  /-- The variance of a play (the fourth moment with Cauchy and Schwarz: `E⟨g, u⟩² ≤ (2 + (1 + 3e) s² Λ²)/s²`, below
  `2 + (5/2) Λ²` at `s ≤ 1/2`). -/
  v2_ge : 2 + 5 / 2 * O.Λ ^ 2 ≤ O.v2
  c0_ge : 4 * O.v2 ≤ O.c0
  /-- The gradient test's sample: `N_g ≥ c₀ n^{1/2}/η²`. -/
  Ng_ge : O.c0 * √(O.n : ℝ) / O.η ^ 2 ≤ O.Ng
  /-- The value test's sample: `N_v ≥ vN/(C₁ h)²`. -/
  Nv_ge : O.vN / (O.C1 * O.h) ^ 2 ≤ O.Nv
  /-- The descent's scales: `2^S ≥ β/λ_D`, `S ≥ 1`. -/
  S_ge : O.β / O.lamD ≤ 2 ^ O.S ∧ 1 ≤ O.S
  /-- The descent's curvature floor `λ_D = η²/(8 C₁ h)`. -/
  lamD_eq : O.lamD = O.η ^ 2 / (8 * (O.C1 * O.h))
  /-- `λ_D ≤ β`, so that `S ≥ 1` is forced (round 1's distance part and the bill's term `6Δ`). -/
  lamD_le : O.lamD ≤ O.β
  /-- The smoothness of the descent's objective at the scale `1/2` (HESS): `2 Λ (2/π)^{1/2} ≤ β`. -/
  hess : 2 * O.Λ * √(2 / π) ≤ O.β
  /-- The descent's variance: `n c₀ ≤ σ²`. -/
  σ2_ge : O.n * O.c0 ≤ O.σ2
  /-- The descent's horizon (the descent theorem): `T⋆ ≥ 2304 S² (σ²/η²) log(1 + T⋆) + 23168 S² β C₁ h/η² + 2560`. -/
  Tst_ge : 2304 * (O.S : ℝ) ^ 2 * (O.σ2 / O.η ^ 2) * log (1 + O.Tst) +
    23168 * (O.S : ℝ) ^ 2 * (O.β * (O.C1 * O.h) / O.η ^ 2) + 2560 ≤ O.Tst

end OriginParams

/-- The parameters of the tilts. -/
structure TiltParams where
  /-- The number of stages. -/
  K : ℕ
  /-- The failure of the tilts over the run. -/
  δT : ℝ
  /-- The accuracy of a tilt. -/
  δt : ℝ
  /-- The dimension of the span a tilt estimates (`Abs.dS`). -/
  r : ℕ
  /-- The variance constant of an estimate of the gradient (`OriginParams.c0`). -/
  c0 : ℝ
  /-- The number of groups of a median. -/
  Jt : ℕ
  /-- The estimates of a group. -/
  Nt : ℕ

namespace TiltParams

variable (T : TiltParams)

/-- The inequalities of the tilts (the clip lemma). -/
structure Valid : Prop where
  δT_pos : 0 < T.δT
  δt_pos : 0 < T.δt
  c0_nonneg : 0 ≤ T.c0
  Nt_pos : 1 ≤ T.Nt
  /-- The radius of a median of means: `2 (r c₀/N_t)^{1/2} ≤ δ_t`. -/
  Nt_ok : 2 * √(T.r * T.c0 / T.Nt) ≤ T.δt
  /-- The union over the stages and the span's directions: `r K e^{-J_t/8} ≤ δ_T`. -/
  Jt_ok : T.r * T.K * exp (-(T.Jt : ℝ) / 8) ≤ T.δT

end TiltParams

end BcoDim
