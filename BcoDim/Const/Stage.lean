/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Core
public import BcoDim.Const.Mom

@[expose] public section

/-!
# The parameters of a stage at the regime (R') and its shares

A stage (the octave without the leader, Lemma 5.5 of the paper with Lemmas D.2 to D.5) is read at the parameters
of an octave (`Count.OctParams`: the
dimension `n`, the accuracy `G`, the probe scale `s`, the depth `D`, the radius `R = R₀`, the constants `C₀`, `M`,
`B₀`, `C_L`) and four more: the moment `p` of item 3 with its factor `Λ_q`, the confidence `δ'` of item 6, the
threshold constant `c₃` of item 3, the dimension `d_S` of the held span, and the bound `w` on the Gaussian width of
the far body on which the stage's error is read.

`StageParams.Regime'` is the regime (R'): the conditions that the items themselves need (positivity, the lag
`κ ≤ n^{1/4}`, `C₀` and `M` above their logarithms, the contraction `16 h L_U ≤ 1`, `T_B ≥ 10`, `432 C_L² ≤ n`, the
batch `4 ≤ B₀ ≤ n`), with no share condition: the shares are what the items give, as explicit functions of the
parameters (the shares lemma, in the form the Lean items prove):

* `b₄ = (D/(γG)) (2R²/(C₀B₀))^{1/2}` (item 4), `b₃ = c₃ b₄` (the threshold of item 3);
* `b₅ = (D/(γG)) W₂` (item 5 for the calibrated stage of the class (N3), the bias of the chain at step `h/2` being
  at most `W₂ = (W2sq)^{1/2}`) and the burn-in `b_bu = (D/(γG)) e^{-M} ((R²/(2C₀) + 16R²)^{1/2} + W₂)`;
* `b_ng = b₃ + b₄ + b₅ + b_bu`, the part of the error that is not Gaussian, `D |e^{ng}| ≤ b_ng G`;
* Lemma D.5 of the paper at the confidence `δ'`, with `t = (2 log(1/δ'))^{1/2}`:
  `b_Lip = (L₀/G)(π w + 3D t)` on the far body inside `3D B₂` (`π/2` times the width of `K ∪ -K`, at most `2w`),
  `b_S = D L₀ ((π/2) d_S^{1/2} + t)/G + b_ng` on the span, and `γ L₀ ((π/2) n^{1/2} + t)/R` on the whole space;
* `b_F = b_Lip + 3 b_ng`;
* the failure of a stage `p_st = (Λ_q (75 C_L² η γ)^{1/2} / (b₃ γG/D))^p + 3δ' + 180/(B₀ b) + 20 B₀/b` (Markov's
  inequality on item 3 at the moment `p`, the three tails of item 6, the noise event of the class (N3), with
  `b = M ⌈2T/B₀⌉` the burn-in steps).

The good event of a stage is `StageGood P b_F b_S` (Stage/Spec/BatchUla.lean) on spans of dimension at most `d_S`.
-/

open Real

namespace BcoDim

/-- The parameters of a stage at the regime (R'). -/
structure StageParams extends Count.OctParams where
  /-- The moment of item 3. -/
  p : ℕ
  /-- The factor of the moment bound of item 3 at the moment `p` (Lemma D.2 of the paper). -/
  Λq : ℝ
  /-- The confidence of item 6. -/
  δ' : ℝ
  /-- The threshold of item 3, `b₃ = c₃ b₄`. -/
  c3 : ℝ
  /-- The dimension of the held span. -/
  dS : ℕ
  /-- The bound on the Gaussian width of the far body. -/
  w : ℝ

namespace StageParams

variable (S : StageParams)

/-- The factor `D/(γG)` that turns a bound on a point of the chain into a share of `G` on a point of norm `D`. -/
noncomputable def unitInv : ℝ := S.D / (S.γ * S.G)

/-- The share of item 4, `b₄ = (D/(γG)) (2R²/(C₀B₀))^{1/2}`. -/
noncomputable def b4 : ℝ := S.unitInv * √(2 * S.R ^ 2 / (S.C0 * S.B0))

/-- The threshold of item 3, `b₃ = c₃ b₄`. -/
noncomputable def b3 : ℝ := S.c3 * S.b4

/-- The share of item 5, `b₅ = (D/(γG)) W₂`. -/
noncomputable def b5 : ℝ := S.unitInv * √S.W2sq

/-- The share of the burn-in, `(D/(γG)) e^{-M} ((R²/(2C₀) + 16R²)^{1/2} + W₂)`. -/
noncomputable def bbu : ℝ :=
  S.unitInv * (exp (-(S.M : ℝ)) * (√(S.R ^ 2 / (2 * S.C0) + 16 * S.R ^ 2) + √S.W2sq))

/-- The part of the error that is not Gaussian, `b_ng = b₃ + b₄ + b₅ + b_bu`. -/
noncomputable def bng : ℝ := S.b3 + S.b4 + S.b5 + S.bbu

/-- The Gaussian tail factor at the confidence `δ'`, `(2 log(1/δ'))^{1/2}`. -/
noncomputable def tail : ℝ := √(2 * log (1 / S.δ'))

/-- The Gaussian part of the error on the far body, `b_Lip = (L₀/G)(π w + 3D t)`. -/
noncomputable def bLip : ℝ := S.L0 / S.G * (π * S.w + 3 * S.D * S.tail)

/-- The share on the far body, `b_F = b_Lip + 3 b_ng`. -/
noncomputable def bF : ℝ := S.bLip + 3 * S.bng

/-- The share on the span, `b_S = D L₀ ((π/2) d_S^{1/2} + t)/G + b_ng`. -/
noncomputable def bS : ℝ := S.D * S.L0 * (π / 2 * √(S.dS : ℝ) + S.tail) / S.G + S.bng

/-- The Gaussian part of the error in norm, in units of `R`: `γ L₀ ((π/2) n^{1/2} + t)/R`. -/
noncomputable def bNorm : ℝ := S.γ * S.L0 * (π / 2 * √(S.n : ℝ) + S.tail) / S.R

/-- The bound of the error in norm on the good event (the shares lemma): `L₀ ((π/2) n^{1/2} + t) + b_ng G/D`, that
is `L_st ℓ_f n^{1/2} + b_ng G/D` with `ℓ_f = π/2 + (2 log(1/δ')/n)^{1/2}`. -/
noncomputable def eNorm : ℝ := S.L0 * (π / 2 * √(S.n : ℝ) + S.tail) + S.bng * S.G / S.D

/-- The root of the second moment of item 3, `(75 C_L² η γ)^{1/2}`. -/
noncomputable def m3 : ℝ := √(75 * S.CL ^ 2 * S.η * S.γ)

/-- The failure of item 3 at the threshold `b₃ γG/D`, by Markov's inequality at the moment `p`. -/
noncomputable def item3Fail : ℝ := (S.Λq * S.m3 / (S.b3 * (S.γ * S.G / S.D))) ^ S.p

/-- The burn-in steps of the calibrated stage, `M ⌈2T/B₀⌉`. -/
noncomputable def burn : ℕ := S.M * ⌈2 * S.T / S.B0⌉₊

/-- The failure of the noise event of the calibrated stage, `180/(B₀ b) + 20 B₀/b`. -/
noncomputable def noiseFail : ℝ := 180 / (S.B0 * S.burn) + 20 * S.B0 / S.burn

/-- The failure of a stage, `p_st`. -/
noncomputable def pst : ℝ := S.item3Fail + 3 * S.δ' + S.noiseFail

end StageParams

/-- The shares of a stage (the shares lemma, in the form the Lean items prove): the accuracies `b_F` on the
far body and `b_S` on the span, the non-Gaussian part `b_ng`, and the failure `p_st` of the stage's good event, built
from the failure `p_ζ` of the noise event of the class (N3), Chebyshev's `180/(B₀ b) + 20 B₀/b`. -/
structure StageShares where
  /-- The accuracy on the far body. -/
  bF : ℝ
  /-- The accuracy on the span. -/
  bS : ℝ
  /-- The part of the error that is not Gaussian. -/
  bng : ℝ
  /-- The Gaussian part of the error on the far body. -/
  bLip : ℝ
  /-- The bound of the error in norm. -/
  eN : ℝ
  /-- The failure of the noise event of the class (N3). -/
  pζ : ℝ
  /-- The failure of the stage's good event. -/
  pst : ℝ

namespace StageParams

variable (S : StageParams)

/-- The shares of the stage at the parameters `S`. -/
noncomputable def shares : StageShares where
  bF := S.bF
  bS := S.bS
  bng := S.bng
  bLip := S.bLip
  eN := S.eNorm
  pζ := S.noiseFail
  pst := S.pst

/-- The regime (R') of a stage: the conditions of the items (`Count.RegimeCore`), no padding, no share condition. -/
structure Regime' : Prop extends Count.RegimeCore S.toOctParams where
  /-- No padding at (R'): the far body's width enters `b_F` instead. -/
  Cpad_zero : S.Cpad = 0
  p_pos : 1 ≤ S.p
  Λq_pos : 0 < S.Λq
  δ'_pos : 0 < S.δ'
  δ'_lt : S.δ' < 1
  c3_pos : 0 < S.c3
  dS_pos : 1 ≤ S.dS
  w_nonneg : 0 ≤ S.w
  /-- The abort radius: `‖x̄‖ ≤ ‖m‖ + γ ‖e‖ ≤ (3 + b_ng + b_norm) R ≤ 12 R`. -/
  norm_le : 3 + S.bng + S.bNorm ≤ 12
  /-- The moment of item 3 is even, `p = 2q`. -/
  p_even : S.p = 2 * (S.p / 2)
  /-- The factor of item 3 covers the moment constant (BcoDim/Const/Mom.lean): `momK q ≤ Λ_q^{2q}`. -/
  Λq_mom : Stage.Mom.momK (S.p / 2) ≤ S.Λq ^ S.p

end StageParams

end BcoDim
