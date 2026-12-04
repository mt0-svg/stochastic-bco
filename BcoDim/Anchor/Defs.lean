/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Noise
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

@[expose] public section

/-!
# The anchor's learner: definitions

The learner `A(θ₀, diam)`: Algorithm 1 of Lattimore and György (arXiv 2302.05371) with the precision step
multiplied by `θ₀`. Definitions only; the statements are in `BcoDim.Anchor.Statements`.

## Carriers

Vectors live in `Euc d = EuclideanSpace ℝ (Fin d)` (the space of `BcoDim.Lib.Bandit.Game`) and linear maps in
`L d = Euc d →L[ℝ] Euc d`, the carriers of the surrogate facts of `BcoDim.Vendor.AdversarialBco.Poly.SIF` (`df2Surr`).
The covariance is never square
rooted: the state carries a factor `A` with `Σ = A Aᵀ` and its inverse `S` (`P = Σ⁻¹ = Sᵀ S`). Each round multiplies
them by the explicit factors `(I + X)^{∓1/2}` of the rank-one-plus-identity matrix `I + X = I + c (w wᵀ - I)`
(`sqrtInvFactor`, `sqrtFactor`), so the run is an explicit measurable function of the exploration vectors and the
observations. Any factor serves: the play `μ + A W`, `W ~ N(0, I)`, has law `N(μ, Σ)`, and the algorithm reads
`W_t = Σ_t^{-1/2}(X_t - μ_t)` only through `‖W_t‖`, `g_t = D_t Sᵀ W_t` and `H_t = λ D_t Sᵀ (W_t W_tᵀ - I) S`.

## Indexing

Rounds are `t = 0, 1, ...`; round `t` here is round `t + 1` of the paper. `run p φ σ w z t` is the state before
round `t`: `run … 0` is the paper's `(μ₁, Σ₁)`, and `run … (t + 1)` its `(μ_{t+2}, Σ_{t+2})`. Round `0` plays and
observes but makes no update (`D₀ = 0`); the state after it records `Y₀` as the previous observation.

## Junk values

`Real.sqrt` of a negative number is `0` and `1 / 0 = 0`: the factors are the true `(I + X)^{∓1/2}` only when
`1 - c > 0` and `1 - c + c ‖w‖² > 0`, which the parameter block guarantees on every path (the step bound and the
condition (R6)); `rankCoef` is `0` at `r = 0`, where the rank-one term vanishes anyway. `log` reads `|x|`; `cP ≥ 2`
for `m ≥ 1`. The cloud objects are Bochner integrals, `0` when not integrable; for a Lipschitz loss they are
integrable. `n = 0` or `d = 0` gives junk parameters (divisions by `0`); every statement assumes `1 ≤ d`, `2 ≤ n`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

open BcoDim.Lib.Bandit

namespace BcoDim.Anchor

/-- Linear maps of `ℝ^d`. -/
abbrev L (d : ℕ) := Euc d →L[ℝ] Euc d

/-- The law of an exploration vector. -/
noncomputable abbrev gam (d : ℕ) : Measure (Euc d) := stdGaussian (Euc d)

/-! ## The parameter block -/

/-- The absolute constants: the truncation levels `C_W`, `C_D`, the learning rate `c_η`, the curvature weight `c_λ`,
the range of the potential `C_F`, the exponent `m` of `c_P`, and the constant `C_hor` of the anchor's explicit horizon
`n₁ = ⌈C_hor d³ log⁸(2d/h)/h²⌉`. -/
structure LGConst where
  CW : ℝ
  CD : ℝ
  ceta : ℝ
  clam : ℝ
  CF : ℝ
  m : ℕ
  Chor : ℝ

/-- The inputs of `A(θ₀, diam)` other than the loss: the constants, the horizon `n`, the weight `θ₀` of the
precision step, the diameter `diam` and the start `x₀`. -/
structure LGPar (d : ℕ) where
  k : LGConst
  n : ℕ
  theta0 : ℝ
  diam : ℝ
  x0 : Euc d

/-- The learner of the anchor, `A(1/2, d^{1/2})` from the origin. -/
noncomputable def anchorPar (k : LGConst) (d n : ℕ) : LGPar d := ⟨k, n, 1 / 2, √(d : ℝ), 0⟩

namespace LGPar

variable {d : ℕ} (p : LGPar d)

/-- `c_P = max(2, n, d, diam)^m`. -/
noncomputable def cP : ℝ := (max (max 2 (p.n : ℝ)) (max (d : ℝ) p.diam)) ^ p.k.m

/-- `L_P = log c_P`. -/
noncomputable def LP : ℝ := log p.cP

/-- `W_max = C_W (d L_P)^{1/2}`. -/
noncomputable def Wmax : ℝ := p.k.CW * √(d * p.LP)

/-- `D_max = C_D (1 + diam/d) L_P^{1/2}`. -/
noncomputable def Dmax : ℝ := p.k.CD * (1 + p.diam / d) * √p.LP

/-- `η = (c_η / D_max) min((d/n)^{1/2}, 1/(d L_P^{1/2}))`. -/
noncomputable def eta : ℝ := p.k.ceta / p.Dmax * min (√((d : ℝ) / p.n)) (1 / (d * √p.LP))

/-- `F_max = C_F d² L_P³`. -/
noncomputable def Fmax : ℝ := p.k.CF * (d : ℝ) ^ 2 * p.LP ^ 3

/-- `λ = c_λ / (F_max L_P)^{1/2}`. -/
noncomputable def lam : ℝ := p.k.clam / √(p.Fmax * p.LP)

/-- `β² = (2 - λ)/λ`. -/
noncomputable def beta2 : ℝ := (2 - p.lam) / p.lam

/-- `Σ_max⁻¹ = (n d²/diam² + d n²/4 + n)²`. -/
noncomputable def SigInvMax : ℝ := (p.n * (d : ℝ) ^ 2 / p.diam ^ 2 + d * (p.n : ℝ) ^ 2 / 4 + p.n) ^ 2

/-- The depth radius `D₁ = (2 F_max)^{1/2}`. -/
noncomputable def D1 : ℝ := √(2 * p.Fmax)

/-- The scale of the first cloud: `Σ₁ = (diam/d)² I`, `A₁ = (diam/d) I`. -/
noncomputable def sig1 : ℝ := p.diam / d

/-- The weight of a read in the precision, `W = θ₀ η λ / 4` (`η λ / 8` at `θ₀ = 1/2`). -/
noncomputable def wRead : ℝ := p.theta0 * p.eta * p.lam / 4

end LGPar

/-! ## One round -/

/-- The state before a round: the centre `μ`, a factor `A` of the covariance (`Σ = A Aᵀ`), its inverse `S`, and the
observation of the previous round. -/
structure LGState (d : ℕ) where
  mu : Euc d
  A : L d
  S : L d
  yprev : ℝ

variable {d : ℕ}

/-- The play of a round with exploration vector `w`: `X = μ + A w`. -/
def LGState.play (s : LGState d) (w : Euc d) : Euc d := s.mu + s.A w

/-- The coefficient of the rank-one part: `a I + ((q - a)/r) w wᵀ` maps `w` to `q w` when `r = ‖w‖²`. -/
noncomputable def rankCoef (a q r : ℝ) : ℝ := if r = 0 then 0 else (q - a) / r

/-- `(I + c (w wᵀ - I))^{1/2} = (1 - c)^{1/2} I + b w wᵀ`, the eigenvalue on `w` being `(1 - c + c ‖w‖²)^{1/2}`. -/
noncomputable def sqrtFactor (c : ℝ) (w : Euc d) : L d :=
  √(1 - c) • ContinuousLinearMap.id ℝ (Euc d) +
    rankCoef (√(1 - c)) (√(1 - c + c * ‖w‖ ^ 2)) (‖w‖ ^ 2) • InnerProductSpace.rankOne ℝ w w

/-- `(I + c (w wᵀ - I))^{-1/2}`, the inverse of `sqrtFactor c w`. -/
noncomputable def sqrtInvFactor (c : ℝ) (w : Euc d) : L d :=
  (1 / √(1 - c)) • ContinuousLinearMap.id ℝ (Euc d) +
    rankCoef (1 / √(1 - c)) (1 / √(1 - c + c * ‖w‖ ^ 2)) (‖w‖ ^ 2) • InnerProductSpace.rankOne ℝ w w

namespace LGPar

variable (p : LGPar d)

/-- The truncated difference `D_t = 1{|Y_t - Y_{t-1}| ≤ D_max, ‖W_t‖ ≤ W_max} (Y_t - Y_{t-1})`, and `D₀ = 0`. -/
noncomputable def dtrunc (t : ℕ) (yprev : ℝ) (w : Euc d) (y : ℝ) : ℝ :=
  if t = 0 then 0 else if |y - yprev| ≤ p.Dmax ∧ ‖w‖ ≤ p.Wmax then y - yprev else 0

/-- The coefficient of the precision step: `P_{t+1} = Sᵀ (I + c (W Wᵀ - I)) S` with `c = θ₀ η λ D_t / 4`. -/
noncomputable def precCoef (D : ℝ) : ℝ := p.theta0 * p.eta * p.lam * D / 4

/-- One round: from the state `s`, the exploration vector `w` and the observation `y` at the play `s.play w`,
`μ' = μ - η Σ g = μ - η D A w`, `P' = P + θ₀ (η/4) H`, through the factors `A' = A (I + X)^{-1/2}`,
`S' = (I + X)^{1/2} S`, `X = c (w wᵀ - I)`. -/
noncomputable def step (t : ℕ) (s : LGState d) (w : Euc d) (y : ℝ) : LGState d :=
  let D := p.dtrunc t s.yprev w y
  let c := p.precCoef D
  ⟨s.mu - (p.eta * D) • s.A w, s.A.comp (sqrtInvFactor c w), (sqrtFactor c w).comp s.S, y⟩

/-- The first state: `μ₁ = x₀`, `A₁ = (diam/d) I`, `S₁ = (d/diam) I`. -/
noncomputable def init : LGState d :=
  ⟨p.x0, p.sig1 • ContinuousLinearMap.id ℝ (Euc d), p.sig1⁻¹ • ContinuousLinearMap.id ℝ (Euc d), 0⟩

/-- The run on the loss `φ` read with noise `σ z_t`: the state before round `t`, for exploration vectors `w` and
noise `z`. Round `t` plays `X_t = (run t).play (w t)` and observes `Y_t = φ X_t + σ z_t`. -/
noncomputable def run (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) : ℕ → LGState d
  | 0 => p.init
  | t + 1 => p.step t (run φ σ w z t) (w t) (φ ((run φ σ w z t).play (w t)) + σ * z t)

/-- The play of round `t` of the run. -/
noncomputable def runPlay (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (t : ℕ) : Euc d :=
  (p.run φ σ w z t).play (w t)

end LGPar

/-! ## The objects of a cloud -/

/-- `tr P = Σ_i ‖S e_i‖²`, the trace of the precision `P = Sᵀ S`. -/
noncomputable def precTrace (S : L d) : ℝ := ∑ i, ‖S (EuclideanSpace.single i 1)‖ ^ 2

/-- The level of a cloud, `F = E φ(μ + A W)`. -/
noncomputable def cloudMean (φ : Euc d → ℝ) (s : LGState d) : ℝ := ∫ w, φ (s.play w) ∂(gam d)

/-- The mean gradient of a cloud, `ḡ = E[φ(X) Σ⁻¹(X - μ)] = E[φ(μ + A W) Sᵀ W]`, the gradient at `μ` of the
Gaussian smoothing of `φ`. -/
noncomputable def cloudGrad (φ : Euc d → ℝ) (s : LGState d) : Euc d :=
  ∫ w, φ (s.play w) • ContinuousLinearMap.adjoint s.S w ∂(gam d)

/-- The mean Hessian of a cloud, `H̄ = E[φ(μ + A W) Sᵀ (W Wᵀ - I) S]`. -/
noncomputable def cloudHess (φ : Euc d → ℝ) (s : LGState d) : L d :=
  ∫ w, φ (s.play w) • (ContinuousLinearMap.adjoint s.S).comp
    ((InnerProductSpace.rankOne ℝ w w - ContinuousLinearMap.id ℝ (Euc d)).comp s.S) ∂(gam d)

/-- The whitened mean Hessian `M = Aᵀ H̄ A = E[φ(μ + A W)(W Wᵀ - I)]`. -/
noncomputable def cloudM (φ : Euc d → ℝ) (s : LGState d) : L d :=
  ∫ w, φ (s.play w) • (InnerProductSpace.rankOne ℝ w w - ContinuousLinearMap.id ℝ (Euc d)) ∂(gam d)

/-- The potential at a point `v`: `Φ(v) = ½ |μ - v|²_P = ½ ‖S (μ - v)‖²`. -/
noncomputable def pot (s : LGState d) (v : Euc d) : ℝ := ‖s.S (s.mu - v)‖ ^ 2 / 2

/-- The whitened depth of a point `v` in the cloud of `s`: `|Σ^{-1/2}(v - μ)| = ‖S (v - μ)‖`. -/
noncomputable def depth (s : LGState d) (v : Euc d) : ℝ := ‖s.S (v - s.mu)‖

/-! ## The stability events -/

/-- (a) and (b) of `E_t` for the state `s` (the covariance `Σ_{t+1}`): `Σ ⪯ 2 Σ₁`, that is `‖Aᵀ x‖² ≤ 2 σ₁² ‖x‖²`, and
`tr Σ⁻¹ ≤ Σ_max⁻¹`. -/
def LGPar.StabAB (p : LGPar d) (s : LGState d) : Prop :=
  (∀ x : Euc d, ‖ContinuousLinearMap.adjoint s.A x‖ ^ 2 ≤ 2 * p.sig1 ^ 2 * ‖x‖ ^ 2) ∧ precTrace s.S ≤ p.SigInvMax

/-- (c) of `E_t`: `|E_t Y_{t+1} - Y_t| ≤ D_max / 2`, read on the state after the round of `Y_t`, whose next mean
observation is the level of its cloud. -/
def LGPar.StabC (p : LGPar d) (φ : Euc d → ℝ) (s : LGState d) : Prop := |cloudMean φ s - s.yprev| ≤ p.Dmax / 2

/-! ## The probability setting -/

/-- The probability setting under the noise class N3 (BcoDim/Lib/Bandit/N3/Noise.lean): the noise `Z t` of round `t` has
law `N t`, `N ∈ noiseN3` (each round `1`-subgaussian, of its own law), in place of `N(0, 1)`. -/
structure LGSettingN (d : ℕ) (Ω : Type*) [mΩ : MeasurableSpace Ω] where
  P : Measure Ω
  [isProb : IsProbabilityMeasure P]
  F : Filtration ℕ mΩ
  W : ℕ → Ω → Euc d
  Z : ℕ → Ω → ℝ
  N : NoiseSeq
  hN : N ∈ noiseN3
  measW : ∀ t, Measurable[F (t + 1)] (W t)
  measZ : ∀ t, Measurable[F (t + 1)] (Z t)
  indep : ∀ t, Indep (MeasurableSpace.comap (fun ω => (W t ω, Z t ω)) inferInstance) (F t) P
  law : ∀ t, P.map (fun ω => (W t ω, Z t ω)) = (gam d).prod (N t : Measure ℝ)

namespace LGSettingN

variable {Ω : Type*} [MeasurableSpace Ω] (G : LGSettingN d Ω)

/-- The exploration sequence of a sample point. -/
def wseq (ω : Ω) : ℕ → Euc d := fun t => G.W t ω

/-- The noise sequence of a sample point. -/
def zseq (ω : Ω) : ℕ → ℝ := fun t => G.Z t ω

end LGSettingN

end BcoDim.Anchor
