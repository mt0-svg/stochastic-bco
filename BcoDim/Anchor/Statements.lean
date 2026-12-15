/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Defs
public import BcoDim.Lib.Bandit.RadialExt
public import BcoDim.Lib.Probability.Gaussian.GaussianWidth

@[expose] public section

/-!
# The anchor's learner and the width: the targets

Every target is a `Prop`; a module proves it as a theorem named after it in lower camel case
(`theoremMOD : TheoremMOD`). Nothing here is assumed: a target is open until its theorem is proved. The statements
read the definitions of `Defs.lean`.

## Events as predicates on a path

A probability bound is stated as `P {ω | ¬ Good (W ω) (Z ω)} ≤ δ` with `Good` an explicit predicate of the
exploration and noise sequences, never as "there is an event". So a later phase whose loss depends on earlier phases
can integrate the bound over them, and two statements on the same run combine by a union bound on explicit events.

## The constants

The theorems hold for every `k : LGConst` with `k.Valid` (the fields `R1` to `R8`) and at every `(d, n)` where
`(anchorPar k d n).SizeOK` (the size conditions, polynomial in `n` and `d` against `c_P = max(2, n, d)^m`), and its
explicit horizon `n₁ = ⌈C_hor d³ log⁸(2d/h)/h²⌉` meets `5 F_max/η ≤ h n₁`
(`LGConst.HorizonOK`). `ExistsValid` asserts one `k` meeting the three. A reader uses these predicates through
`ExistsValid`.

## Choices of the statements

The regret bound comes from item 2 of Theorem 3.3 of the paper in expectation, with no bridge to
`BcoDim.Vendor.AdversarialBco.TheoremUW` and no regret event; a bound on the realised regret with high probability is not a target. Theorem 3.3 of the
paper is stated once at a comparator `v` fixed before the run with `ρ_v ≤ 9.9`; the centre-depth proposition is its
instances `v = c` and `v = 0`, with no statement of its own; the kept share of the curvature,
`(1 - θ₀)(ηλ/8) Σ_s |μ_s - v|²_{H̄_s}`, leaves the potential (the algorithm keeps `θ₀ = 1/2`); and the anchor's horizon
is explicit, with `F_max/η` in place of `R⋆_n`.

## Not stated here

The selection of the frame by estimated costs (the second part of Lemma 3.5 of the paper), the regret bound in its
polylog form (from Lemma 3.4 of the paper, the two branches of `F_max/η`), Lemmas C.2, C.4, C.5 and C.7 of the paper,
and the focus lemma.

Junk values: `ENNReal.ofReal` of a negative number is `0` (never: `n ≥ 2`); the depth and potential read `S`, the
inverse factor carried by the run (no matrix inverse is taken). `regret` sums read the plays of rounds `0, …, n - 1`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

variable {d : ℕ}

/-! ## The constants -/

/-- The fields `R1` to `R8` at `θ₀ = 1/2` and the focus factor `ρ_max = 9.9` (`(1 + ρ_max)^{1/2} ≤ 3.31`), with the positivity
the block needs. -/
structure LGConst.Valid (k : LGConst) : Prop where
  pos : 0 < k.ceta ∧ 0 < k.clam ∧ 1 ≤ k.CF
  R1 : 3 ≤ k.CW
  R2 : 15 ≤ k.CD
  R3 : 6 ≤ k.m
  R4 : k.ceta * k.CW ≤ 1 / √2
  R5 : k.clam ≤ 1 / 10
  R6 : k.ceta * k.clam * k.CW ^ 2 ≤ √k.CF ∧ 137 * k.clam ≤ √k.CF
  R7 : (16 / k.clam + 1100 * (1 + 9.9) * k.ceta) / √k.CF + (31 * (1 + 9.9) * k.ceta ^ 2 + 1) / k.CF +
      10 * (1 / 2) ^ 2 * k.ceta ^ 2 * k.clam / (k.CF * √k.CF) ≤ 1 / 2
  R8 : 248 * (1 / 2) * k.ceta * k.clam / √k.CF + 4.4 * (1 / 2) ^ 2 * k.ceta ^ 2 * k.clam ^ 2 / k.CF +
      (1 / 2) * k.ceta * k.clam / (4 * k.CD * √k.CF) ≤ 1 / 20
  /-- `K1`, in the separated constants; it follows from `R1`,
  `R4` and `R5`. -/
  K1 : k.ceta ≤ 1 / 4 ∧ k.clam ≤ 0.105

/-! ## The width's block -/

namespace LGPar

variable (p : LGPar d)

/-- `κ = θ₀ η / 4`, the step of the precision (`P' = P + κ H`). -/
noncomputable def kap : ℝ := p.theta0 * p.eta / 4

/-- `ȳ = κ λ D_max (W_max² + 1)`, the largest relative step of a quadratic form of the precision. -/
noncomputable def ybar : ℝ := p.kap * p.lam * p.Dmax * (p.Wmax ^ 2 + 1)

/-- `ε_B = 330 κ λ D_max (n L)^{1/2}`, `L = 3 d L_P`. -/
noncomputable def epsB : ℝ := 330 * p.kap * p.lam * p.Dmax * √(p.n * (3 * d * p.LP))

/-- `ε₂ = ε_B (1 + ȳ) + κ λ/d + 0.97 n κ λ D_max ȳ`. -/
noncomputable def epsTwo : ℝ :=
  p.epsB * (1 + p.ybar) + p.kap * p.lam / d + 0.97 * p.n * p.kap * p.lam * p.Dmax * p.ybar

/-- `ε₁ = e^{ε₂} (2 ε_B + κ λ/d)`. -/
noncomputable def epsOne : ℝ := Real.exp p.epsTwo * (2 * p.epsB + p.kap * p.lam / d)

/-- `ε_S = ε₁ (1 + 2^{1/2} (Σ_max⁻¹)^{1/2}/c_P)² + 8 Σ_max⁻¹/c_P`. -/
noncomputable def epsS : ℝ :=
  p.epsOne * (1 + √2 * √p.SigInvMax / p.cP) ^ 2 + 8 * p.SigInvMax / p.cP

/-! ## The remainders of the Hessian lemma at the focus radius -/

/-- The focus level `q = (log 2)²/L_P` of the split comparison (`BcoDim.Vendor.AdversarialBco.Poly.SIF.surr_sc`). -/
noncomputable def focusQ : ℝ := Real.log 2 ^ 2 / p.LP

/-- `κ = λ/((1 - λ)(1/2)^{1/2})`, the constant of the split comparison. -/
noncomputable def focusKap : ℝ := p.lam / ((1 - p.lam) * √(1 / 2))

/-- The tail level of the surrogate's variable, `T = q/(κ² β²)`, `β² = (2 - λ)/λ`. -/
noncomputable def focusT : ℝ := p.focusQ / (p.focusKap ^ 2 * p.beta2)

/-- The two remainders of the Hessian lemma at a point of whitened depth at most `3.31 D₁` in a cloud with
`‖x‖ ≤ 2^{1/2} σ₁ ‖S x‖` (`Learner/Hess2.lean`, `focus_core`, at `K = 1`): `κ σ (τ_q (ρ² + β² d) + E_T (ρ²/T + β²))`
with `σ = 2^{1/2} σ₁`, `ρ = 3.31 D₁`, `τ_q = exp(-(log 2 - q/2)²/(2q))/2`, `E_T = 8 · 2^{d/2} e^{-T/8}`. -/
noncomputable def focusErr : ℝ :=
  p.focusKap * (√2 * p.sig1) *
    (Real.exp (-((Real.log 2 - p.focusQ / 2) ^ 2 / (2 * p.focusQ))) / 2 * ((3.31 * p.D1) ^ 2 + p.beta2 * d) +
      8 * √2 ^ d * Real.exp (-(p.focusT / 8)) * ((3.31 * p.D1) ^ 2 / p.focusT + p.beta2))

end LGPar

/-- The size conditions at `(d, n)`: the fields `Pa` to `Pd`, with `Pc` in the form of the Hessian lemma (the
remainders `focusErr` at most `2/n`; they are of order `c_P^{-1/2}`, while item (f) of the surrogate lemma of
Lattimore and György states `c_P^{-1}`, which does not hold as printed); and the width block's fields `K2b`, `K2c`,
`K3` and `K4`, which hold at every horizon. -/
structure LGPar.SizeOK (p : LGPar d) : Prop where
  Pa : 6 * p.Dmax * √(2 * (1 + 9.9) * p.Fmax) * p.cP ^ (-(1 / 4 : ℝ)) ≤ p.lam / p.n
  Pb : 6 * p.lam * p.Dmax * (d + 1) * p.cP ^ (-(1 / 4 : ℝ)) ≤
      min (p.lam / (2 * p.n * p.Fmax)) (min (p.lam / (d * p.n)) (1 / (p.n * p.SigInvMax)))
  Pc : p.focusErr ≤ 2 / p.n
  Pd : √p.SigInvMax ≤ 0.26 * √(d : ℝ) * p.cP
  /-- The two conditions on `c_P` (they hold at every `n ≥ 2`, `d ≥ 1`
  once `m ≥ 24`: `10⁴ n Σ_max⁻¹ ≤ 9·10⁴ max(2, n, d)⁷`). -/
  K2b : 2 * (p.n : ℝ) ^ 3 ≤ p.cP
  K2c : 10 ^ 4 * p.n * p.SigInvMax ≤ p.cP
  /-- The sandwich of Lemma C.2 of the paper is tight. -/
  K3 : p.epsTwo ≤ 1 / 5
  K4 : p.epsS ≤ 1 / 10

/-- The anchor's horizon at level `h`, `n₁ = ⌈C_hor d³ log⁸(2d/h)/h²⌉`: an explicit horizon in place of the least
`n` with `5 R⋆_n/n ≤ h`. -/
noncomputable def anchorHorizon (k : LGConst) (d : ℕ) (h : ℝ) : ℕ :=
  ⌈k.Chor * (d : ℝ) ^ 3 * log (2 * d / h) ^ 8 / h ^ 2⌉₊

/-- The horizon condition, checked once at the explicit horizon: for `d ≥ 1` and `0 < h ≤ 1`, `n₁ ≥ 2`,
`5 F_max/η ≤ h n₁` at `n₁` (`F_max/η` in place of `R⋆_{n₁}`, as in the regret bound of Lemma 3.4 of the paper), and the
part of the width block's conditions that is a condition on the horizon, `n₁ ≥ 3 d L_P` at `n₁`. All three
hold for `C_hor` large against the other constants (`L_P ≤ C log(2d/h)` at `n₁`), so no constant grows with `d`,
`n` or `h`. -/
def LGConst.HorizonOK (k : LGConst) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ h : ℝ, 0 < h → h ≤ 1 →
    2 ≤ anchorHorizon k d h ∧
    5 * ((anchorPar k d (anchorHorizon k d h)).Fmax / (anchorPar k d (anchorHorizon k d h)).eta) /
      anchorHorizon k d h ≤ h ∧
    3 * d * (anchorPar k d (anchorHorizon k d h)).LP ≤ anchorHorizon k d h

/-- One choice of the constants serves every dimension, horizon and level: `k` is chosen before `d`, `n` and `h`
(seven numbers, so independent of them and of any probability setting), and every bound of this development whose constants
depend on `k` is stated after `k` is fixed. -/
def ExistsValid : Prop :=
  ∃ k : LGConst, k.Valid ∧ (∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK) ∧ k.HorizonOK

/-! ## Theorem 3.3 of the paper -/

/-- The conclusions of Theorem 3.3 of the paper on one path, for the run of `p` on `φ` with noise `σ z` and the
comparator `v`:
1. stability: for every state `t ≤ n` (the paper's `Σ_{t+1}`), `Σ ⪯ 2 Σ₁` and `tr Σ⁻¹ ≤ Σ_max⁻¹`, and for
   `1 ≤ t ≤ n`, `|E Y - Y_prev| ≤ D_max/2`;
2. the potential at `v`: for `t ≤ n`, `½|μ_t - v|²_{P_t} + η Σ_{r<t} (F_r - φ(v)) < F_max`, `F_r` the mean of `φ` on
   the cloud `r`.
At a minimiser `v = x⋆` the sum is `η Σ_r Δ_r ≥ 0`; at another `v` it is at least `-ρ_v F_max`, so every cloud holds
`v` at whitened depth below `(1 + ρ_v)^{1/2} D₁` (the centre-depth bound). -/
def ModGood (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (v : Euc d) (w : ℕ → Euc d) (z : ℕ → ℝ) : Prop :=
  (∀ t ≤ p.n, p.StabAB (p.run φ σ w z t)) ∧
  (∀ t, 1 ≤ t → t ≤ p.n → p.StabC φ (p.run φ σ w z t)) ∧
  (∀ t ≤ p.n, pot (p.run φ σ w z t) v + p.eta * ∑ r ∈ range t, (cloudMean φ (p.run φ σ w z r) - φ v) < p.Fmax)

/-! ## The stopping rule -/

/-- The radius of the stop, `r⋆ = 1 + (2/d)^{1/2} D₁`. -/
noncomputable def LGPar.rStar (p : LGPar d) : ℝ := 1 + √(2 / (d : ℝ)) * p.D1

/-- The three computable conditions of Rule STOP on a state: `Σ ⪯ (2/d) I`, `tr Σ⁻¹ ≤ Σ_max⁻¹`, `|μ| ≤ r⋆`. -/
def LGPar.StopOK (p : LGPar d) (s : LGState d) : Prop :=
  (∀ x : Euc d, ‖ContinuousLinearMap.adjoint s.A x‖ ^ 2 ≤ 2 / d * ‖x‖ ^ 2) ∧ precTrace s.S ≤ p.SigInvMax ∧
    ‖s.mu‖ ≤ p.rStar

/-- **The stopping rule, item (a).** On the conclusions of Theorem 3.3 of the paper at a minimiser in the
unit ball, no state of the run of
`A(1/2, d^{1/2})` fails the conditions of the stop, so the stopped run equals the run. (Part (b), the bounds on every
path of the stopped run, holds by construction of the stopped learner.) The minimality makes the sum of the potential
nonnegative, which the bound `|μ_t - x⋆| ≤ (2/d)^{1/2} D₁` needs. -/
def RuleStopA : Prop :=
  ∀ (k : LGConst) (d n : ℕ), 1 ≤ d → k.Valid → ∀ (φ : Euc d → ℝ), ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ →
    ∀ xs : Euc d, (∀ x, φ xs ≤ φ x) → ‖xs‖ ≤ 1 → ∀ (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ),
      ModGood (anchorPar k d n) φ σ xs w z → ∀ t ≤ n, (anchorPar k d n).StopOK ((anchorPar k d n).run φ σ w z t)

/-! ## The trace inequality -/

/-- **The trace inequality**, eigenvalue form: `x ≤ log(1 + x) + x²` for `|x| ≤ 1/2`. Applied to the two eigenvalues of
`X = c (w wᵀ - I)` (`c(‖w‖² - 1)` once, `-c` with multiplicity `d - 1`) it is `tr X ≤ log det(I + X) + ‖X‖²_F`. -/
def LemmaTR : Prop := ∀ x : ℝ, |x| ≤ 1 / 2 → x ≤ log (1 + x) + x ^ 2

/-- The trace inequality for the precision step: with `r = ‖w‖²`, `|c| ≤ 1/2` and `|c (r - 1)| ≤ 1/2`,
`tr X = c (r - d)`, `log det(I + X) = log(1 + c(r - 1)) + (d - 1) log(1 - c)` and
`‖X‖²_F = c² ((r - 1)² + (d - 1))`. -/
def LemmaTRStep : Prop :=
  ∀ (d : ℕ) (c r : ℝ), 1 ≤ d → |c| ≤ 1 / 2 → |c * (r - 1)| ≤ 1 / 2 →
    c * (r - d) ≤ log (1 + c * (r - 1)) + (d - 1) * log (1 - c) + c ^ 2 * ((r - 1) ^ 2 + (d - 1))

/-! ## Lemma 3.5 of the paper and the expected regret of the run -/

/-- The loss the anchor's learner reads, `φ = (2/5) e`, `e = ext f` the radial extension of `f`. A play
`x` is played physically at `retr x`. -/
noncomputable def anchorLoss (f : Euc d → ℝ) : Euc d → ℝ := fun x => (2 / 5) * ext f x

/-! ## Lemma C.3 and Proposition C.1 of the paper -/

/-- The cut level set of Proposition C.1 of the paper, `K' = {e ≤ ℓ₀} ∩ {y : |y - μ_T|_{P_T} ≤ D₁}`, in the frame
of the cloud `s`: its image under `y ↦ S (y - μ)`. -/
noncomputable def cutFrame (p : LGPar d) (e : Euc d → ℝ) (l0 : ℝ) (s : LGState d) : Set (Euc d) :=
  (fun y => s.S (y - s.mu)) '' ({y | e y ≤ l0} ∩ {y | ‖s.S (y - s.mu)‖ ≤ p.D1})

/-! ## Under the noise class N3

The statements above that read a probability setting, on a setting of the class N3 (`LGSettingN`): the noise of
round `t` is `σ Z_t` with `Z_t` of law `N t`, `N ∈ noiseN3`, each round `1`-subgaussian of its own law. -/

/-- **Theorem 3.3 of the paper** under the noise class N3. -/
def TheoremMODN : Prop :=
  ∀ k : LGConst, k.Valid → ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK →
    ∀ φ : Euc d → ℝ, ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ →
    ∀ v : Euc d, ‖v‖ ≤ √(d : ℝ) →
      (∀ x, (anchorPar k d n).eta * n * (φ v - φ x) ≤ 9.9 * (anchorPar k d n).Fmax) →
    ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (G : LGSettingN d Ω),
      G.P {ω | ¬ ModGood (anchorPar k d n) φ σ v (G.wseq ω) (G.zseq ω)} ≤ ENNReal.ofReal (6 / n)

/-- **Lemma 3.5 of the paper** and the expected regret of the run, under the noise class N3. -/
def LemmaAnchorMN : Prop :=
  RadialExtFacts →
  ∀ k : LGConst, k.Valid → (∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK) → k.HorizonOK →
  ∀ d : ℕ, 1 ≤ d → ∀ f : Euc d → ℝ, f ∈ LossB d →
  ∀ xo ∈ Metric.closedBall (0 : Euc d) 1, (∀ x ∈ Metric.closedBall (0 : Euc d) 1, f xo ≤ f x) →
  ∀ h : ℝ, 0 < h → h ≤ 1 →
    let n₁ := anchorHorizon k d h
    let p := anchorPar k d n₁
    (∀ (w : ℕ → Euc d) (z : ℕ → ℝ), ModGood p (anchorLoss f) (2 / 5) xo w z →
      (∀ t ≤ n₁, (∀ x : Euc d, ‖ContinuousLinearMap.adjoint (p.run (anchorLoss f) (2 / 5) w z t).A x‖ ^ 2 ≤
          2 / d * ‖x‖ ^ 2) ∧ depth (p.run (anchorLoss f) (2 / 5) w z t) xo < p.D1) ∧
      n₁ ≤ 2 * ((range n₁).filter fun t =>
          (5 / 2) * cloudMean (anchorLoss f) (p.run (anchorLoss f) (2 / 5) w z t) - f xo ≤ h).card) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (G : LGSettingN d Ω),
      Integrable (fun ω => ∑ t ∈ range n₁,
        (f (retr (p.runPlay (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t)) - f xo)) G.P ∧
      ∫ ω, ∑ t ∈ range n₁, (f (retr (p.runPlay (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t)) - f xo) ∂G.P
        ≤ (5 / 2) * (p.Fmax / p.eta) + 12

/-- **Lemma 3.4 of the paper** under the noise class N3. -/
def LemmaREGTN : Prop :=
  RadialExtFacts →
  ∀ k : LGConst, k.Valid → ∀ d T : ℕ, 1 ≤ d → 2 ≤ T → (anchorPar k d T).SizeOK →
  ∀ f : Euc d → ℝ, f ∈ LossB d →
  ∀ xo ∈ Metric.closedBall (0 : Euc d) 1, (∀ x ∈ Metric.closedBall (0 : Euc d) 1, f xo ≤ f x) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (G : LGSettingN d Ω),
    let p := anchorPar k d T
    Integrable (fun ω => ∑ t ∈ range T,
      (f (retr (p.runPlay (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t)) - f xo)) G.P ∧
    ∫ ω, ∑ t ∈ range T, (f (retr (p.runPlay (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t)) - f xo) ∂G.P
      ≤ (5 / 2) * (p.Fmax / p.eta) + 12

/-- **Proposition C.1 of the paper** under the noise class N3. -/
def PropAnchorWidthN : Prop :=
  RadialExtFacts →
  ∀ k : LGConst, k.Valid → (∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK) → k.HorizonOK →
  ∃ (C : ℝ) (a : ℕ),
  ∀ d : ℕ, 1 ≤ d → ∀ f : Euc d → ℝ, f ∈ LossB d →
  ∀ xo ∈ Metric.closedBall (0 : Euc d) 1, (∀ x ∈ Metric.closedBall (0 : Euc d) 1, f xo ≤ f x) →
  ∀ h : ℝ, 0 < h → h ≤ 1 →
    let n₁ := anchorHorizon k d h
    let p := anchorPar k d n₁
    ∀ (Ω : Type) [MeasurableSpace Ω] (G : LGSettingN d Ω),
      G.P {ω | ¬ ∀ T ≤ n₁, ∀ l0 : ℝ, f xo ≤ l0 →
          gaussianWidth (cutFrame p (ext f) l0 (p.run (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) T)) (gam d)
            ≤ C * log (2 * d / h) ^ a * ((l0 - f xo) / h + 1) * d} ≤ ENNReal.ofReal (C / n₁)

end BcoDim.Anchor
