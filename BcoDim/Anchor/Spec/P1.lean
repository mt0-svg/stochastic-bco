/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Statements

@[expose] public section

/-!
# Interface: input (P1) of the width

Input (P1) of the width: the other facts of the anchor's run that the width proof reads (Lemma C.2, Lemma C.4,
Lemma C.5 and Proposition C.1 of the paper), written over the definitions of `Anchor/Defs.lean`. Each fact is a `Prop`
that the anchor part proves; the width part reads only these.

## The facts, against the paper

* The event `E` with (E-a), (E-b), (E-pot): Theorem 4.2 of the paper at the minimiser `v = x⋆` (probability `6/n`).
  On `ModGood`, `StabAB` is (E-a) and (E-b), and the potential conjunct with `F_r ≥ φ(x⋆)` gives (E-pot). It is not
  restated here.
* (bias-a), (bias-b): the bias bounds, one cloud at a time. The truncation biases `E₁ = ḡ - ĝ` and `E₂ = λ H̄ - Ĥ`
  are `F_{t-1}`-measurable, so the bound for every `F_{t-1}`-measurable `v` is the bound for every `v` once the state
  is frozen. Every use of (bias-b) is at a rank-one `A = v vᵀ`, so it is stated in that
  form: `|vᵀ E₂ v| ≤ |v|²_P min(λ/(2 n F_max), λ/(d n), 1/(n Σ_max⁻¹))`.
* (psi-A): the exponential moment bound, in the form the Bernstein lemma of the anchor reads:
  `E exp(|A_t(v)|/α) ≤ 2` with `α = 6 η D_max F_max^{1/2}`, for a cloud with `|μ - v|_P ≤ D₁`.
* (B-cond): one cloud with `|μ - v|_P ≤ D₁`.
* (step): `P1Step`, a relation of the parameter block.
* The focus bound at the focus radius `3.31 D₁` (`FocusY`), deterministic on one cloud.
* The cloud's mean Hessian (`CloudFacts`): that
  `H̄ ⪰ 0` for a convex loss, `|x|²_{H̄} ≤ (2/π)^{1/2} ‖S‖ |x|²` and `|x|²_M ≤ (2/π)^{1/2} ‖A‖ |x|²` for a
  `1`-Lipschitz one (Stein's identity).
* Measurability: the state before round `t` is `F t`-measurable (every concentration step of the width needs it, and so
  does Theorem 4.2 of the paper).

## Rounds and indexing

Round `t` of `Anchor/Defs.lean` (0-based; round `0` makes no update) reads `D_t = dtrunc t Y_{t-1} W_t Y_t` with
`Y_t = φ(X_t) + σ Z_t`, `g_t = D_t Sᵀ W_t`, `H_t = λ D_t Sᵀ (W_t W_tᵀ - I) S`, and the step is
`μ' = μ - η Σ g`, `P' = P + κ H`, `κ = θ₀ η / 4` (`Anchor/Learner/Factor.lean`). A cloud fact is stated for one state
`s` and round `t ≥ 1`, integrating over the law `ν = N(0, I) ⊗ N(0, 1)` of `(W_t, Z_t)`; on the run, the state before
round `t` is `F t`-measurable and `(W_t, Z_t)` is independent of `F t`, so the frozen integral is the conditional
expectation given `F t` (`Conc.condExp_freeze`).

## Under the noise class N3

`P1N` is `P1` when the noise of round `t` has a `1`-subgaussian law of its own (BcoDim/Lib/Bandit/N3/Noise.lean): the cloud facts
that integrate over the noise (`BiasAN`, `BiasBN`, `PsiAN`, `BCondN`) hold for every law `ν₀ ∈ subG1Laws`, read
through `nuN d ν₀ = N(0, I) ⊗ ν₀` (`meanGN`, `meanHN`, `biasGN`, `biasHN`),
and Theorem 4.2 of the paper and the measurability
of the run hold on every setting of the class (`TheoremMODN`, `RunMeasN`, over `LGSettingN`).

## Junk values

The conditional means of the reads are Bochner integrals (`0` when not integrable; the reads are bounded by
`D_max ‖S‖ ‖w‖` and `λ D_max ‖S‖² (‖w‖² + 1)`, integrable under the Gaussian law). `trL` is the trace in the standard
basis. The `rpow` `c_P^{-1/4}` reads `c_P ≥ 2 > 0`. The lintegral of the psi-A bound is in `ℝ≥0∞`, so no integrability
is assumed.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

open BcoDim.Anchor

variable {d : ℕ}

/-- The trace of an operator of `ℝ^d` in the standard basis. -/
noncomputable def trL (M : L d) : ℝ :=
  ∑ i, ⟪EuclideanSpace.single i (1 : ℝ), M (EuclideanSpace.single i 1)⟫

/-- The law of the randomness `(W_t, Z_t)` of one round when the noise of the round has the law `ν₀`; `nu d` is
`nuN d gaussPM`. -/
noncomputable abbrev nuN (d : ℕ) (ν₀ : ProbabilityMeasure ℝ) : Measure (Euc d × ℝ) := (gam d).prod (ν₀ : Measure ℝ)

/-- The state as a tuple `(μ, A, S, Y_prev)`, with the product of the Borel σ-algebras. -/
def LGState.tup (s : LGState d) : Euc d × L d × L d × ℝ := (s.mu, s.A, s.S, s.yprev)

/-- `κ = θ₀ η / 4`, the weight of the read `H_t` in the precision step. -/
noncomputable def kap (p : LGPar d) : ℝ := p.theta0 * p.eta / 4

/-- The truncated difference `D_t` of round `t` from the state `s`, for the exploration vector `w` and the noise
`z`: the observation is `φ(s.play w) + σ z`. -/
noncomputable def rdD (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (w : Euc d) (z : ℝ) : ℝ :=
  p.dtrunc t s.yprev w (φ (s.play w) + σ * z)

/-- The gradient read `g_t = D_t Sᵀ W_t`. -/
noncomputable def rdG (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (w : Euc d) (z : ℝ) : Euc d :=
  rdD p φ σ t s w z • ContinuousLinearMap.adjoint s.S w

/-- The Hessian read `H_t = λ D_t Sᵀ (W_t W_tᵀ - I) S`. -/
noncomputable def rdH (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (w : Euc d) (z : ℝ) : L d :=
  (p.lam * rdD p φ σ t s w z) • (ContinuousLinearMap.adjoint s.S).comp
    ((InnerProductSpace.rankOne ℝ w w - ContinuousLinearMap.id ℝ (Euc d)).comp s.S)

/-- The conditional mean of the gradient read when the noise of the round has the law `ν₀`. -/
noncomputable def meanGN (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ) (s : LGState d) :
    Euc d :=
  ∫ q, rdG p φ σ t s q.1 q.2 ∂(nuN d ν₀)

/-- The conditional mean of the Hessian read when the noise of the round has the law `ν₀`. -/
noncomputable def meanHN (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ) (s : LGState d) :
    L d :=
  ∫ q, rdH p φ σ t s q.1 q.2 ∂(nuN d ν₀)

/-- The truncation bias of the gradient when the noise of the round has the law `ν₀`. -/
noncomputable def biasGN (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ) (s : LGState d) :
    Euc d :=
  cloudGrad φ s - meanGN p φ σ ν₀ t s

/-- The truncation bias of the Hessian when the noise of the round has the law `ν₀`. -/
noncomputable def biasHN (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ) (s : LGState d) :
    L d :=
  p.lam • cloudHess φ s - meanHN p φ σ ν₀ t s

/-- The part of the step of `½|μ - v|²_P` linear in the reads, `A_t(v) = -η ⟨g_t, μ - v⟩ + (κ/2) |μ - v|²_{H_t}`. -/
noncomputable def linA (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (v : Euc d) (w : Euc d)
    (z : ℝ) : ℝ :=
  -p.eta * ⟪rdG p φ σ t s w z, s.mu - v⟫ + kap p / 2 * ⟪s.mu - v, rdH p φ σ t s w z (s.mu - v)⟫

/-- The part of higher order, `B_t(v) = (η²/2)|g_t|²_Σ - κη ⟨μ - v, H_t Σ g_t⟩ + (κη²/2) |Σ g_t|²_{H_t}`, with
`Σ g = A Aᵀ g`. -/
noncomputable def quadB (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (v : Euc d) (w : Euc d)
    (z : ℝ) : ℝ :=
  let g := rdG p φ σ t s w z
  let H := rdH p φ σ t s w z
  let Sg := s.A (ContinuousLinearMap.adjoint s.A g)
  p.eta ^ 2 / 2 * ⟪g, Sg⟫ - kap p * p.eta * ⟪s.mu - v, H Sg⟫ + kap p * p.eta ^ 2 / 2 * ⟪Sg, H Sg⟫

/-- `min(λ/(2 n F_max), λ/(d n), 1/(n Σ_max⁻¹))`, the relative size of the Hessian bias in (bias-b). -/
noncomputable def biasHRate (p : LGPar d) : ℝ :=
  min (p.lam / (2 * p.n * p.Fmax)) (min (p.lam / (d * p.n)) (1 / (p.n * p.SigInvMax)))

/-! ## The facts -/

/-- **(step)** (eq. sigmaHbound of arXiv 2302.05371): `(1/4) η λ D_max (1 + W_max²) ≤ 1/(2d)`. -/
def P1Step : Prop :=
  ∀ k : LGConst, k.Valid → ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK →
    1 / 4 * (anchorPar k d n).eta * (anchorPar k d n).lam * (anchorPar k d n).Dmax *
      (1 + (anchorPar k d n).Wmax ^ 2) ≤ 1 / (2 * d)

/-- **The cloud's mean Hessian.** For a convex `1`-Lipschitz `φ` and a state with `S A = I`: `H̄ ⪰ 0`,
`|x|²_{H̄} ≤ (2/π)^{1/2} ‖S‖ |x|²` (that is `‖H̄‖ ≤ (2/π)^{1/2} ‖P‖^{1/2}`) and `|x|²_M ≤ (2/π)^{1/2} ‖A‖ |x|²`
(`‖M‖ ≤ (2/π)^{1/2} ‖Σ‖^{1/2}`), by Stein's identity `|x|²_{H̄} = E[⟨∇φ(X), x⟩ ⟨S x, W⟩]`. -/
def CloudFacts : Prop :=
  ∀ (d : ℕ) (φ : Euc d → ℝ), ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ →
    ∀ s : LGState d, (∀ x, s.S (s.A x) = x) →
      (∀ x, 0 ≤ ⟪x, cloudHess φ s x⟫) ∧
      (∀ x, ⟪x, cloudHess φ s x⟫ ≤ √(2 / π) * ‖s.S‖ * ‖x‖ ^ 2) ∧
      (∀ x, ⟪x, cloudM φ s x⟫ ≤ √(2 / π) * ‖s.A‖ * ‖x‖ ^ 2)

/-- **The focus bound** at the focus radius `3.31 D₁`: on a stable cloud, for every `y` with `|y - μ|_P ≤ 3.31 D₁`,
`⟨ḡ, μ - y⟩ ≥ F - φ(y) - 2 tr M + (λ/8) |μ - y|²_{H̄} - 2/n`. -/
def FocusY : Prop :=
  ∀ k : LGConst, k.Valid → ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK →
    ∀ φ : Euc d → ℝ, ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ →
    ∀ s : LGState d, (∀ x, s.S (s.A x) = x) → (anchorPar k d n).StabAB s →
    ∀ y : Euc d, ‖s.S (s.mu - y)‖ ≤ 3.31 * (anchorPar k d n).D1 →
      cloudMean φ s - φ y - 2 * trL (cloudM φ s) +
          (anchorPar k d n).lam / 8 * ⟪s.mu - y, cloudHess φ s (s.mu - y)⟫ - 2 / n ≤
        ⟪cloudGrad φ s, s.mu - y⟫

/-! ## Under the noise class N3

The cloud facts that integrate over the noise of the round, for every law `ν₀ ∈ subG1Laws` of that noise
(BcoDim/Lib/Bandit/N3/Noise.lean), and the measurability of the run on a setting of the class. -/

/-- **(bias-a)** when the noise of the round has a `1`-subgaussian law `ν₀`. -/
def BiasAN : Prop :=
  ∀ k : LGConst, k.Valid → ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK →
    ∀ φ : Euc d → ℝ, ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
    ∀ ν₀ ∈ subG1Laws, ∀ t : ℕ, 1 ≤ t → ∀ s : LGState d, (∀ x, s.S (s.A x) = x) →
      (anchorPar k d n).StabAB s → (anchorPar k d n).StabC φ s →
      ∀ v : Euc d, |⟪v, biasGN (anchorPar k d n) φ σ ν₀ t s⟫| ≤
        6 * (anchorPar k d n).Dmax * (anchorPar k d n).cP ^ (-(1 / 4 : ℝ)) * ‖s.S v‖

/-- **(bias-b)** when the noise of the round has a `1`-subgaussian law `ν₀`. -/
def BiasBN : Prop :=
  ∀ k : LGConst, k.Valid → ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK →
    ∀ φ : Euc d → ℝ, ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
    ∀ ν₀ ∈ subG1Laws, ∀ t : ℕ, 1 ≤ t → ∀ s : LGState d, (∀ x, s.S (s.A x) = x) →
      (anchorPar k d n).StabAB s → (anchorPar k d n).StabC φ s →
      ∀ v : Euc d, |⟪v, biasHN (anchorPar k d n) φ σ ν₀ t s v⟫| ≤ ‖s.S v‖ ^ 2 * biasHRate (anchorPar k d n)

/-- **(psi-A)** when the noise of the round has a `1`-subgaussian law `ν₀`. -/
def PsiAN : Prop :=
  ∀ k : LGConst, k.Valid → ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK →
    ∀ φ : Euc d → ℝ, ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
    ∀ ν₀ ∈ subG1Laws, ∀ t : ℕ, 1 ≤ t → ∀ s : LGState d, (∀ x, s.S (s.A x) = x) → (anchorPar k d n).StabAB s →
    ∀ v : Euc d, ‖s.S (s.mu - v)‖ ≤ (anchorPar k d n).D1 →
      ∫⁻ q, ENNReal.ofReal (exp (|linA (anchorPar k d n) φ σ t s v q.1 q.2| /
          (6 * (anchorPar k d n).eta * (anchorPar k d n).Dmax * √(anchorPar k d n).Fmax))) ∂(nuN d ν₀) ≤ 2

/-- **(B-cond)** when the noise of the round has a `1`-subgaussian law `ν₀`. -/
def BCondN : Prop :=
  ∀ k : LGConst, k.Valid → ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK →
    ∀ φ : Euc d → ℝ, ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
    ∀ ν₀ ∈ subG1Laws, ∀ t : ℕ, 1 ≤ t → ∀ s : LGState d, (∀ x, s.S (s.A x) = x) → (anchorPar k d n).StabAB s →
    ∀ v : Euc d, ‖s.S (s.mu - v)‖ ≤ (anchorPar k d n).D1 →
      nuN d ν₀ {q | 31 * d * (anchorPar k d n).eta ^ 2 * (anchorPar k d n).Dmax ^ 2 * (anchorPar k d n).LP ≤
          quadB (anchorPar k d n) φ σ t s v q.1 q.2} ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2)

/-- **Measurability of the run** on a setting of the class N3. -/
def RunMeasN : Prop :=
  ∀ (k : LGConst) (d n : ℕ) (φ : Euc d → ℝ), Continuous φ → ∀ σ : ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (G : LGSettingN d Ω) (t : ℕ),
      Measurable[G.F t] (fun ω => LGState.tup ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) t))

/-- **(P1)** under the noise class N3. -/
def P1N : Prop :=
  TheoremMODN ∧ P1Step ∧ CloudFacts ∧ BiasAN ∧ BiasBN ∧ PsiAN ∧ BCondN ∧ FocusY ∧ RunMeasN

end BcoDim.Width
