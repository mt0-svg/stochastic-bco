/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
Ported from adversarial-bco, https://github.com/mt0-svg/adversarial-bco, commit 12ea203c8d15d60c1bd81ac7d4e89d227705ea24, file AdversarialBco/Poly/Df2.lean.
-/
module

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
# DF2: the interface of the analysis, first layer

Interface statements of the lemmas that read the run only through quantities given as hypotheses: the
deterministic lemmas, the lemmas "on the events" with the events written as hypotheses on arbitrary data, the
identities of the play `p'`, and the assembly with the trivial bound outside the regime. The rank-one round lemma is in
`Df2R1.lean`;
the restart-wrapper lemma, whose instance is DF2-W, is proved in `Wrapper.lean`. The events of the learner and
the readings of the source (Lemmas S-DF, DQ, LQ, LD, the closure, the guard, the inner-ball lemma with the lemma of a
ball under quadratics) form the second layer (`Df2Layer2.lean` and the files that read it).

Carriers. The region, the test and the online Newton inequality (from `df2Sq` to the telescoped inequality) work on
`Fin d → ℝ` with matrices and `|v|²_P = v ⬝ᵥ (P *ᵥ v)` (`df2Sq`), as `Df2R1.lean`; the centre of the test and the play
(the centre lemma, `df2Surr` to the Hessian identity of the play) work on `EuclideanSpace ℝ (Fin d)` with continuous
linear maps, as the frozen statement (`E d`) and `PosGauss.lean`. The passage between the two carriers is stated in the
last bullet below. The Gaussian laws are images of `stdGaussian` on
`EuclideanSpace ℝ (Fin d)` by an affine map with the factor `A` (`A Aᵀ = Σ`: no matrix square root).

* `df2C0`: the constant `C₀` of `L = C₀ log (1/δ)`, a single definition read by the numerical row of the centre;
  the other constants are
  defined in the second layer, next to the statements that read them. The lemmas below are stated for general levels.
* the midpoint identity of a quadratic and its two-level consequence.
* the monotonicity bound `Φ_u ≤ Φ_t + 2 dev'` on `S_t ∩ B_R`, `u ≤ t ≤ τ`, on the event of Lemma DQ.
* the single region lies in every past ellipsoid, by the segment argument.
* the dichotomy at general levels.
* the online Newton inequality without the last projection, telescoped, with the defects of
  the projection of DF2-O (Lemma RB2).
* the centre of the test from the three bounds of its proof; its numerical row is in the same file.
* the shift, derivative and Hessian identities of the play `p'`; the gradient and the
  Hessian of the surrogate at every point.
* the trivial bound outside the regime `n ≥ 4 C_ε² d³ L^10`: there the trivial bound `n` is at most
  `2 C_ε d^{3/2} L^5 n^{1/2}`.
* the two carriers, through `WithLp.toLp 2` and `Matrix.toEuclideanCLM`.

Deterministic pieces of the route stated in the second layer, next to the quantities they read: the identity of the
test (`Ξ_t = η T̂_t - 2 Φ₀` at `κ = 1/4`, `Ξ_t(y) = Ξ_t(z_t) - |y - z_t|²_{P_{t+1}}`, and the passage from
the accuracy `min (1, αρ/2) = 1` of AP to `αρ` on `Ξ_t`); the scalar facts `a_t ≥ 1/2` and `q_t ≥ 1/4`, with the
rank-one round lemma; the
reduction in the online Newton step lemma (`R⁻_t ⊆ R_{s+1}` for `s < t`, by the monotonicity bound and the margin
row); the two halves of (W3);
the rows at the constants `κ`, `θ`, `α`, `c₁`, `γ`, `C_g`, `C_ε/C_λ`, and the conditions on `δ`,
under the regime hypothesis, the trivial bound covering its complement. The smoothing limit `s_ϱ'' → s''`, uniform in
`z`, is in the second layer; it reads the derivative identity for `e_t` and for `e_ϱ` and the Hessian identity for
`e_ϱ`.

Junk values. `df2Sq` has no division. The dichotomy divides by nothing (`r` is given with its defining identity).
The play identities divide by `λ` and `1 - λ`: they assume `0 < λ < 1`. The integrals are Bochner
integrals: the derivative identity takes `e` measurable of linear growth, the Hessian identity takes `e` of class `C²`
with bounded second derivative; both conclude that the surrogate is of class `C²`, so that their `fderiv` are the true
derivatives. The trivial bound reads `Real.sqrt` of nonnegative numbers only.
-/

open MeasureTheory ProbabilityTheory
open Matrix
open scoped Matrix RealInnerProductSpace

namespace BcoDim.Vendor.AdversarialBco.Poly

/-! ## Quadratics -/

/-- `|v|²_P = vᵀ P v`. -/
def df2Sq {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ := v ⬝ᵥ (P *ᵥ v)

/-! ## The play `p'` -/

/-- The surrogate at the law `p = N(μ, A Aᵀ)`, as an integral over the standard Gaussian:
`s(z) = (1 - 1/λ) E e(μ + A g) + (1/λ) E e((1 - λ)(μ + A g) + λ z)`. -/
noncomputable def df2Surr {d : ℕ} (e : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - 1 / lam) * ∫ g, e (μ + A g) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) +
    1 / lam * ∫ g, e ((1 - lam) • (μ + A g) + lam • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- The lemma of the derivatives of the surrogate, at every point. For `e` measurable of linear growth,
`|e y| ≤ B (1 + ‖y‖)` (the class of the
extension `e_t`), `A` invertible with `P = (A Aᵀ)⁻¹` (`Pm`, as a continuous linear map,
`Pm ∘ A ∘ Aᵀ = 1`), `κ₀ = (1 - λ)^{-2}` and `X_z = (1 - λ)(μ + A g) + λ z`: the surrogate is of class `C²`, and at
every `z` its gradient is `v ↦ E[κ₀ e(X_z) ⟨P (1 - λ) A g, v⟩]` and its Hessian is
`(w, v) ↦ λ E[κ₀ e(X_z) (κ₀ ⟨P (1 - λ) A g, v⟩ ⟨P (1 - λ) A g, w⟩ - ⟨P v, w⟩)]`. Here `X_z - m_z = (1 - λ) A g` with
`m_z = (1 - λ) μ + λ z`, the mean of `X_z`; the lemma of the derivatives of the surrogate (the adversarial-bco paper's version)
is the case `z = μ`, where `X_μ = μ + (1 - λ) A g`. -/
def LemmaUBPrime : Prop :=
  ∀ (d : ℕ) (e : EuclideanSpace ℝ (Fin d) → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (A Pm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (lam B : ℝ),
    0 < lam → lam < 1 → Measurable e → (∀ y, |e y| ≤ B * (1 + ‖y‖)) →
    Pm.comp (A.comp (ContinuousLinearMap.adjoint A)) = ContinuousLinearMap.id ℝ _ →
    ContDiff ℝ 2 (df2Surr e μ A lam) ∧
      ∀ z v w : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (df2Surr e μ A lam) z v =
            ∫ g, ((1 - lam) ^ 2)⁻¹ * e ((1 - lam) • (μ + A g) + lam • z) * ⟪Pm ((1 - lam) • A g), v⟫
              ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
          fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) z w v =
            lam * ∫ g, ((1 - lam) ^ 2)⁻¹ * e ((1 - lam) • (μ + A g) + lam • z) *
                (((1 - lam) ^ 2)⁻¹ * ⟪Pm ((1 - lam) • A g), v⟫ * ⟪Pm ((1 - lam) • A g), w⟫ - ⟪Pm v, w⟫)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- The Hessian identity, at every point: for `e` of class `C²` with bounded second derivative (and so of at
most quadratic growth), the surrogate is of class `C²` and `s''(z) = λ E e''(X_z)`, `X_z = (1 - λ)(μ + A g) + λ z`; at
`z = μ` this is `s''(μ) = λ E_{p'} e''`. -/
def PlayHess : Prop :=
  ∀ (d : ℕ) (e : EuclideanSpace ℝ (Fin d) → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (lam B : ℝ),
    0 < lam → lam < 1 → ContDiff ℝ 2 e → (∀ y, ‖fderiv ℝ (fderiv ℝ e) y‖ ≤ B) →
    ContDiff ℝ 2 (df2Surr e μ A lam) ∧
      ∀ z v w : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) z w v =
          lam * ∫ g, fderiv ℝ (fderiv ℝ e) ((1 - lam) • (μ + A g) + lam • z) w v
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

end BcoDim.Vendor.AdversarialBco.Poly
