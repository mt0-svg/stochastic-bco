/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
Ported from adversarial-bco, https://github.com/mt0-svg/adversarial-bco, commit 12ea203c8d15d60c1bd81ac7d4e89d227705ea24, file AdversarialBco/Poly/PosGauss.lean.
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
# The Gaussian position lemma and the certificate proposition: definitions and interface statements

Interface: the Gaussian l-position (the Gaussian position lemma) and its certificate (the certificate proposition)
of the adversarial-bco paper's appendix on the position.

* `E d = EuclideanSpace ℝ (Fin d)` is written out, `γ = stdGaussian (E d)`.
* A body (`IsPosBody K r0 α`): `K` convex and compact, `B(0, r0) ⊆ K` with `r0 > 0`, and `-K ⊆ α K` with `α ≥ 0`;
  `π = gauge K`.
* For `μ ∈ E d` and `A : E d →L[ℝ] E d`: `F(y) = π(μ + A y)`, the moments `k = E F(g)`,
  `b = E[F(g) g]` and the form `Q(v, w) = E[(⟪v, g⟫ ⟪w, g⟫ - ⟪v, w⟫) F(g)]`, and the body
  `K' = A⁻¹(K - μ)`, written as the preimage `{y | μ + A y ∈ K}`, so that no inverse is needed.
* The objective of the Gaussian position lemma, `h(μ, A) = E π(μ + A g) - (κ/d) log |det A|`, over every
  invertible `A`.
* The bathtub constant `C_α(t) = (1 + α) φ(t) + t (1 - (1 + α) Q(t))` (`bathC`), `φ` the standard Gaussian density
  and `Q(t) = ∫_t^∞ φ`. The source writes `c(α) = (1 + α) I(1/(1 + α))` and
  `q_α = I'(1/(1 + α))`; at `t = q_α` (`Q(q_α) = 1/(1 + α)`) one has `C_α(q_α) = c(α)`, and `C_α(t) ≥ c(α)` for every
  `t`. The statements below take `t` free, so that no quantile function is needed; the appendix on the position gives
  the `t`.

Junk values. `log |det A|` is read only for `det A ≠ 0`. `1 / (1 - k)` in the centring statement has `k < 1`.
In the certificate bound
the division is by `q > 0`. `Real.sqrt (2 * Real.log (1 + α))` has `α ≥ 1`, so its argument is at least `2 log 2`.

Every statement is a `Prop`; the theorems that prove them are in
`BcoDim/Vendor/AdversarialBco/Poly/PosGaussProof.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal Pointwise

namespace BcoDim.Vendor.AdversarialBco.Poly

/-! ## Gaussian tools -/

/-- Gaussian integration by parts for a convex Lipschitz function, once and twice: `E[⟪v, g⟫ F(g)] = E[DF(g) v]` and
`E[(⟪v, g⟫ ⟪w, g⟫ - ⟪v, w⟫) F(g)] = E[⟪v, g⟫ DF(g) w]` (`fderiv` is `0` off the points of differentiability, a null
set). -/
def IbpLip : Prop :=
  ∀ (d : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0), LipschitzWith L F → ConvexOn ℝ Set.univ F →
    ∀ v w : EuclideanSpace ℝ (Fin d),
      ∫ g, ⟪v, g⟫ * F g ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
          ∫ g, fderiv ℝ F g v ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
        ∫ g, (⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * F g ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
          ∫ g, ⟪v, g⟫ * fderiv ℝ F g w ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

end BcoDim.Vendor.AdversarialBco.Poly
