/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
Ported from adversarial-bco, https://github.com/mt0-svg/adversarial-bco, commit 12ea203c8d15d60c1bd81ac7d4e89d227705ea24, file AdversarialBco/Poly/SrcTools.lean.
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
public import Mathlib.Probability.Distributions.Gaussian.Real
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
# Probabilistic tools: definitions and interface statements

Interface of generic probabilistic bricks: the Gaussian tails, the tail of the noise, and Lemma U, Freedman's
inequality over a finite family, on top of the Freedman inequality
(`BcoDim/Vendor/AdversarialBco/Poly/Freedman.lean`) and the union bound
(`BcoDim/Vendor/AdversarialBco/Poly/Cover.lean`).

* `GaussTailT1`: `P(g ≥ b) ≤ e^{-b²/2}/2` and `P(|g| ≥ b) ≤ e^{-b²/2}` for `b ≥ 0`.
* the second Gaussian tail: `P(|W|² ≥ t) ≤ 2 e^{-3t/(8d)}` for a standard Gaussian vector `W` of `ℝ^d`, `d ≥ 1`.
* the tail of the noise: `E exp(ε²) ≤ 2` gives `P(|ε| ≥ b) ≤ 2 e^{-b²}` for `b ≥ 0`.
* Lemma U: for a finite set `C` and martingale differences `Z c t` (`ℱ (t + 1)`-measurable, centred given `ℱ t`), with
  probability at least `1 - δ`, for all `c ∈ C` and `t ∈ [1, n]`, `|∑_{s < t} Z c s| ≤ fkBound`,
  the bound of the Freedman inequality
  with `l = log (4 n |C| max(1, κ R, κ V^{1/2}) / δ)`.

Indexing as in `Freedman.lean`: `Z c t` is the increment of round `t + 1`; the rounds `1, ..., t` are the indices
`s < t`, so `V_t(c) = predVar μ ℱ (Z c) t` and `R_t(c) = max_{s < t} |Z c s|`.

Junk values. The integrals are Bochner integrals, so every statement carries the integrability it reads (`Integrable`
of `exp (ε²)` for the tail of the noise). `Real.log` is read at positive arguments (`δ > 0`, `n |C| ≥ 1` on the event,
`max 1 _ ≥ 1`); `3 / (8 d)` at `d ≥ 1`.

Every statement is a `Prop`; the theorems that prove them are in `SrcToolsProof.lean`.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Vendor.AdversarialBco.Poly

universe u

/-- (T1) -/
def GaussTailT1 : Prop :=
  ∀ b : ℝ, 0 ≤ b →
    gaussianReal 0 1 (Set.Ici b) ≤ ENNReal.ofReal (Real.exp (-b ^ 2 / 2) / 2) ∧
      gaussianReal 0 1 {x | b ≤ |x|} ≤ ENNReal.ofReal (Real.exp (-b ^ 2 / 2))

end BcoDim.Vendor.AdversarialBco.Poly
