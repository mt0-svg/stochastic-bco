/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
# Lemma 5.6 of the paper, the noise event of items 4 and 6

With `X(z) = σ(z)²/(2B₀)`, `σ(z)² = Σ_{j < B₀} (z(2j) - z(2j+1))²` (Fluct.lean): the normalized differences
`(z(2j) - z(2j+1))/√2` of the observation noise are `B₀` independent standard Gaussians (the
pairs of coordinates by `infinitePi_map_restrict` and a reindexing, the differences by characteristic functions), so
`X = ‖g‖²/B₀` with `g ~ N(0, I_{B₀})`, `E X = 1` and `E (X - 1)² = 2/B₀` (`E ‖g‖⁴ = B₀(B₀ + 2)`).

The noise event of a stage: `Σ_k X(z_k) ≤ (5/2) burn`, which gives `L(z) ≤ L₀` (item 6),
and `Σ_k (√X(z_k) - 1)² ≤ 7 burn/B₀` (item 4). Over the `N = 2 burn` independent steps, Chebyshev's inequality bounds
its failure by `16/(B₀ burn) + (4/9) B₀/burn`, using `(√X - 1)² ≤ (X - 1)²` and
`(√X - 1)⁴ ≤ (X - 1)²`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Stage

section Chi

/-- `(√X - 1)² ≤ (X - 1)²` and `(√X - 1)⁴ ≤ (X - 1)²` for `X ≥ 0`. -/
theorem sqrt_sub_one_sq_le {x : ℝ} (hx : 0 ≤ x) :
    (√x - 1) ^ 2 ≤ (x - 1) ^ 2 ∧ ((√x - 1) ^ 2) ^ 2 ≤ (x - 1) ^ 2 := by
  set r := √x with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg x
  have hx' : x = r ^ 2 := (Real.sq_sqrt hx).symm
  rw [hx']
  have e : (r ^ 2 - 1) ^ 2 = (r - 1) ^ 2 * (r + 1) ^ 2 := by ring
  rw [e]
  have h1 : 1 ≤ (r + 1) ^ 2 := by nlinarith
  have h2 : (r - 1) ^ 2 ≤ (r + 1) ^ 2 := by nlinarith
  have h0 : 0 ≤ (r - 1) ^ 2 := sq_nonneg _
  constructor
  · nlinarith
  · rw [sq ((r - 1) ^ 2)]
    exact mul_le_mul_of_nonneg_left h2 h0

end Chi

end BcoDim.Oct30.Stage
