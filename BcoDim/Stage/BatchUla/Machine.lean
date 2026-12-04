/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Defs
public import BcoDim.Lib.Bandit.Calculus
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
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.Linter.Style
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
public import Std.Internal.Order.Automation

@[expose] public section

/-!
# The stage as a machine: the sampler of Lemma 5.5 of the paper

The sampler of Lemma 5.5 of the paper, as a machine of the model part of the repository
(BcoDim/Lib/Bandit/Machine.lean) playing
points of the frame against the loss `φ` of the octave. From the centre
`c = y`, with `x₀ = 0`, step `m < 2 M T_B` (`T_B = ⌈T/B₀⌉` batches a relaxation time, `nb`) draws `B₀` directions
`W_{m,j} ∼ N(0, I)`, plays `c + x_m + s W_{m,j}` and `c + x_m - s W_{m,j}` for each `j`, forms the batch
estimate `ĝ_m = (1/B₀) Σ_j (κ/2)(H(2j) - H(2j+1)) W_{m,j}` and moves to
`x_{m+1} = (1 - 1/T_B) x_m - h ĝ_m` (`stepNext`, `h = B₀ η`, `T_B = T/B₀` in the damping). The output is the
second-half mean `x̄ = (1/(M T_B)) Σ_{m = M T_B + 1}^{2 M T_B} x_m`.

One step is a fixed schedule of `2 B₀` reads (`fixedRead` of BcoDim/Lib/Bandit/FixedRead.lean, the seed being the `B₀`
directions); the stage is the iteration of the step between two deterministic maps (BcoDim/Lib/Bandit/Calculus.lean). It plays
`4 M B₀ ⌈T/B₀⌉ ≤ 4 M (⌈T⌉ + B₀) = stagePlays P` times.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The default play of a halted machine on the frame. -/
scoped instance instInhabitedFrame : Inhabited E := ⟨0⟩

/-- The batches of a relaxation time, `⌈T/B₀⌉`. -/
noncomputable def nb (P : OctParams) : ℕ := ⌈P.T / P.B0⌉₊

/-- The burn-in, `M ⌈T/B₀⌉` steps. -/
noncomputable def burn (P : OctParams) : ℕ := P.M * nb P

/-- The state between two steps of a stage: the centre `c`, the point `x`, the running sum of the second half, the
step count. -/
abbrev StState (E : Type) := E × E × E × ℕ

/-- Direction `j` of a batch, `0` past the batch. -/
noncomputable def dirOf {k : ℕ} (W : Fin k → E) (j : ℕ) : E := if h : j < k then W ⟨j, h⟩ else 0

theorem measurable_dirOf {k : ℕ} (j : ℕ) : Measurable fun W : Fin k → E => dirOf W j := by
  unfold dirOf
  by_cases h : j < k
  · simp only [h, dite_eq_left]; exact measurable_pi_apply _
  · simp only [h, dite_eq_right, not_false_eq_true]; exact measurable_const

/-- The start of a stage at the centre `y`: `(y, 0, 0, 0)`. -/
def stageInit (y : E) : StState E := (y, 0, 0, 0)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_stageInit : Measurable (stageInit (E := E)) :=
  measurable_id.prodMk measurable_const

theorem bound_iter {Y : Type} [MeasurableSpace Y] (R : Machine E Y Y) (m : ℕ) :
    (iter R m).bound = m * R.bound := by
  induction m with
  | zero => rw [zero_mul]; rfl
  | succ m ih =>
    show R.bound + (iter R m).bound = (m + 1) * R.bound
    rw [ih]; ring

end BcoDim.Stage
