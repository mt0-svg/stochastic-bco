/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
Ported from adversarial-bco, https://github.com/mt0-svg/adversarial-bco, commit 12ea203c8d15d60c1bd81ac7d4e89d227705ea24, file AdversarialBco/Poly/Df2Layer2.lean.
-/
module

public import BcoDim.Vendor.AdversarialBco.Statement
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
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
# DF2-O: the interface of the analysis, second layer

Definitions and interface statements for the analysis of one epoch of the learner DF2-O. No proof here except
definitional checks (`rfl`).

* The levels and the rows: the constants of the epoch (the gauge, level and bound constants, ...) and the rows, which
  hold at the parameters of the learner in the regime `ε ≤ 1/2`.
* Round maps with a general gauge and a general projection routine: a routine `ap : ApFun d` that satisfies the two
  clauses of the projection proposition (which give `apCall` its specification), the next-line map and the round map
  with a gauge `ga`. D0 is the learner with the exact gauge of `K'` and `ap = apCall`.
* One epoch on a path (the context and the path of the epoch): the losses are any admissible functions, the projections
  any `ap` satisfying the projection specification; the stopping time `tau`, the five events `EvG`, `EvY`, `EvLQ`,
  `EvSDF`, `EvDQ` on the path, and (a) and (b5') of the one-epoch statement.
* The analytic inputs: the bodies of the analysis, the analytic facts on the extension and the surrogate, and the
  layer-1 statements.
* Setting (E) and (L1), the joint measurability of a round in a parameter.
* Lemma FR and Lemma NZ on a product, standard facts proved in `Df2Layer2Proof.lean`.

Condition 1 of the stopping time is taken in this form: some minimiser of the cumulative surrogate over `K_ε` lies in
the next lower region; the restart-wrapper lemma reads `xs` as any minimiser, so no measurable selection is
asked for.

## Indices

Rounds are `0, 1, ...`; round `s` here is round `s + 1` of DF2. In an epoch, `c.mode π s` is the mode before
round `s` (`c.mode π 0` is the fresh state), `c.st π s` its state: `μ_s`, `P_s`, `A_s` here are `μ_{s+1}`,
`P_{s+1}`, `A_{s+1}` of DF2. The quantities computed in round `s` (`Y_s`, `a_s`, `q_s`, `ĝ_s`, `ŝ''_s`, the update
`P'`, `b'`, `k'`) carry the index `s`. `PBar k` is `P̄` after `k` rounds (`P̄_{k+1}` of DF2). `c.Phi π k` is the
quadratic before round `k` (`Φ_k` of DF2), and `c.PhiN π s` the one computed in round `s` (`Φ_{s+1}` of DF2). The
lower region of the test of round `s` is `{y ∈ K_ε : Φ_s(y) ≤ (c₁ - γ) ρ}` (`K_ε` at the first round of the epoch),
the region of line `μ` of round `s` is `{y ∈ K_ε : c.PhiN π s y ≤ c₁ ρ}`, as in the next-line map.
The ellipsoid set `S_t`
of DF2 (rounds `1, ..., t`) is `c.SS π (t - 1)` (rounds `0, ..., t - 1`). The stopping time `τ` and the events
read the rounds `s ≤ τ ≤ m - 1`, `m` the horizon of the epoch.

## Junk values

`x / 0 = 0`, `Real.sqrt` of a negative number is `0`, `Real.log` reads `|x|`. `gauge` is `0` on the empty set; on
the bodies of the analysis (`B̄(0, 1) ⊆ K ⊆ B̄(0, R)`, closed and convex) it is the Minkowski functional,
finite, with `|x|/R ≤ gauge K x ≤ |x|`. A mode other than `.run` has no state: `c.st` reads the fresh state there
(the default-state accessor); every statement reads the state at rounds `s ≤ τ`, where the mode is `.run` (condition 4
of the context). `fderiv` of a function not differentiable at the point is `0`: the surrogates are of class `C²`
(the analytic facts of the surrogate, item X7). `τ = m - 1` when no condition fails before round `m`.
A conditional expectation on a
sigma-field not below the ambient one is `0`: in the setting (E) the sigma-fields are below it (`Filtration`, and the
draw is measurable). The measure of a set that is not measurable is its outer measure: the budgets bound outer
measures, and a measurable event of the same measure exists (`exists_measurable_superset`). The parameters are
the default ones of the learner and every statement is in the regime `ε ≤ 1/2`; there `L_e ≥ 504`,
`δ_e ≤ e^{-14} (d n)^{-3}`,
`0 < λ < 1`.
-/

open MeasureTheory ProbabilityTheory
open Matrix
open scoped Matrix

namespace BcoDim.Vendor.AdversarialBco.Poly


variable {d : ℕ}

/-! ## One epoch on a path (setting (E), pathwise) -/

/-- The gradient of `f` at `z` in the coordinates `Fin d → ℝ`. -/
noncomputable def df2GradM (f : E d → ℝ) (z : E d) : Fin d → ℝ :=
  fun i => fderiv ℝ f z (EuclideanSpace.single i 1)

/-- The Hessian of `f` at `z` as a matrix. -/
noncomputable def df2HessM (f : E d → ℝ) (z : E d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

end BcoDim.Vendor.AdversarialBco.Poly
