/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Interface: support function and Gaussian width

The definitions of RemyDegenne/Maiti2026Power at e1d921f (`Maiti2026Power/ForLMLExplore/Analysis/InnerProductSpace/
SupportFn.lean`, `supportFn`; `Maiti2026Power/ForLMLExplore/Probability/GaussianWidth.lean`, `gaussianWidth`),
which this file ports. Proposition C.1 of the paper bounds the Gaussian width of a cut level set in the frame of a
cloud, and the stage reads it through its frame hypothesis; both read these two definitions.

The facts of the width that the proof of Proposition C.1 of the paper needs (the support function and its Hessian as a
measure, the Gaussian integration by parts of Lemma C.7 of the paper) are not stated here.

Junk values: `supportFn K ξ` is a `⨆` over a subtype, `0` when `K` is empty or the set of values is unbounded above;
`gaussianWidth` is a Bochner integral, `0` when the support function is not integrable. For `K` nonempty and bounded
neither happens.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The support function of a set `K`: `supportFn K ξ = sup_{x ∈ K} ⟪x, ξ⟫`. -/
noncomputable def supportFn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Set E) (ξ : E) : ℝ :=
  ⨆ x : K, ⟪(x : E), ξ⟫

/-- The Gaussian width of `K` with respect to `μ`: `∫ ξ, sup_{x ∈ K} ⟪x, ξ⟫ ∂μ`. -/
noncomputable def gaussianWidth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (K : Set E) (μ : Measure E) : ℝ :=
  ∫ ξ, supportFn K ξ ∂μ

end BcoDim.Lib
