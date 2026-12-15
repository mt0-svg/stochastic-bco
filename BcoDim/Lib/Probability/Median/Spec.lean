/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Medians, the median trick and the vote: statements

The lower median `med` of a finite real family, the median trick (the median of `J` independent
estimates, each good with probability at least `3/4`, fails with probability at most
`exp (-J/8)`, by Hoeffding's inequality on the indicators of the failures), Chebyshev's
inequality for a mean, and the deterministic step of the vote (a point with more than half of
the family nearby is close to any point with more than half of the family nearby).

Each `...Spec` is a closed statement, every variable bound; a proof file proves
`theorem foo : FooSpec`.

Junk values: `med` of the empty family is `0` (`sInf` of `Set.univ`); no statement divides by
a quantity that may vanish (`N > 0` in `MeanChebyshevSpec`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib

open Classical in
/-- A median of a finite family: at least half of the values on each side. -/
def IsMedian {J : ℕ} (x : Fin J → ℝ) (m : ℝ) : Prop :=
  (J : ℝ) / 2 ≤ ((Finset.univ.filter (fun j => x j ≤ m)).card : ℝ) ∧
  (J : ℝ) / 2 ≤ ((Finset.univ.filter (fun j => m ≤ x j)).card : ℝ)

open Classical in
/-- The lower median: the least `m` with at least half of the values at most `m`. -/
noncomputable def med {J : ℕ} (x : Fin J → ℝ) : ℝ :=
  sInf {m : ℝ | (J : ℝ) / 2 ≤ ((Finset.univ.filter (fun j => x j ≤ m)).card : ℝ)}

/-- `med` is a median. -/
def MedIsMedianSpec : Prop := ∀ (J : ℕ) (x : Fin J → ℝ), IsMedian x (med x)

/-- `med` is measurable. -/
def MedMeasurableSpec : Prop := ∀ J : ℕ, Measurable (med : (Fin J → ℝ) → ℝ)

open Classical in
/-- A median lies in every interval that holds more than half of the values. -/
def MedianMemSpec : Prop :=
  ∀ (J : ℕ) (x : Fin J → ℝ) (m a b : ℝ), IsMedian x m →
    (J : ℝ) / 2 < ((Finset.univ.filter (fun j => a ≤ x j ∧ x j ≤ b)).card : ℝ) →
    a ≤ m ∧ m ≤ b

open Classical in
/-- At least half of `J` independent events of probability at most `1/4` occur with
probability at most `exp (-J/8)` (Hoeffding's inequality on the indicators). -/
def MedianCountSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (J : ℕ)
    (E : Fin J → Set Ω), (∀ j, MeasurableSet (E j)) → iIndepSet E μ →
    (∀ j, μ.real (E j) ≤ 1 / 4) →
    μ.real {ω | (J : ℝ) / 2 ≤ ((Finset.univ.filter (fun j => ω ∈ E j)).card : ℝ)} ≤
      Real.exp (-(J : ℝ) / 8)

/-- The median trick: the median of `J` independent variables, each within `ε` of `a` with
probability at least `3/4`, is within `ε` of `a` off an event of probability `exp (-J/8)`. -/
def MedianTailSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (J : ℕ)
    (X : Fin J → Ω → ℝ) (a ε : ℝ), (∀ j, Measurable (X j)) → iIndepFun X μ →
    (∀ j, μ.real {ω | ε < |X j ω - a|} ≤ 1 / 4) →
    μ.real {ω | ε < |med (fun j => X j ω) - a|} ≤ Real.exp (-(J : ℝ) / 8)

/-- Chebyshev for a mean: the mean of `N` independent variables of mean `a` and variance at
most `v` is within `2 (v/N)^{1/2}` of `a` with probability at least `3/4`. -/
def MeanChebyshevSpec : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ℕ)
    (X : Fin N → Ω → ℝ) (a v : ℝ), 0 < N → 0 < v → iIndepFun X μ →
    (∀ i, MemLp (X i) 2 μ) → (∀ i, μ[X i] = a) → (∀ i, variance (X i) μ ≤ v) →
    μ.real {ω | 2 * Real.sqrt (v / N) < |(∑ i, X i ω) / N - a|} ≤ 1 / 4

open Classical in
/-- The vote, deterministic part: if more than half of the points are within `r` of `Y`, some
point has more than half of the points within `2r`, and every such point is within `3r` of
`Y`. -/
def VoteSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] (m : ℕ) (ξ : Fin m → E) (Y : E) (r : ℝ), 0 ≤ r →
    (m : ℝ) / 2 < ((Finset.univ.filter (fun j => ‖ξ j - Y‖ ≤ r)).card : ℝ) →
    (∃ i, (m : ℝ) / 2 < ((Finset.univ.filter (fun j => ‖ξ j - ξ i‖ ≤ 2 * r)).card : ℝ)) ∧
    ∀ i, (m : ℝ) / 2 < ((Finset.univ.filter (fun j => ‖ξ j - ξ i‖ ≤ 2 * r)).card : ℝ) →
      ‖ξ i - Y‖ ≤ 3 * r

end BcoDim.Lib
