/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.Spec
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Interface: the martingales of the count, one step at a time

The count's martingales (M-ς), (B-ς) and (M-u) are sums over the stages of increments read from the solve's output
`x` (of law `ν`) about the exact solution `xs`, truncated on `{‖x - xs‖ ≤ r}`: `γ ⟪w, x - xs⟫` with a weight `w`
fixed by the solve's input (`truncInner`) and `γ ‖x - xs‖²` (`truncSq`). No increment is recentred: Bennett's
one-step bound takes a bound `c` of the mean, so the truncation's compensator enters `c`, and each stage's bound holds
at every input of the solve, whatever the noise. Iterated through the run as a potential of bill `0` and read at the
end by Chernoff's bound at the level `C + (2Vλ)^{1/2} + bλ/3`, this is Freedman's inequality in Bernstein's form
(Boucheron, Lugosi and Massart, Concentration Inequalities, Oxford 2013, Theorem 2.10, for one sum of independent
variables; the steps below hold given the past, which is what the iteration needs).

* `bennettPsi b t = (exp(tb) - 1 - tb)/b²`.
* `BennettStepSpec`: for `X ≤ b`, `∫X ≤ c`, `∫X² ≤ v` and `t ≥ 0`, `∫ exp(tX) ≤ exp(tc + ψ_b(t) v)`.
* `ChernoffLevelSpec`: if `∫ exp(tS) ≤ exp(tC + ψ_b(t) V)` at every `t ≥ 0`, then `S ≥ C + (2Vλ)^{1/2} + bλ/3` has
  measure at most `e^{-λ}`.
* `SecondMomentSpec`: `∫ ‖x - xs‖² ≤ β² + τ` from the solve's bias `‖ς̄‖ ≤ β` and variance `∫ ‖ς^c‖² ≤ τ`.
* `TruncMeanSpec`: `∫ γ⟪w, x - xs⟫ 1{‖x - xs‖ ≤ r} ≤ γ‖w‖(β + (m p)^{1/2})`, from the bias, the second moment `m`
  and the solve's tail `ν{‖ς^c‖ > ρ₀} ≤ p` with `ρ₀ + β ≤ r`.
* `TruncMomentsSpec`: the ranges, the integrability and the second moments of both increments.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Count

/-- Bennett's function `ψ_b(t) = (exp(tb) - 1 - tb)/b²`. -/
noncomputable def bennettPsi (b t : ℝ) : ℝ := (Real.exp (t * b) - 1 - t * b) / b ^ 2

section Incr

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The increment of (M-ς) and (M-u): `γ ⟪w, x - xs⟫` on `‖x - xs‖ ≤ r`, `0` off it. -/
noncomputable def truncInner (γ r : ℝ) (w xs x : E) : ℝ := if ‖x - xs‖ ≤ r then γ * ⟪w, x - xs⟫ else 0

/-- The increment of (B-ς): `γ ‖x - xs‖²` on `‖x - xs‖ ≤ r`, `0` off it. -/
noncomputable def truncSq (γ r : ℝ) (xs x : E) : ℝ := if ‖x - xs‖ ≤ r then γ * ‖x - xs‖ ^ 2 else 0

end Incr

/-- Bennett's one-step bound: for a real `X` with `X ≤ b` almost surely, `∫X ≤ c` and `∫X² ≤ v` under a probability
measure, and `t ≥ 0`, `∫⁻ exp(tX) ≤ exp(tc + ψ_b(t) v)`. -/
def BennettStepSpec : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (X : α → ℝ) (b c v t : ℝ),
    0 < b → 0 ≤ t → Integrable X μ → Integrable (fun x => X x ^ 2) μ →
    (∀ᵐ x ∂μ, X x ≤ b) → ∫ x, X x ∂μ ≤ c → ∫ x, X x ^ 2 ∂μ ≤ v →
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * X x)) ∂μ ≤ ENNReal.ofReal (Real.exp (t * c + bennettPsi b t * v))

/-- Chernoff's bound at Bernstein's level: if `∫⁻ exp(tS) ≤ exp(tC + ψ_b(t) V)` at every `t ≥ 0`, then
`μ {S ≥ C + (2Vλ)^{1/2} + bλ/3} ≤ e^{-λ}` for `b, V, λ > 0`. -/
def ChernoffLevelSpec : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) (S : α → ℝ) (b C V L : ℝ),
    0 < b → 0 < V → 0 < L → Measurable S →
    (∀ t, 0 ≤ t →
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * S x)) ∂μ ≤ ENNReal.ofReal (Real.exp (t * C + bennettPsi b t * V))) →
    μ {x | C + (√(2 * V * L) + b * L / 3) ≤ S x} ≤ ENNReal.ofReal (Real.exp (-L))

/-- The second moment of the solve's whole error from its bias and variance:
`‖ς̄‖ ≤ β` and `∫ ‖ς^c‖² ≤ τ` give `∫ ‖x - xs‖² ≤ β² + τ`, with `‖x - xs‖²` integrable. -/
def SecondMomentSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (xs : E) (β τ : ℝ),
    MemLp id 2 ν → ‖Solve.sbar ν xs‖ ≤ β → ∫ x, ‖Solve.scent ν x‖ ^ 2 ∂ν ≤ τ →
    Integrable (fun x => ‖x - xs‖ ^ 2) ν ∧ ∫ x, ‖x - xs‖ ^ 2 ∂ν ≤ β ^ 2 + τ

/-- The mean of the truncated increment: with the bias `‖ς̄‖ ≤ β`, the second moment `∫ ‖x - xs‖² ≤ m`, the tail
`ν {‖ς^c‖ > ρ₀} ≤ p` and `ρ₀ + β ≤ r`, `∫ γ ⟪w, x - xs⟫ 1{‖x - xs‖ ≤ r} ≤ γ ‖w‖ (β + (m p)^{1/2})`. -/
def TruncMeanSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (xs w : E) (γ r ρ₀ β m p : ℝ),
    0 ≤ γ → 0 ≤ p → MemLp id 2 ν → ‖Solve.sbar ν xs‖ ≤ β → ∫ x, ‖x - xs‖ ^ 2 ∂ν ≤ m →
    ν {x | ρ₀ < ‖Solve.scent ν x‖} ≤ ENNReal.ofReal p → ρ₀ + β ≤ r →
    ∫ x, truncInner γ r w xs x ∂ν ≤ γ * ‖w‖ * (β + √(m * p))

/-- The ranges, the integrability and the second moments of the truncated increments, for `γ, r ≥ 0` and
`∫ ‖x - xs‖² ≤ m`: `γ⟪w, x - xs⟫ 1{...} ≤ γ‖w‖r` with second moment at most `γ²‖w‖² m`, and
`γ‖x - xs‖² 1{...} ≤ γr²` with mean at most `γ m` and second moment at most `γ² r² m`. -/
def TruncMomentsSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (xs w : E) (γ r m : ℝ),
    0 ≤ γ → 0 ≤ r → MemLp id 2 ν → ∫ x, ‖x - xs‖ ^ 2 ∂ν ≤ m →
    (∀ x, truncInner γ r w xs x ≤ γ * ‖w‖ * r) ∧
      Integrable (truncInner γ r w xs) ν ∧ Integrable (fun x => truncInner γ r w xs x ^ 2) ν ∧
      ∫ x, truncInner γ r w xs x ^ 2 ∂ν ≤ γ ^ 2 * ‖w‖ ^ 2 * m ∧
      (∀ x, truncSq γ r xs x ≤ γ * r ^ 2) ∧
      Integrable (truncSq γ r xs) ν ∧ Integrable (fun x => truncSq γ r xs x ^ 2) ν ∧
      ∫ x, truncSq γ r xs x ∂ν ≤ γ * m ∧ ∫ x, truncSq γ r xs x ^ 2 ∂ν ≤ γ ^ 2 * r ^ 2 * m

end BcoDim.Count
