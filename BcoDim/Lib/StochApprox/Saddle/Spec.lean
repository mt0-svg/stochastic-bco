/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.Persp.Spec
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The projected step of the perspective solve: statements

Three facts of the run of the perspective solve that use no probability.

* `ConeProjZSpec`: a nearest point of the cone `perspCone K λ` (for `K` convex and holding `0`) to `y`, in any metric
  of the form `W(Δp) + (Δz)²`, has `z` at least `y.2`. Raising `z` keeps a point over `K` (star-shapedness about
  `0`), so the projection never lowers the `z` coordinate of the point it projects.
* `RecipStepSpec`: if `z, z₊ ≥ λ > 0` and `z₊ ≥ z - a`, then `1/z₊ - 1/z ≤ a/z² + a²/λ³`.
* `CapSpec`: the multiplier's step `q₊ = max(0, q + (ηz/σ)(m - B - P'(q)))` stays in `[0, 2]` when `q ∈ [0, 2]`,
  `m - B ≤ P'(2)`, `P'(2) - P'(q) ≤ L_P (2 - q)` and `ηz L_P ≤ σ`.

Each `...Spec` is a closed statement, every variable bound; a proof file proves `theorem foo : FooSpec`.

Junk values: none; `λ > 0` and `σ > 0` are hypotheses.
-/

@[expose] public section

namespace BcoDim.Lib

/-- The projection on the cone does not lower `z`: a nearest point `xp` of `perspCone K λ` to `y` in the metric
`W(Δp) + (Δz)²` has `y.2 ≤ xp.2`, for `K` convex holding `0`. -/
def ConeProjZSpec : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (K : Set E) (lam : ℝ) (W : E → ℝ) (y xp : E × ℝ),
    Convex ℝ K → (0 : E) ∈ K → 0 < lam → xp ∈ perspCone K lam →
    (∀ x ∈ perspCone K lam, W (xp.1 - y.1) + (xp.2 - y.2) ^ 2 ≤ W (x.1 - y.1) + (x.2 - y.2) ^ 2) →
    y.2 ≤ xp.2

/-- The reciprocal step: `z, z₊ ≥ λ > 0` and `z₊ ≥ z - a` give `1/z₊ - 1/z ≤ a/z² + a²/λ³`. -/
def RecipStepSpec : Prop :=
  ∀ lam z zp a : ℝ, 0 < lam → lam ≤ z → lam ≤ zp → z - a ≤ zp → 1 / zp - 1 / z ≤ a / z ^ 2 + a ^ 2 / lam ^ 3

/-- The multiplier's cap: from `q ∈ [0, 2]`, the step `max(0, q + (ηz/σ)(m - B - P'(q)))` stays in `[0, 2]` when
`m - B ≤ P'(2)`, `P'(2) - P'(q) ≤ L_P (2 - q)` and `ηz L_P ≤ σ`. -/
def CapSpec : Prop :=
  ∀ (dP : ℝ → ℝ) (q m B η z σ LP : ℝ), q ∈ Set.Icc (0 : ℝ) 2 → 0 ≤ η * z → 0 < σ → 0 ≤ LP →
    η * z * LP ≤ σ → m - B ≤ dP 2 → dP 2 - dP q ≤ LP * (2 - q) →
    max 0 (q + η * z / σ * (m - B - dP q)) ∈ Set.Icc (0 : ℝ) 2

end BcoDim.Lib
